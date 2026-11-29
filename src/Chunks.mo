/// CHUNKED verification of a list of leaves against a known Merkle root: the
/// leaves arrive in chunks, in order, and each chunk is checked when it
/// arrives, with no chunk trusted and only a few hashes kept.
///
/// === The check ===
///
/// The verifier keeps the tree over the leaves accepted so far (`Peaks`). A
/// chunk brings the next leaves and a PROOF for the leaves still to come: the
/// peaks to the right of the chunk's last leaf, lowest first
/// (`MerkleTree.rightPeaks`). The verifier then
///
///   1. adds the leaves of the chunk to its tree,
///   2. closes the tree with the proof (`Peaks.close`),
///   3. compares the result with the root,
///   4. and keeps the grown tree if they are equal.
///
/// Every chunk is checked against the root itself, and the proof is used once
/// and not stored. An empty proof says that the chunk is the last one.
/// Verification allocates nothing.
///
/// === A rejected chunk ===
///
/// A chunk's leaves are added before the check can fail, so nothing is copied
/// aside and a rejected chunk may leave the tree half-updated. A rejected
/// chunk, of whatever kind (malformed, too long, not matching the root), makes
/// the verifier FAILED (`broken`), with the reason kept (`rejection`): it
/// accepts nothing more. A
/// canister that traps on a rejected chunk gets the same by the trap rolling
/// the call back; one that does not must drop or `reset` the verifier.
///
/// A verifier owns a tree (`new`), handed over at construction, and takes
/// its rules from it. The presets' `verifier` makes a tree with their rules
/// for it. A verifier is created `#idle`, with no root; `reset` aims it at
/// a root and starts it, and one verifier serves one upload after another:
/// each `reset` empties the tree and runs it again for a new root,
/// allocating nothing.
///
/// === Cost ===
///
/// One node is hashed per leaf, as for building the tree once, plus one per
/// level for closing the tree, per chunk. With many small chunks the closing
/// dominates.
///
/// === What a Merkle root cannot tell ===
///
/// The check proves "these leaves, in this order, hash to the root". It does
/// not prove that the leaves are leaves: in a tree without domain separation
/// the nodes of any whole level verify just as well as a shorter list. The
/// caller must know from elsewhere what the leaves are, or how many there
/// are. See the notes in the README.

import Hasher "mo:sha2/Hasher/Sha256";
import Nat "mo:core/Nat";
import Peaks "Peaks";

module {
  /// The verifier's state. A static record that can be declared `stable`;
  /// its shape is part of the package's interface.
  public type Verifier = {
    /// The root the leaves must hash to; 32 zero bytes and meaningless
    /// while `#idle` (`reset` sets it).
    var root : Blob;
    /// The tree over the leaves accepted so far; `tree.count` is their number.
    tree : Peaks.Tree;
    /// Whether equal siblings are rejected (see `Bitcoin`).
    checked : Bool;
    /// `#idle` awaits the first `reset` and accepts nothing. `#running`
    /// accepts chunks. `#done`: a chunk was accepted with an empty proof.
    /// `#failed`: a chunk was rejected after its leaves were added, and the
    /// tree is half-updated. A verifier that is not `#running` accepts
    /// nothing until `reset`.
    var state : State;
  };

  /// The verifier's lifecycle: `#idle` from construction until the first
  /// `reset`, then `#running` until a chunk with an empty proof is accepted
  /// (`#done`) or any chunk is rejected (`#failed`, which carries why).
  /// `reset` returns it to `#running` from any state.
  public type State = { #idle; #running; #done; #failed : Reject };

  /// Why a chunk was rejected, kept in `#failed` and read with `rejection`,
  /// in the order the checks run:
  ///
  ///   - `#emptyChunk`: the chunk brings no leaves.
  ///   - `#tooLongProof`: more proof entries than the tree has levels.
  ///   - `#malformedLeaf`, `#malformedProof`: an entry is not 32 bytes.
  ///   - `#tooManyLeaves`: the chunk overflows the tree's leaves.
  ///   - `#equalSiblings`: two equal siblings would combine (`checked`;
  ///     see `Bitcoin`), in adding or in closing.
  ///   - `#rootMismatch`: the closed tree does not hash to the root.
  ///
  /// The first five are refused up front and leave the tree untouched; the
  /// last two are found after the leaves are added.
  public type Reject = {
    #emptyChunk;
    #tooLongProof;
    #malformedLeaf;
    #malformedProof;
    #tooManyLeaves;
    #equalSiblings;
    #rootMismatch;
  };

  /// A verifier owning `tree`: the tree is handed over at construction and
  /// the caller must not use it afterwards. It is emptied (its count set to
  /// 0; what its hashers hold does not matter), and its rules, `double` and
  /// `fill`, are the verifier's. With `checked`, a chunk that would combine
  /// two equal siblings is rejected. The verifier starts `#idle`, with no
  /// root: the first `reset` gives it one and starts it.
  ///
  /// A tree of d + 2 hashers verifies up to 2^d leaves, with proofs of up to
  /// d peaks, and a zero-padded one no more than its places. That is 2^d for
  /// a tree made by `withDepth(d, ...)`, but for one made by
  /// `Peaks.new(maxLeaves, ...)` only the largest power of two up to
  /// `maxLeaves`, which is less than `maxLeaves` unless that is a power of
  /// two: make the tree with `withDepth` for a verifier.
  ///
  /// The presets have a `verifier` function that makes a tree with their
  /// rules for it. A rejected chunk makes the verifier `#failed`.
  public func new(tree : Peaks.Tree, checked : Bool) : Verifier {
    tree.count := 0;
    {
      var root : Blob = "\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00";
      tree;
      checked;
      var state = #idle;
    };
  };

  /// Reset the verifier to verify a list against `root` (32 bytes): the
  /// tree is emptied and the verifier is `#running`, whether it was idle,
  /// running, done or failed. The tree, with its rules, and `checked` stay,
  /// and nothing is allocated.
  public func reset(self : Verifier, root : Blob) {
    assert root.size() == 32;
    self.tree.count := 0;
    self.root := root;
    self.state := #running;
  };

  /// The number of leaves accepted so far.
  public func count(self : Verifier) : Nat64 = self.tree.count;

  /// Whether the upload is complete: the last accepted chunk came with an
  /// empty proof. In a Bitcoin tree with its checks, and in a bagged tree, no
  /// leaf can follow then. In a zero-padded tree an empty proof only says
  /// that all further leaves are zero.
  public func complete(self : Verifier) : Bool = self.state == #done;

  func wellFormed(hashes : [Blob]) : Bool {
    var i = 0;
    while (i < hashes.size()) {
      if (hashes[i].size() != 32) return false;
      i += 1;
    };
    true;
  };

  /// Whether the verifier has failed: a chunk was rejected. It accepts
  /// nothing more until `reset`.
  public func broken(self : Verifier) : Bool = switch (self.state) {
    case (#failed _) true;
    case _ false;
  };

  /// Why the last chunk was rejected, or `null` while the verifier has not
  /// failed. For the caller's error message; `reset` clears it.
  public func rejection(self : Verifier) : ?Reject = switch (self.state) {
    case (#failed r) ?r;
    case _ null;
  };

  /// Advance the verifier by the next chunk of leaves (32 bytes each), with
  /// the proof `next` for the leaves after the chunk: the chunk is checked
  /// against the root and accepted if it checks out (`true`); otherwise the
  /// verifier fails (`false`). An empty `next` claims that the chunk is the
  /// last one. Allocation-free.
  ///
  /// `false` on a running verifier means it has failed, with the reason in
  /// `rejection`; on a verifier that is not running (idle, done or failed)
  /// nothing changes and the call returns `false`.
  public func advance(self : Verifier, leaves : [Blob], next : [Blob]) : Bool {
    if (self.state != #running) return false;
    let tree = self.tree;
    // The verifier takes trees of up to 2^maxDepth leaves (see `new`),
    // whose proofs have at most one peak per level. A longer proof is not
    // walked.
    let maxDepth = tree.hasher.size() - 2 : Nat;
    // At most 2^maxDepth leaves, and no more than the tree holds with a root
    // (fewer for a zero-padded tree of a smaller depth).
    let atDepth : Nat64 = 1 << maxDepth.toNat64();
    let capacity = tree.capacity();
    let maxLeaves = if (capacity < atDepth) capacity else atDepth;
    if (leaves.size() == 0) return fail(self, failedEmptyChunk);
    if (next.size() > maxDepth) return fail(self, failedTooLongProof);
    if (not wellFormed(leaves)) return fail(self, failedMalformedLeaf);
    if (not wellFormed(next)) return fail(self, failedMalformedProof);
    if (leaves.size().toNat64() > maxLeaves - tree.count) return fail(self, failedTooManyLeaves);
    // 1. Add the chunk, in pairs. 2. Close the tree with the proof. Each
    // fails only on two equal siblings, and only with `checked`: `close`'s
    // own depth guard cannot trigger for a proof bounded by maxDepth.
    if (not tree.addAll(leaves, 0, leaves.size(), self.checked)) return fail(self, failedEqualSiblings);
    if (not tree.close(next, self.checked)) return fail(self, failedEqualSiblings);
    // 3. Compare the result with the root.
    if (not tree.spare().equalsBlob32(self.root)) return fail(self, failedRootMismatch);
    // 4. Keep the grown tree.
    if (next.size() == 0) self.state := #done;
    true;
  };

  // The failed states, allocated once: `#failed` carries its reason, so a
  // fresh one would be a small heap value, and a rejection must allocate
  // nothing. `fail` assigns one of these.
  let failedEmptyChunk : State = #failed(#emptyChunk);
  let failedTooLongProof : State = #failed(#tooLongProof);
  let failedMalformedLeaf : State = #failed(#malformedLeaf);
  let failedMalformedProof : State = #failed(#malformedProof);
  let failedTooManyLeaves : State = #failed(#tooManyLeaves);
  let failedEqualSiblings : State = #failed(#equalSiblings);
  let failedRootMismatch : State = #failed(#rootMismatch);

  func fail(self : Verifier, failed : State) : Bool {
    self.state := failed;
    false;
  };
};
