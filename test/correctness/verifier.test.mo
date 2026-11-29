// @testmode wasi
// The chunk verifier on its own tree, for all three formats: honest chunk
// sequences are accepted, every kind of forgery is rejected and fails the
// verifier for good.
import Bitcoin "../../src/Bitcoin";
import Bagged "../../src/Bagged";
import ZeroPadded "../../src/ZeroPadded";
import Chunks "../../src/Chunks";
import MerkleTree "../../src/MerkleTree";
import Array "mo:core/Array";
import Nat "mo:core/Nat";
import Fixtures "../support/Fixtures";
import Reference "../support/Reference";

let { leaf; leaves; slice; flip; flipFirst; depthFor } = Fixtures;

let depth = 9;

// Runs the whole battery of chunk sequences against one list.
//
// Random-looking chunk sequences are accepted chunk by chunk. A forged leaf,
// a dropped or wrong peak, a peak too many, a wrong root and a chunk after
// completion are rejected, and a rejected chunk fails the verifier for good.
//
// `make` creates a fresh verifier for a root. `minimal` tells whether the
// format's root is complete exactly when the last leaf is in (Bitcoin and
// bagged); a zero-padded tree is complete only at its full depth.
func battery(ls : [Blob], full : MerkleTree.MerkleTree, root : Blob, make : Blob -> Chunks.Verifier, minimal : Bool) {
  let n = ls.size();
  for (step in ([1, 2, 3, 5, 8, 1000] : [Nat]).values()) {
    let v = make(root);
    var m = 0;
    for (m2 in Fixtures.chunkEnds(n, step).values()) {
      let chunk = slice(ls, m, m2);
      let p = full.rightPeaks(m2);

      // Each rejection is tried on a fresh verifier brought to the same
      // point. It must fail the verifier, which then rejects even the
      // honest chunk.
      func rejected(c : [Blob], proof : [Blob]) {
        let w = make(root);
        if (m > 0) assert w.advance(slice(ls, 0, m), full.rightPeaks(m));
        assert not w.advance(c, proof);
        assert w.broken() and not w.complete();
        assert not w.advance(chunk, p);
      };
      rejected(chunk, p.concat([leaf(999)]));
      if (p.size() > 0) {
        rejected(chunk, slice(p, 1, p.size()));
        rejected(chunk, flipFirst(p));
      };
      rejected(flipFirst(chunk), p);
      rejected([], p);

      // the honest chunk is accepted
      assert not v.broken();
      assert v.count() == m.toNat64();
      assert v.advance(chunk, p);
      assert v.count() == m2.toNat64();
      if (minimal) assert v.complete() == (m2 == n);
      m := m2;
    };
    assert v.complete();
    // nothing is accepted after completion
    assert not v.advance([ls[0]], []);
  };
  assert not make(flip(root)).advance(ls, []);

  // Malformed input is rejected, not trapped on, and fails the verifier.
  for (bad in [(Array.tabulate<Blob>(n, func(i) = if (i == 0) ("short" : Blob) else ls[i]), [] : [Blob]), (ls, [("short" : Blob)])].values()) {
    let w = make(root);
    assert not w.advance(bad.0, bad.1) and w.broken();
  };
  assert make(root).advance(ls, []);
};

for (n in ([1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 23, 31, 32, 33, 64, 100, 257] : [Nat]).values()) {
  let ls = leaves(n);
  battery(ls, Bitcoin.merkleTree(ls), Reference.bitcoin(ls), func(r) { let v = Bitcoin.verifier(10); v.reset(r); v }, true);
  battery(ls, Bagged.merkleTree(ls), Reference.bagged(ls), func(r) { let v = Bagged.verifier(10); v.reset(r); v }, true);
  battery(ls, ZeroPadded.merkleTree(ls, depth), Reference.padded(ls, depth), func(r) { let v = ZeroPadded.verifier(depth); v.reset(r); v }, false);

  // More leaves than the verifier has room for are rejected.
  let d = depthFor(n);
  let fits = Bitcoin.verifier(d);
  fits.reset(Reference.bitcoin(ls));
  assert fits.advance(ls, []);
  if (d > 0) {
    let tight = Bitcoin.verifier(d - 1 : Nat);
    tight.reset(Reference.bitcoin(ls));
    assert not tight.advance(ls, []);
  };
};

// Every kind of rejection names its reason.
//
// The reason is kept in the failed state (`rejection`), for the canister's
// error message, and `reset` clears it. Checks in their order: a reason
// found up front leaves the tree untouched; equal siblings and a root
// mismatch are found after the leaves are added.
do {
  let ls = leaves(4);
  let root = Reference.bitcoin(ls);
  let full = Bitcoin.merkleTree(ls);
  func fails(chunk : [Blob], proof : [Blob], why : Chunks.Reject) {
    let v = Bitcoin.verifier(10);
    v.reset(root);
    assert v.rejection() == null;
    assert not v.advance(chunk, proof) and v.rejection() == ?why;
    // the reason survives further calls and is cleared by reset
    assert not v.advance(ls, []) and v.rejection() == ?why;
    v.reset(root);
    assert v.rejection() == null and v.advance(ls, []);
  };
  fails([], [], #emptyChunk);
  fails(ls, Array.tabulate<Blob>(11, func(i) = leaf(i)), #tooLongProof);
  fails([("short" : Blob)], [], #malformedLeaf);
  fails(ls, [("short" : Blob)], #malformedProof);
  fails(leaves(2000), [], #tooManyLeaves);
  // Equal siblings in adding: two equal leaves, and the same pair twice,
  // which makes two equal nodes one level up. In closing: a proof peak
  // equal to the tree's.
  fails([ls[0], ls[0], ls[2], ls[3]], [], #equalSiblings);
  fails([ls[0], ls[1], ls[0], ls[1]], [], #equalSiblings);
  fails(slice(ls, 0, 2), [Reference.dsha(ls[0], ls[1])], #equalSiblings);
  fails([flip(ls[0]), ls[1], ls[2], ls[3]], [], #rootMismatch);
  // an idle verifier refuses without a reason: it has not failed
  let idle = Bitcoin.verifier(10);
  assert not idle.advance(ls, []) and idle.rejection() == null and not idle.broken();
};

// The known limit: a whole level verifies as a shorter list.
//
// A Merkle root does not say how deep the tree is. The 4 nodes of the level
// above the 8 leaves are, as a list of 4 leaves, a tree with the same root,
// and the verifier accepts them as such. The caller must know the leaf count
// from elsewhere.
// `reset` runs one verifier for one upload after another: after completion,
// after a failure and mid-upload, the tree is emptied and another list
// verifies against the new root.
do {
  let a = leaves(5);
  let b = leaves(9);
  // idle from construction: nothing is accepted before the first reset
  let v = Bitcoin.verifier(10);
  assert v.count() == 0 and not v.complete() and not v.broken();
  assert not v.advance(a, []) and not v.broken();
  v.reset(Reference.bitcoin(a));
  assert v.advance(a, []) and v.complete();

  // after completion
  v.reset(Reference.bitcoin(b));
  assert v.count() == 0 and not v.complete() and not v.broken();
  assert v.advance(b, []) and v.complete();

  // after a failure
  v.reset(Reference.bitcoin(a));
  assert not v.advance(flipFirst(a), []) and v.broken();
  v.reset(Reference.bitcoin(a));
  assert not v.broken() and v.advance(a, []) and v.complete();

  // mid-upload
  v.reset(Reference.bitcoin(b));
  assert v.advance(slice(b, 0, 4), Bitcoin.merkleTree(b).rightPeaks(4));
  v.reset(Reference.bitcoin(a));
  assert v.count() == 0 and v.advance(a, []) and v.complete();
};

do {
  let eight = leaves(8);
  let level1 = Array.tabulate<Blob>(4, func(i) = Reference.dsha(eight[2 * i], eight[2 * i + 1]));
  assert Bitcoin.merkleRoot(level1) == Reference.bitcoin(eight);
  let v = Bitcoin.verifier(10);
  v.reset(Reference.bitcoin(eight));
  assert v.advance(level1, []) and v.complete() and v.count() == 4;
};
