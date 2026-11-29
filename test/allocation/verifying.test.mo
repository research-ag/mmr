// @testmode wasi
// The allocation claims of verifying: a proof is verified with one hasher
// whatever the tree size and the position, a chunk is verified with nothing
// at all, and a verifier on a caller's tree is one small record.
//
// The counter behind the measurements is maintained only in compiled wasm,
// hence the wasi test mode.
import Peaks "../../src/Peaks";
import Bitcoin "../../src/Bitcoin";
import Bagged "../../src/Bagged";
import ZeroPadded "../../src/ZeroPadded";
import Chunks "../../src/Chunks";
import MerkleTree "../../src/MerkleTree";
import Hasher "mo:sha2/Hasher/Sha256";
import Sha256 "mo:sha2/Sha256";
import Array "mo:core/Array";
import Nat "mo:core/Nat";
import Text "mo:core/Text";
import Allocation "../support/Allocation";
import Fixtures "../support/Fixtures";

let { alloc; check } = Allocation;
let { oneHasher } = Allocation.units();

let n = 1000;
let depth = 10;
let ls = Fixtures.leaves(n);

// Branches.
//
// Folding a branch allocates nothing. The verifying functions make one
// hasher of their own.
do {
  let full = Bitcoin.merkleTree(ls);
  let root = full.root();
  let branch = full.branch(617);
  let node = Hasher.new();
  node.loadBlob32(ls[617]);
  check("foldBranch", alloc(func() { Peaks.foldBranch(node, 617, branch, true) }), 0);
  assert node.equalsBlob32(root);
  check("Bitcoin.verifyBranch", alloc(func() { assert Bitcoin.verifyBranch(ls[617], 617, branch, root) }), oneHasher);
  let gFull = Bagged.merkleTree(ls);
  let path = gFull.branch(617);
  check("Bagged.verifyInclusion", alloc(func() { assert Bagged.verifyInclusion(ls[617], 617, n, path, gFull.root()) }), oneHasher);
};

// Inclusion proofs: one hasher, whatever the tree size and position.
//
// A failing proof costs no more than a passing one.
do {
  let noRoot = Sha256.fromBlob("no root at all");
  for (k in ([1, 2, 5, 1000] : [Nat]).values()) {
    let part = Array.tabulate<Blob>(k, func(i) = ls[i]);
    let bFull = Bitcoin.merkleTree(part);
    let gFull = Bagged.merkleTree(part);
    let zFull = ZeroPadded.merkleTree(part, depth);
    let (bRoot, gRoot, zRoot) = (bFull.root(), gFull.root(), zFull.root());
    for (i in ([0, k / 2, k - 1] : [Nat]).values()) {
      let suffix = ", leaf " # i.toText() # " of " # k.toText();
      let bb = bFull.branch(i);
      check("Bitcoin.verifyBranch" # suffix, alloc(func() { assert Bitcoin.verifyBranch(part[i], i, bb, bRoot) }), oneHasher);
      let gp = gFull.branch(i);
      check("Bagged.verifyInclusion" # suffix, alloc(func() { assert Bagged.verifyInclusion(part[i], i, k, gp, gRoot) }), oneHasher);
      let zb = zFull.branch(i);
      check("ZeroPadded.verifyBranch" # suffix, alloc(func() { assert ZeroPadded.verifyBranch(part[i], i, zb, zRoot) }), oneHasher);
      check("Bitcoin.verifyBranch, failing" # suffix, alloc(func() { assert not Bitcoin.verifyBranch(part[i], i, bb, noRoot) }), oneHasher);
    };
  };
};

// The chunk verifier, accepting and rejecting.
//
// Verifying a chunk allocates nothing, whether it is accepted or rejected.
// A rejection fails a verifier, so a spare one takes it.
do {
  let kinds : [(Text, MerkleTree.MerkleTree, Blob -> Chunks.Verifier)] = [
    ("Bitcoin", Bitcoin.merkleTree(ls), func(r : Blob) : Chunks.Verifier { let v = Bitcoin.verifier(depth); v.reset(r); v }),
    ("bagged", Bagged.merkleTree(ls), func(r : Blob) : Chunks.Verifier { let v = Bagged.verifier(depth); v.reset(r); v }),
    ("zero-padded", ZeroPadded.merkleTree(ls, depth), func(r : Blob) : Chunks.Verifier { let v = ZeroPadded.verifier(depth); v.reset(r); v }),
  ];
  for ((name, full, make) in kinds.values()) {
    let v = make(full.root());
    var m = 0;
    for (m2 in ([1, 2, 300, 617, 999, 1000] : [Nat]).values()) {
      let chunk = Array.tabulate<Blob>(m2 - m, func(i) = ls[m + i]);
      let forged = Array.tabulate<Blob>(m2 - m, func(i) = if (i == 0) ls[(m + 500) % n] else ls[m + i]);
      let proof = full.rightPeaks(m2);
      let spare = make(full.root());
      check(name # ": advance rejected, to " # m2.toText(), alloc(func() { assert not spare.advance(forged, proof) }), 0);
      check(name # ": advance, to " # m2.toText(), alloc(func() { assert v.advance(chunk, proof) }), 0);
      m := m2;
    };
    assert v.complete();
  };
};

// The verifier itself.
//
// A verifier is its tree plus one small record, whatever the depth, and
// the presets' form is the same. The zero-padded fill is a small record
// over the constant table.
do {
  let full = Bitcoin.merkleTree(ls);
  let root = full.root();
  let pool = alloc(func() { ignore Peaks.withDepth(depth, true, #copy) });
  let record = (alloc(func() { ignore Chunks.new(Peaks.withDepth(depth, true, #copy), true) }) - pool) : Nat;
  assert record > 0 and record <= 128; // four fields, two of them mutable
  let deepPool = alloc(func() { ignore Peaks.withDepth(40, true, #copy) });
  check("Chunks.new, depth 40", alloc(func() { ignore Chunks.new(Peaks.withDepth(40, true, #copy), true) }), deepPool + record);
  check("Bitcoin.verifier", alloc(func() { ignore Bitcoin.verifier(depth) }), pool + record);
  let singlePool = alloc(func() { ignore Peaks.withDepth(depth, false, #skip) });
  check("Bagged.verifier", alloc(func() { ignore Bagged.verifier(depth) }), singlePool + record);
  let fillRecord = alloc(func() { ignore ZeroPadded.fillOf(depth) });
  assert fillRecord > 0 and fillRecord <= 96; // the small record; the table is shared, not built
  check("ZeroPadded.verifier", alloc(func() { ignore ZeroPadded.verifier(depth) }), singlePool + record + fillRecord);

  // Chunks at odd and even offsets are accepted with nothing allocated.
  let v = Chunks.new(Peaks.withDepth(depth, true, #copy), true);
  check("reset from idle", alloc(func() { v.reset(root) }), 0);
  var m = 0;
  for (m2 in ([1, 2, 300, 617] : [Nat]).values()) {
    let chunk = Array.tabulate<Blob>(m2 - m, func(i) = ls[m + i]);
    let proof = full.rightPeaks(m2);
    check("advance, to " # m2.toText(), alloc(func() { assert v.advance(chunk, proof) }), 0);
    m := m2;
  };

  // Then a forged chunk, which fails the verifier, and refusals, which
  // allocate nothing either.
  let rest = Array.tabulate<Blob>(n - m, func(i) = ls[m + i]);
  let forged = Array.tabulate<Blob>(n - m, func(i) = if (i == 7) ls[0] else ls[m + i]);
  let long = Array.tabulate<Blob>(depth + 1, func(i) = ls[i]);
  check("too long a proof", alloc(func() { assert not v.advance(rest, long) }), 0);
  check("advance rejected", alloc(func() { assert not v.advance(forged, []) }), 0);
  check("broken", alloc(func() { assert v.broken() and not v.advance(rest, []) }), 0);

  // `reset` recovers the failed verifier for the next upload, allocating
  // nothing, and the whole list verifies again on the same tree.
  check("reset", alloc(func() { v.reset(root) }), 0);
  assert not v.broken() and v.advance(ls, []) and v.complete();
};
