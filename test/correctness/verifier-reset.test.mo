// @testmode wasi
// The chunk verifier reused with `reset`: one verifier per format serves
// every upload, one after another, whatever the upload before left in it.
//
// Honest chunks are accepted. A chunk that is refused before anything is
// added (empty, malformed, too long a proof, too many leaves) fails the
// verifier but leaves the tree untouched. One that fails after adding fails
// it for good. `reset` recovers the verifier from every ending: running,
// done and failed.
import Peaks "../../src/Peaks";
import Bitcoin "../../src/Bitcoin";
import Bagged "../../src/Bagged";
import ZeroPadded "../../src/ZeroPadded";
import Chunks "../../src/Chunks";
import MerkleTree "../../src/MerkleTree";
import Array "mo:core/Array";
import Nat "mo:core/Nat";
import Nat64 "mo:core/Nat64";
import Fixtures "../support/Fixtures";
import Reference "../support/Reference";

let { leaf; leaves; slice; flipFirst } = Fixtures;

let depth = 9;
// The trees of the formats, each with its format's rules; handed to the
// verifiers below, which own them from then on.
let trees = [Bitcoin.withDepth(depth), Bagged.withDepth(depth), ZeroPadded.new(depth)];
// Each preset recognises its own trees.
assert Bitcoin.isBitcoin(trees[0]) and not Bitcoin.isBitcoin(trees[1]) and not Bitcoin.isBitcoin(trees[2]);
assert Bagged.isBagged(trees[1]) and not Bagged.isBagged(trees[0]) and not Bagged.isBagged(trees[2]);
assert ZeroPadded.depthOf(trees[2]) == ?depth and ZeroPadded.depthOf(trees[0]) == null and ZeroPadded.depthOf(trees[1]) == null;

// The rules of different formats differ, and so do two zero-padded depths.
assert not Peaks.sameRules(trees[0], trees[1]) and not Peaks.sameRules(trees[1], trees[2]);
assert not Peaks.sameRules(ZeroPadded.new(3), ZeroPadded.new(4)) and Peaks.sameRules(ZeroPadded.new(4), ZeroPadded.new(4));
// The same depth with another table is not the same rules either.
assert not Peaks.sameRules(ZeroPadded.new(4), Peaks.withDepth(4, false, #zeros({ table = Peaks.zeros(4, true); depth = 4 })));

// The capacity is what the slots hold, or for a zero-padded tree no more
// than its places.
assert Bitcoin.withDepth(depth).capacity().toNat() + 1 == 2 ** (depth + 1);
assert ZeroPadded.new(depth).capacity().toNat() == 2 ** depth;
assert Peaks.withDepth(10, false, ZeroPadded.fillOf(5)).capacity() == 32;
assert Peaks.withDepth(3, false, ZeroPadded.fillOf(5)).capacity() == 15;

// A zero-padded tree whose slots reach deeper than its padding: a chunk
// beyond its places is rejected, not trapped on, and `reset` recovers the
// verifier.
do {
  let wide = Peaks.withDepth(10, false, ZeroPadded.fillOf(5));
  let ls = leaves(33);
  let root = Reference.padded(slice(ls, 0, 32), 5);
  let v = Chunks.new(wide, false);
  v.reset(root);
  assert not v.advance(ls, []) and v.broken() and v.count() == 0;
  v.reset(root);
  assert v.advance(slice(ls, 0, 32), []) and v.complete();
};

// The verifier's limit is 2^d for a tree of d + 2 hashers. A tree from
// `new(5)` has three slots and a capacity of 7, but verifies 4 leaves.
do {
  let ls = leaves(5);
  let t = Bitcoin.new(5);
  assert t.capacity() == 7;
  let v = Chunks.new(t, true);
  v.reset(Reference.bitcoin(ls));
  assert not v.advance(ls, []);
  let four = slice(ls, 0, 4);
  v.reset(Reference.bitcoin(four));
  assert v.advance(four, []);
};

let sizes : [Nat] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 23, 31, 32, 33, 64, 100, 257];

// `Chunks.new` directly, with the check for equal siblings in Bitcoin: one
// verifier per format, created once (idle, without a root) and `reset` for
// every use below.
let verifiers = [Chunks.new(trees[0], true), Chunks.new(trees[1], false), Chunks.new(trees[2], false)];
for (n in sizes.values()) {
  let ls = leaves(n);
  let kinds : [(Chunks.Verifier, MerkleTree.MerkleTree, Blob)] = [
    (verifiers[0], Bitcoin.merkleTree(ls), Reference.bitcoin(ls)),
    (verifiers[1], Bagged.merkleTree(ls), Reference.bagged(ls)),
    (verifiers[2], ZeroPadded.merkleTree(ls, depth), Reference.padded(ls, depth)),
  ];
  for ((v, full, root) in kinds.values()) {
    // Refused up front: nothing is added and the count stays 0, but the
    // verifier fails.
    do {
      let p = full.rightPeaks(n);
      let bads : [([Blob], [Blob])] = [
        ([], p),
        (ls, [("short" : Blob)]),
        ([("short" : Blob)], p),
        (ls, Array.tabulate<Blob>(depth + 1, func(i) = leaf(900 + i))),
        (Array.tabulate<Blob>(2 ** depth + 1, func(i) = leaf(i)), []),
      ];
      for ((c, pr) in bads.values()) {
        v.reset(root);
        assert not v.advance(c, pr) and v.broken() and v.count() == 0;
      };
    };

    // Honest chunks of every length pattern, one upload after another on
    // the same verifier.
    for (step in ([1, 2, 3, 5, 8, 1000] : [Nat]).values()) {
      v.reset(root);
      assert v.count() == 0 and not v.broken();
      for (m2 in Fixtures.chunkEnds(n, step).values()) {
        let m = v.count().toNat();
        assert v.advance(slice(ls, m, m2), full.rightPeaks(m2)) and v.count() == m2.toNat64();
      };
      assert v.complete() and not v.broken();
      assert not v.advance([ls[0]], []);
    };

    // A forged leaf, at each chunk in turn: refused, and nothing after it
    // is accepted, not even the honest chunk.
    var cut = 0;
    while (cut < n) {
      let cut2 = if (cut + 5 >= n) n else cut + 5;
      v.reset(root);
      if (cut > 0) assert v.advance(slice(ls, 0, cut), full.rightPeaks(cut));
      let chunk = slice(ls, cut, cut2);
      let p = full.rightPeaks(cut2);
      assert not v.advance(flipFirst(chunk), p);
      assert v.broken() and not v.complete();
      assert not v.advance(chunk, p);
      cut := cut2;
    };

    // A wrong peak fails it too.
    if (n > 1) {
      v.reset(root);
      let p = full.rightPeaks(1);
      assert not v.advance([ls[0]], flipFirst(p));
      assert v.broken();
    };
  };
};

// The presets' own form, reused the same way.
let presets = [Bitcoin.verifier(depth), Bagged.verifier(depth), ZeroPadded.verifier(depth)];
for (n in ([1, 2, 7, 23, 100] : [Nat]).values()) {
  let ls = leaves(n);
  let cut = (n + 1) / 2;
  let runs : [(Chunks.Verifier, MerkleTree.MerkleTree, Blob)] = [
    (presets[0], Bitcoin.merkleTree(ls), Reference.bitcoin(ls)),
    (presets[1], Bagged.merkleTree(ls), Reference.bagged(ls)),
    (presets[2], ZeroPadded.merkleTree(ls, depth), Reference.padded(ls, depth)),
  ];
  for ((v, full, root) in runs.values()) {
    v.reset(root);
    assert v.count() == 0 and not v.complete();
    assert v.advance(slice(ls, 0, cut), full.rightPeaks(cut));
    if (cut < n) assert v.advance(slice(ls, cut, n), []);
    assert v.count() == n.toNat64() and not v.broken();
  };
  // a zero-padded tree is complete only at its full depth
  assert runs[0].0.complete() and runs[1].0.complete();

  // As `new` does, these check for equal siblings in Bitcoin only.
  if (n >= 2) {
    let twice = Array.tabulate<Blob>(n, func(i) = if (i == 1) ls[0] else ls[i]);
    presets[0].reset(Reference.bitcoin(twice));
    assert not presets[0].advance(twice, []);
    presets[1].reset(Reference.bagged(twice));
    assert presets[1].advance(twice, []);
    presets[2].reset(Reference.padded(twice, depth));
    assert presets[2].advance(twice, []);
  };
};

// The proof length limit.
//
// A proof may have one peak per level and no more: 8 leaves, the first one
// sent alone, in a verifier of depth 3.
do {
  let eight = leaves(8);
  let full = Bitcoin.merkleTree(eight);
  let p = full.rightPeaks(1);
  assert p.size() == 3;
  let v = Bitcoin.verifier(3);
  v.reset(Reference.bitcoin(eight));
  let w = Bitcoin.verifier(3);
  w.reset(Reference.bitcoin(eight));
  assert not w.advance([eight[0]], p.concat([leaf(999)]));
  assert v.advance([eight[0]], p);
  assert v.advance(slice(eight, 1, 8), []) and v.complete();
};
