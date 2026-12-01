// @testmode wasi
// The Bitcoin preset on real blocks (test/support/vectors/BitcoinBlocks.mo,
// from scripts/vectors/generate.py): the Merkle root of each block's header,
// and the Merkle proofs an Esplora server gives for its transactions.
import Bitcoin "../../src/Bitcoin";
import Chunks "../../src/Chunks";
import MerkleTree "../../src/MerkleTree";
import Peaks "../../src/Peaks";
import Nat64 "mo:core/Nat64";
import Fixtures "../support/Fixtures";
import Blocks "../support/vectors/BitcoinBlocks";

let { slice; flip } = Fixtures;

// Roots and branches.
//
// For blocks of 1 to 7, 9, 11, 13, 15 and 383 transactions, every way of
// computing the root gives the root of the header, and the branches the
// server gives are those of `MerkleTree.branch` and verify.
for (b in Blocks.blocks.values()) {
  let n = b.txids.size();
  assert not Bitcoin.mutated(b.txids);
  assert Bitcoin.merkleRoot(b.txids) == b.root;

  let t = Bitcoin.new(n);
  for (txid in b.txids.values()) t.add(txid);
  assert t.root() == b.root;

  let c = Bitcoin.new(n);
  for (txid in b.txids.values()) assert c.addChecked(txid);
  assert c.root() == b.root;

  let full = Bitcoin.merkleTree(b.txids);
  assert full.root() == b.root;
  for ({ index; branch } in b.branches.values()) {
    assert full.branch(index) == branch;
    assert Bitcoin.verifyBranch(b.txids[index], index, branch, b.root);
    assert not Bitcoin.verifyBranch(flip(b.txids[index]), index, branch, b.root);
  };
};

// Chunked verification.
//
// The last and largest block (383 transactions), uploaded in chunks with the proofs of
// `MerkleTree.rightPeaks`, is accepted against the root of its header, by a
// verifier that is reset for it after a failed upload against a wrong root.
do {
  let block = Blocks.blocks[Blocks.blocks.size() - 1];
  let txids = block.txids;
  let n = txids.size();
  let ends = [1, 2, 100, 255, 256, 257, n - 1 : Nat, n];
  let full = Bitcoin.merkleTree(txids);

  let v = Bitcoin.verifier(9);
  v.reset(flip(block.root));
  assert not v.advance(slice(txids, 0, ends[0]), full.rightPeaks(ends[0]));
  assert v.broken();

  v.reset(block.root);
  var from = 0;
  for (e in ends.values()) {
    assert not v.complete();
    assert v.advance(slice(txids, from, e), full.rightPeaks(e));
    from := e;
  };
  assert v.complete() and v.count().toNat() == n;
};
