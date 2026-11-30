// @testmode wasi
// The zero-padded preset on real Ethereum beacon blocks
// (test/support/vectors/EthereumBeacon.mo, from scripts/vectors/generate.py).
// The leaves are SSZ containers, whose roots are zero-padded trees as well,
// so `ZeroPadded.merkleize` computes them here too.
import Hasher "mo:sha2/Hasher/Sha256";
import Chunks "../../src/Chunks";
import MerkleTree "../../src/MerkleTree";
import Peaks "../../src/Peaks";
import ZeroPadded "../../src/ZeroPadded";
import Array "mo:core/Array";
import Nat "mo:core/Nat";
import Fixtures "../support/Fixtures";
import Bytes "../support/Bytes";
import Beacon "../support/vectors/EthereumBeacon";

let { chunks; uint64; unhex } = Bytes;
let { slice; flip } = Fixtures;

// Deposits.
//
// The deposit contract keeps a zero-padded tree of 2^32 places and mixes the
// number of deposits into its root. A deposit's proof has the 32 siblings of
// that tree and, as a 33rd, the length chunk. The leaf is the root of the
// DepositData container: pubkey (48 bytes, 2 chunks), withdrawal credentials,
// amount, signature (96 bytes, 3 chunks), 4 fields.
do {
  let root = Beacon.depositRoot;
  for (d in Beacon.deposits.values()) {
    let leaf = ZeroPadded.merkleize(
      [
        ZeroPadded.merkleize(chunks(d.pubkey), ?2),
        d.withdrawalCredentials,
        uint64(d.amount),
        ZeroPadded.merkleize(chunks(d.signature), ?4),
      ],
      ?4,
    );
    // the whole proof, as is_valid_merkle_branch with depth 33
    assert ZeroPadded.verifyBranch(leaf, d.index, d.proof, root);
    assert not ZeroPadded.verifyBranch(leaf, d.index + 1, d.proof, root);
    assert not ZeroPadded.verifyBranch(flip(leaf), d.index, d.proof, root);
    // the tree of 2^32 places, then the length mixed in
    assert d.proof[32] == uint64(Beacon.depositCount);
    let node = Hasher.new();
    node.loadBlob32(leaf);
    Peaks.foldBranch(node, d.index.toNat64(), slice(d.proof, 0, 32), false);
    assert ZeroPadded.mixInLength(node.readSum(), Beacon.depositCount) == root;
  };
};

// Withdrawals.
//
// The withdrawals of an execution payload are an SSZ list of at most 16: a
// zero-padded tree of depth 4 with the length mixed in. A withdrawal is a
// container of 4 fields: index, validator index, address (20 bytes), amount.
do {
  let leaves = Beacon.withdrawals.map<{ index : Nat; validatorIndex : Nat; address : Blob; amount : Nat }, Blob>(
    func(w) = ZeroPadded.merkleize([uint64(w.index), uint64(w.validatorIndex), chunks(w.address)[0], uint64(w.amount)], ?4)
  );
  let t = ZeroPadded.new(4);
  for (l in leaves.values()) t.add(l);
  assert t.rootWithLength() == Beacon.withdrawalsRoot;
  assert ZeroPadded.mixInLength(ZeroPadded.merkleize(leaves, ?16), leaves.size()) == Beacon.withdrawalsRoot;
};

// Transactions.
//
// The transactions are an SSZ list of at most 2^20 byte lists of at most 2^30
// bytes each: every transaction is a zero-padded tree of 2^25 chunks with its
// length in bytes mixed in, and the list a tree of 2^20 places with the
// number of transactions mixed in.
do {
  let roots = Beacon.transactions.map<Text, Blob>(
    func(hex) {
      let tx = unhex(hex);
      ZeroPadded.mixInLength(ZeroPadded.merkleize(chunks(tx), ?(2 ** 25)), tx.size());
    }
  );
  let n = roots.size();
  let t = ZeroPadded.new(20);
  for (r in roots.values()) t.add(r);
  assert t.rootWithLength() == Beacon.transactionsRoot;
  let inner = ZeroPadded.merkleize(roots, ?(2 ** 20));
  assert ZeroPadded.mixInLength(inner, n) == Beacon.transactionsRoot;

  // The whole tree gives the same root, and branches of 20 levels that
  // verify against it.
  let full = ZeroPadded.merkleTree(roots, 20);
  assert full.root() == inner;
  for (i in [0, n / 2, n - 1 : Nat].values()) {
    let branch = full.branch(i);
    assert branch.size() == 20;
    assert ZeroPadded.verifyBranch(roots[i], i, branch, inner);
  };

  // Verified in chunks against the inner root.
  let v = ZeroPadded.verifier(20);
  v.reset(inner);
  var from = 0;
  for (e in [1, 50, 64, n].values()) {
    assert v.advance(slice(roots, from, e), full.rightPeaks(e));
    from := e;
  };
  assert v.complete();
};
