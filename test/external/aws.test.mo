// @testmode wasi
// The bagged preset against the published test values of AWS Glacier's tree
// hash (test/support/vectors/AwsTreeHash.mo, from scripts/vectors/generate.py):
// a bagged tree over the SHA-256 of every 1 MiB piece of the data.
import Sha256 "mo:sha2/Sha256";
import Bagged "../../src/Bagged";
import MerkleTree "../../src/MerkleTree";
import Peaks "../../src/Peaks";
import Array "mo:core/Array";
import Nat "mo:core/Nat";
import Aws "../support/vectors/AwsTreeHash";

let mib = Aws.mib;

// `length` copies of `byte` in pieces of 1 MiB, the last one shorter; one
// empty piece for no data.
func pieces(byte : Nat8, length : Nat) : [Blob] {
  if (length == 0) return [""];
  Array.tabulate<Blob>(
    (length + mib - 1) / mib,
    func(k) = Array.repeat<Nat8>(byte, Nat.min(mib, length - k * mib)).toBlob(),
  );
};

// The tree hash, built leaf by leaf from the messages and in one shot from
// their hashes, and the inclusion proof of every leaf against it.
for (h in Aws.hashes.values()) {
  let ps = pieces(h.byte, h.length);
  let t = Bagged.new(ps.size());
  let digest = Sha256.new();
  for (p in ps.values()) t.addMessage(digest, p);
  assert t.root() == h.root;

  let leaves = ps.map<Blob, Blob>(func(p) = Sha256.fromBlob(p));
  assert Bagged.merkleRoot(leaves) == h.root;
  let full = Bagged.merkleTree(leaves);
  for (i in Nat.range(0, leaves.size())) {
    assert Bagged.verifyInclusion(leaves[i], i, leaves.size(), full.branch(i), h.root);
  };
};
