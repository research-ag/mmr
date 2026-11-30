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

// The byte at `pos` of data given as runs of one byte value.
func byteAt(runs : [(Nat8, Nat)], pos : Nat) : Nat8 {
  var start = 0;
  for ((b, len) in runs.values()) {
    if (pos < start + len) return b;
    start += len;
  };
  0;
};

// The pieces of 1 MiB, the last one shorter; one empty piece for no data.
func pieces(runs : [(Nat8, Nat)]) : [Blob] {
  var total = 0;
  for ((_, len) in runs.values()) total += len;
  if (total == 0) return [""];
  Array.tabulate<Blob>(
    (total + mib - 1) / mib,
    func(k) = Array.tabulate<Nat8>(Nat.min(mib, total - k * mib), func(i) = byteAt(runs, k * mib + i)).toBlob(),
  );
};

// The tree hash, built leaf by leaf from the messages and in one shot from
// their hashes, and the inclusion proof of every leaf against it.
for (h in Aws.hashes.values()) {
  let ps = pieces(h.runs);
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
