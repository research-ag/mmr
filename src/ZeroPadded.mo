/// Preset: the ZERO-PADDED tree. Every node is a single SHA-256 of its two
/// children, and the tree has a fixed number of leaf places, a power of two:
/// the places that are not used count as 32 zero bytes. This is the
/// Merkleization of SSZ, the serialization of Ethereum's consensus layer,
/// where the leaves are called chunks; the incremental tree of Ethereum's
/// deposit contract and the file trees of BitTorrent v2 are built the same
/// way.
///
/// The unused places are never hashed. An all-zero subtree has a root that
/// depends only on its height, so those roots are a small table of constants
/// (`zeroHashes`), and a node without a right sibling is combined with the
/// constant of its height.
///
/// === The length ===
///
/// A real leaf of 32 zero bytes at the end cannot be told from padding: the
/// lists `[a, b, c]` and `[a, b, c, 0]` have the same root. Where the length
/// can vary, SSZ therefore hashes it in at the end, `H(root ++ length)`
/// (`mixInLength`, `rootWithLength`). A tree of fixed size needs no such
/// step.

import Hasher "mo:sha2/Hasher/Sha256";
import Nat "mo:core/Nat";
import Nat64 "mo:core/Nat64";
import Chunks "Chunks";
import Peaks "Peaks";
import MerkleTree "MerkleTree";

module {
  /// The roots of all-zero subtrees, for heights 0 to 62: `Z_0` is the
  /// 32 zero bytes and `Z_(k+1) = H(Z_k ++ Z_k)`. These are the zero
  /// hashes of SSZ, hard-coded; the vectors test derives every entry from
  /// the reference.
  public let zeroHashes : [Blob] = [
    "\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00", // 0
    "\f5\a5\fd\42\d1\6a\20\30\27\98\ef\6e\d3\09\97\9b\43\00\3d\23\20\d9\f0\e8\ea\98\31\a9\27\59\fb\4b", // 1
    "\db\56\11\4e\00\fd\d4\c1\f8\5c\89\2b\f3\5a\c9\a8\92\89\aa\ec\b1\eb\d0\a9\6c\de\60\6a\74\8b\5d\71", // 2
    "\c7\80\09\fd\f0\7f\c5\6a\11\f1\22\37\06\58\a3\53\aa\a5\42\ed\63\e4\4c\4b\c1\5f\f4\cd\10\5a\b3\3c", // 3
    "\53\6d\98\83\7f\2d\d1\65\a5\5d\5e\ea\e9\14\85\95\44\72\d5\6f\24\6d\f2\56\bf\3c\ae\19\35\2a\12\3c", // 4
    "\9e\fd\e0\52\aa\15\42\9f\ae\05\ba\d4\d0\b1\d7\c6\4d\a6\4d\03\d7\a1\85\4a\58\8c\2c\b8\43\0c\0d\30", // 5
    "\d8\8d\df\ee\d4\00\a8\75\55\96\b2\19\42\c1\49\7e\11\4c\30\2e\61\18\29\0f\91\e6\77\29\76\04\1f\a1", // 6
    "\87\eb\0d\db\a5\7e\35\f6\d2\86\67\38\02\a4\af\59\75\e2\25\06\c7\cf\4c\64\bb\6b\e5\ee\11\52\7f\2c", // 7
    "\26\84\64\76\fd\5f\c5\4a\5d\43\38\51\67\c9\51\44\f2\64\3f\53\3c\c8\5b\b9\d1\6b\78\2f\8d\7d\b1\93", // 8
    "\50\6d\86\58\2d\25\24\05\b8\40\01\87\92\ca\d2\bf\12\59\f1\ef\5a\a5\f8\87\e1\3c\b2\f0\09\4f\51\e1", // 9
    "\ff\ff\0a\d7\e6\59\77\2f\95\34\c1\95\c8\15\ef\c4\01\4e\f1\e1\da\ed\44\04\c0\63\85\d1\11\92\e9\2b", // 10
    "\6c\f0\41\27\db\05\44\1c\d8\33\10\7a\52\be\85\28\68\89\0e\43\17\e6\a0\2a\b4\76\83\aa\75\96\42\20", // 11
    "\b7\d0\5f\87\5f\14\00\27\ef\51\18\a2\24\7b\bb\84\ce\8f\2f\0f\11\23\62\30\85\da\f7\96\0c\32\9f\5f", // 12
    "\df\6a\f5\f5\bb\db\6b\e9\ef\8a\a6\18\e4\bf\80\73\96\08\67\17\1e\29\67\6f\8b\28\4d\ea\6a\08\a8\5e", // 13
    "\b5\8d\90\0f\5e\18\2e\3c\50\ef\74\96\9e\a1\6c\77\26\c5\49\75\7c\c2\35\23\c3\69\58\7d\a7\29\37\84", // 14
    "\d4\9a\75\02\ff\cf\b0\34\0b\1d\78\85\68\85\00\ca\30\81\61\a7\f9\6b\62\df\9d\08\3b\71\fc\c8\f2\bb", // 15
    "\8f\e6\b1\68\92\56\c0\d3\85\f4\2f\5b\be\20\27\a2\2c\19\96\e1\10\ba\97\c1\71\d3\e5\94\8d\e9\2b\eb", // 16
    "\8d\0d\63\c3\9e\ba\de\85\09\e0\ae\3c\9c\38\76\fb\5f\a1\12\be\18\f9\05\ec\ac\fe\cb\92\05\76\03\ab", // 17
    "\95\ee\c8\b2\e5\41\ca\d4\e9\1d\e3\83\85\f2\e0\46\61\9f\54\49\6c\23\82\cb\6c\ac\d5\b9\8c\26\f5\a4", // 18
    "\f8\93\e9\08\91\77\75\b6\2b\ff\23\29\4d\bb\e3\a1\cd\8e\6c\c1\c3\5b\48\01\88\7b\64\6a\6f\81\f1\7f", // 19
    "\cd\db\a7\b5\92\e3\13\33\93\c1\61\94\fa\c7\43\1a\bf\2f\54\85\ed\71\1d\b2\82\18\3c\81\9e\08\eb\aa", // 20
    "\8a\8d\7f\e3\af\8c\aa\08\5a\76\39\a8\32\00\14\57\df\b9\12\8a\80\61\14\2a\d0\33\56\29\ff\23\ff\9c", // 21
    "\fe\b3\c3\37\d7\a5\1a\6f\bf\00\b9\e3\4c\52\e1\c9\19\5c\96\9b\d4\e7\a0\bf\d5\1d\5c\5b\ed\9c\11\67", // 22
    "\e7\1f\0a\a8\3c\c3\2e\df\be\fa\9f\4d\3e\01\74\ca\85\18\2e\ec\9f\3a\09\f6\a6\c0\df\63\77\a5\10\d7", // 23
    "\31\20\6f\a8\0a\50\bb\6a\be\29\08\50\58\f1\62\12\21\2a\60\ee\c8\f0\49\fe\cb\92\d8\c8\e0\a8\4b\c0", // 24
    "\21\35\2b\fe\cb\ed\dd\e9\93\83\9f\61\4c\3d\ac\0a\3e\e3\75\43\f9\b4\12\b1\61\99\dc\15\8e\23\b5\44", // 25
    "\61\9e\31\27\24\bb\6d\7c\31\53\ed\9d\e7\91\d7\64\a3\66\b3\89\af\13\c5\8b\f8\a8\d9\04\81\a4\67\65", // 26
    "\7c\dd\29\86\26\82\50\62\8d\0c\10\e3\85\c5\8c\61\91\e6\fb\e0\51\91\bc\c0\4f\13\3f\2c\ea\72\c1\c4", // 27
    "\84\89\30\bd\7b\a8\ca\c5\46\61\07\21\13\fb\27\88\69\e0\7b\b8\58\7f\91\39\29\33\37\4d\01\7b\cb\e1", // 28
    "\88\69\ff\2c\22\b2\8c\c1\05\10\d9\85\32\92\80\33\28\be\4f\b0\e8\04\95\e8\bb\8d\27\1f\5b\88\96\36", // 29
    "\b5\fe\28\e7\9f\1b\85\0f\86\58\24\6c\e9\b6\a1\e7\b4\9f\c0\6d\b7\14\3e\8f\e0\b4\f2\b0\c5\52\3a\5c", // 30
    "\98\5e\92\9f\70\af\28\d0\bd\d1\a9\0a\80\8f\97\7f\59\7c\7c\77\8c\48\9e\98\d3\bd\89\10\d3\1a\c0\f7", // 31
    "\c6\f6\7e\02\e6\e4\e1\bd\ef\b9\94\c6\09\89\53\f3\46\36\ba\2b\6c\a2\0a\47\21\d2\b2\6a\88\67\22\ff", // 32
    "\1c\9a\7e\5f\f1\cf\48\b4\ad\15\82\d3\f4\e4\a1\00\4f\3b\20\d8\c5\a2\b7\13\87\a4\25\4a\d9\33\eb\c5", // 33
    "\2f\07\5a\e2\29\64\6b\6f\6a\ed\19\a5\e3\72\cf\29\50\81\40\1e\b8\93\ff\59\9b\3f\9a\cc\0c\0d\3e\7d", // 34
    "\32\89\21\de\b5\96\12\07\68\01\e8\cd\61\59\21\07\b5\c6\7c\79\b8\46\59\5c\c6\32\0c\39\5b\46\36\2c", // 35
    "\bf\b9\09\fd\b2\36\ad\24\11\b4\e4\88\38\10\a0\74\b8\40\46\46\89\98\6c\3f\8a\80\91\82\7e\17\c3\27", // 36
    "\55\d8\fb\36\87\ba\3b\a4\9f\34\2c\77\f5\a1\f8\9b\ec\83\d8\11\44\6e\1a\46\71\39\21\3d\64\0b\6a\74", // 37
    "\f7\21\0d\4f\8e\7e\10\39\79\0e\7b\f4\ef\a2\07\55\5a\10\a6\db\1d\d4\b9\5d\a3\13\aa\a8\8b\88\fe\76", // 38
    "\ad\21\b5\16\cb\c6\45\ff\e3\4a\b5\de\1c\8a\ef\8c\d4\e7\f8\d2\b5\1e\8e\14\56\ad\c7\56\3c\da\20\6f", // 39
    "\6b\fe\8d\2b\cc\42\37\b7\4a\50\47\05\8e\f4\55\33\9e\cd\73\60\cb\63\bf\bb\8e\e5\44\8e\64\30\ba\04", // 40
    "\a7\f2\3c\e9\18\17\40\dc\22\0c\81\47\82\65\4f\ee\6a\ce\b9\f1\ec\92\22\c4\e2\46\7d\0a\b1\68\08\37", // 41
    "\ae\f9\47\6c\89\59\0a\2c\8c\c9\b3\b7\4f\49\67\c7\57\c4\9d\98\66\a4\4b\ac\f2\1f\a2\ed\67\5d\df\a2", // 42
    "\9a\42\bc\ad\82\f6\a9\e4\12\84\d8\08\ea\d3\19\f2\9f\3b\08\20\9d\68\0f\0e\2c\e7\15\10\d0\71\e2\05", // 43
    "\d1\a6\6d\35\4a\67\b9\cf\17\95\71\d8\e5\f9\77\92\71\6e\8d\d4\ec\44\19\68\39\a3\f7\c6\b7\4f\8b\ac", // 44
    "\fa\fa\30\25\f2\f8\95\09\c2\c7\1c\74\fb\a0\cd\92\85\8e\f4\9b\07\80\fb\54\79\74\6c\8a\9b\fc\b3\46", // 45
    "\33\34\a7\c1\e7\f6\70\5a\a6\01\1a\6a\94\96\45\01\6d\b4\ac\de\0c\a9\ab\d6\6d\c7\9d\82\66\42\30\56", // 46
    "\07\96\fd\75\66\4f\ae\f7\44\ee\4e\52\d7\27\1e\2b\bb\76\9f\91\ed\6f\9b\74\d8\b6\94\f5\66\06\85\2c", // 47
    "\7b\a3\ae\4a\41\7f\e8\54\5b\14\2b\c8\9f\4a\dc\d7\ae\13\94\1c\ba\b7\75\0b\83\e9\f0\a6\6d\16\be\64", // 48
    "\78\8f\af\cc\4a\a5\20\39\9a\db\ae\d1\95\f8\b1\2c\4e\b3\1e\c1\01\68\e5\0a\ab\c6\59\a6\ae\a5\16\dc", // 49
    "\e8\33\d7\a6\71\60\e6\8b\f4\c9\04\4a\53\07\7d\f2\72\7a\d0\0c\f3\6f\49\49\c7\b6\81\a9\12\14\0c\bb", // 50
    "\30\9e\ab\f0\95\dc\67\14\f9\f4\d8\64\bb\a5\af\fa\e0\b3\5a\e2\f5\e3\56\5b\cc\3a\47\b2\12\76\77\01", // 51
    "\22\6a\8e\be\fa\28\86\65\a6\44\a5\02\73\33\5e\fb\b6\10\51\0f\24\1b\5b\72\0c\8a\36\8d\59\a6\9a\5d", // 52
    "\41\ab\fd\99\54\25\82\76\25\93\81\31\af\0c\4f\33\fe\0b\d4\68\8c\22\2c\21\fa\9d\a8\e8\9c\aa\03\f8", // 53
    "\44\2c\64\2e\f5\0f\a1\a6\67\a6\e6\d1\05\c7\7c\5c\c3\fe\c8\d7\aa\25\70\cf\1a\30\77\b5\03\c3\80\69", // 54
    "\a0\a0\8d\fc\9b\42\d9\6c\2d\e1\9b\6d\12\7b\8a\e1\36\dd\cf\3e\5a\d0\dc\e4\22\c4\5a\56\f6\1f\6a\74", // 55
    "\7d\34\83\82\af\09\6d\be\0b\f0\86\c7\bb\39\b2\a2\c0\bc\36\b6\21\ab\0c\73\8e\98\85\d7\31\d8\17\40", // 56
    "\3a\b1\34\75\1d\19\12\69\02\6c\86\99\4e\aa\8b\43\a8\3b\4a\d1\f6\d0\e7\73\81\c4\e2\97\4a\fb\c8\f6", // 57
    "\9a\74\52\61\1d\b2\d2\3e\ae\26\f9\bd\bb\88\95\8e\f4\4c\64\d0\fe\98\7b\e9\f7\26\ad\f9\38\f5\0f\6c", // 58
    "\72\5c\7f\81\60\37\bf\e4\52\cd\1e\7b\a3\5a\c4\7e\dc\b4\9a\9a\2b\27\ae\ca\70\dc\e4\83\cb\7d\ed\1f", // 59
    "\2c\ea\1a\f5\1f\b2\8b\62\88\7c\39\99\8a\c9\fe\f4\df\de\da\1f\07\e0\71\ba\55\8a\17\3a\fd\06\cb\c3", // 60
    "\ff\1d\59\f9\8b\6c\55\1d\95\08\93\57\05\7d\5c\8b\e2\64\02\27\9e\9d\f0\b1\df\1a\10\b7\2b\f3\92\7f", // 61
    "\2f\8a\18\1f\7c\99\dd\21\5a\75\29\bf\e2\96\a9\60\3a\14\46\73\71\86\d2\1a\eb\8b\c7\ae\59\e1\fd\21", // 62
  ];

  /// The `Fill` of a tree of 2^depth places: zero padding over the shared
  /// `zeroHashes`. Allocates only the small record.
  public func fillOf(depth : Nat) : Peaks.Fill = #zeros({
    table = zeroHashes;
    depth;
  });

  /// An empty tree with 2^depth leaf places (depth at most 61): `Peaks` with
  /// single SHA-256 and the fill `fillOf(depth)`. The deposit contract uses
  /// depth 32. Chunks are added, and the root taken, with the functions of
  /// `Peaks` (`add`, `root`); the root is padded with zero chunks to the
  /// 2^depth places, and is defined for an empty tree as well. The tree can
  /// hold more than 2^depth chunks, but then has no root: `root` traps.
  public func new(depth : Nat) : Peaks.Tree = Peaks.withDepth(depth, false, fillOf(depth));

  /// The depth of a zero-padded tree, or `null` if `tree` is not one (single
  /// SHA-256, padded to a fixed depth). The table is not inspected; a tree
  /// from `new` has the shared `zeroHashes`.
  public func depthOf(tree : Peaks.Tree) : ?Nat {
    if (tree.double) return null;
    switch (tree.fill) {
      case (#zeros({ depth })) ?depth;
      case _ null;
    };
  };

  /// `H(root ++ length)`, with the length as a 32-byte little-endian number:
  /// SSZ's `mix_in_length`. Traps for a length of 2^64 or more.
  public func mixInLength(root : Blob, length : Nat) : Blob {
    assert root.size() == 32;
    var rest = length.toNat64();
    // The length chunk is written straight into a hasher, so that no array
    // and no Blob is made for it. A `Hasher` holds its 32 bytes as 8 words,
    // each four bytes with the first one high; the length takes the first
    // eight bytes, lowest first, and the rest stay zero.
    let h = Hasher.new();
    var k = 0;
    while (k < 2) {
      h[k] := (((rest & 0xff) << 24) | (((rest >> 8) & 0xff) << 16) | (((rest >> 16) & 0xff) << 8) | ((rest >> 24) & 0xff)).toNat().toNat32();
      rest >>= 32;
      k += 1;
    };
    h.combineBlob32State(root, h);
    h.readSum();
  };

  /// The root of a zero-padded tree with the number of chunks mixed in: the
  /// `hash_tree_root` of an SSZ list of 32-byte elements with a limit of
  /// 2^depth, and the root of the deposit contract.
  public func rootWithLength(self : Peaks.Tree) : Blob = mixInLength(self.root(), self.count.toNat());

  /// The root of a complete list of chunks, padded with zero chunks to
  /// `limit` places, or to the next power of two if `limit` is `null`: SSZ's
  /// `merkleize`. A `limit` that is not a power of two is rounded up. The
  /// length is not mixed in.
  public func merkleize(chunks : [Blob], limit : ?Nat) : Blob {
    let places = switch limit {
      case (?l) { assert l >= chunks.size(); l };
      case null chunks.size();
    };
    // ceil(log2 places), from the leading zeros of places - 1, computed in
    // `Nat64`. `Nat` arithmetic (a power, a doubling loop, even the
    // subtraction) allocates for a large limit.
    let depth = if (places <= 1) 0 else (64 - Nat64.bitcountLeadingZero(places.toNat64() - 1)).toNat();
    let tree = new(depth);
    ignore tree.addAll(chunks, 0, chunks.size(), false);
    tree.root();
  };

  /// Verify a MERKLE BRANCH: that `leaf` is the chunk at position `index` of
  /// a tree with root `root`. `branch` holds one sibling per level, lowest
  /// first, so its length is the depth (at most 61): SSZ's
  /// `is_valid_merkle_branch`. A malformed branch gives `false`.
  public func verifyBranch(leaf : Blob, index : Nat, branch : [Blob], root : Blob) : Bool =
    Peaks.verifyBranch(leaf, index, branch, root, false);

  /// A chunk verifier for trees of 2^depth places. Created `#idle`:
  /// `reset(root)` aims it at a tree's root (the root without the length
  /// mixed in). See `Chunks`. An empty proof says only that every further
  /// chunk is zero; the number of chunks must be known from elsewhere.
  public func verifier(depth : Nat) : Chunks.Verifier = Chunks.new(new(depth), false);

  /// The whole tree of 2^depth places over `chunks` (at least one), for
  /// `MerkleTree.rightPeaks` (the proofs of the chunk verifier) and
  /// `MerkleTree.branch` (Merkle branches).
  public func merkleTree(chunks : [Blob], depth : Nat) : MerkleTree.MerkleTree = MerkleTree.build(chunks, fillOf(depth), false);
};
