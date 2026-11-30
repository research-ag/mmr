// Byte helpers for the external tests: SSZ's packing of bytes into 32-byte
// chunks, its 32-byte little-endian integers, and hex text.
import Array "mo:core/Array";
import Blob "mo:core/Blob";
import Char "mo:core/Char";
import Iter "mo:core/Iter";
import Nat "mo:core/Nat";
import Nat32 "mo:core/Nat32";

module {
  // The bytes in 32-byte chunks, the last one padded with zeros: SSZ's
  // `pack` of a byte vector or byte list. No chunk for no bytes.
  public func chunks(b : Blob) : [Blob] {
    let a = b.toArray();
    Array.tabulate<Blob>(
      (a.size() + 31) / 32,
      func(j) = Array.tabulate<Nat8>(32, func(i) = if (32 * j + i < a.size()) a[32 * j + i] else 0).toBlob(),
    );
  };

  // A number as a 32-byte chunk, little-endian: SSZ's uint64 field.
  public func uint64(n : Nat) : Blob = Array.tabulate<Nat8>(32, func(i) = if (i < 8) ((n / 2 ** (8 * i)) % 256).toNat8() else 0).toBlob();

  func nibble(c : Char) : Nat8 {
    let n = c.toNat32().toNat();
    (if (n >= 97) n - 87 : Nat else n - 48 : Nat).toNat8();
  };

  // Lowercase hex without a prefix, as bytes.
  public func unhex(t : Text) : Blob {
    let cs = t.chars().toArray();
    Array.tabulate<Nat8>(cs.size() / 2, func(i) = nibble(cs[2 * i]) * 16 + nibble(cs[2 * i + 1])).toBlob();
  };
};
