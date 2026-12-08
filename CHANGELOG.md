# merkle changelog

The shapes of the record types that a canister can store (`Peaks.Tree`, `Chunks.Verifier`) are part of the interface. A change to one of them is listed as **Breaking (stored state)**.

## 0.1.0

- First version.
  - `Peaks`: the core. Peaks with a counter and the tree's rules (`double`, `fill`); `carry`, `close`, `foldBranch`, `verifyBranch`; adding leaves from Blobs, pairs of Blobs, runs of Blobs, hashers and messages; saving, exporting and restoring the peaks, between trees of the same rules (`sameRules`); the table of zero-subtree roots.
  - Presets `Bitcoin`, `Bagged` and `ZeroPadded`: constructors of trees with their format's rules, one-shot roots, inclusion-proof verification, a chunk verifier (`verifier`) and the whole tree for the prover (`merkleTree`). The SSZ zero hashes are hard-coded constants (`ZeroPadded.zeroHashes`).
  - `Chunks`: verification of a list against a known root, chunk by chunk (`advance`), on a tree of its own (`new`), handed over at construction with its rules; the presets make one (`verifier`). The verifier is a state machine, created `#idle` without a root: `reset` aims it at a root (`#running`), an empty-proof chunk completes it (`#done`), and a rejected chunk fails it (`#failed` with the reason, read by `rejection`). `reset` runs it again for a new root on the same tree.
  - `MerkleTree`: the whole tree with its rules, and the proofs computed from it (`branch`, `rightPeaks`).
  - A tree padded to depth d that holds more than 2^d leaves has no root: `Peaks.close` (and so `root`) and `MerkleTree.build` trap on it. Its `capacity` is 2^d, so `load` and the chunk verifier refuse more leaves without a trap.
  - The padding depth is at most 62: `Peaks.new` and `withDepth` trap on a deeper `#zeros` fill, or one whose table is too short, and `close` on a record made by hand with one.
  - A chunk verifier on a tree of d + 2 hashers takes up to 2^d leaves: make its tree with `withDepth(d)`.
  - Built on `sha2` 0.4.0, whose `Hasher` is 8 `Nat32` words. Allocation-free on the 64-bit heap (moc 2.x); on the 32-bit heap Motoko boxes large `Nat32` values, so the hashing allocates there.
