#!/usr/bin/env python3
"""Generate the external test vectors in test/support/vectors/.

The tests in test/correctness/ compare the package with test/support/Reference.mo,
which is Motoko on the same `sha2`. The vectors written here come from outside
both: real Bitcoin blocks, real Ethereum beacon blocks, and the published test
values of AWS's Glacier tree hash. They are fetched once, checked here with
Python's hashlib, and written as Motoko modules, so that `mops test` runs
offline.

    python3 scripts/vectors/generate.py [--cache DIR]

Only the standard library is used. With --cache, every response is kept in
DIR and read from there on the next run.

Sources:
  - Bitcoin: the Esplora API of mempool.space. The Merkle root is read from the
    raw 80-byte header, whose double SHA-256 must be the block hash.
  - Ethereum: a public beacon node (Beacon API). The deposit proofs and the
    deposit root come from a block body, the roots of the transaction and
    withdrawal lists from the execution payload header of the blinded block.
  - Bagged: the tree hash tests of botocore and of the AWS SDK for Go v2,
    whose values are copied into this script.
"""

import argparse
import hashlib
import json
import pathlib
import sys
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT = ROOT / "test" / "support" / "vectors"

MEMPOOL = "https://mempool.space/api"
BEACON = "https://ethereum-beacon-api.publicnode.com"

# Blocks by transaction count: 1 to 7, 9, 11, 13 and 15 transactions, so
# that the last node is paired with itself at different levels, and 383
# (0b101111111) for a deep tree with a copy on almost every level. The tests
# verify the last, largest block in chunks as well.
BITCOIN_HEIGHTS = [
    100007, 100013, 100027, 100000, 100025, 100012, 100014,
    100002, 100080, 100022, 100186, 250027,
]

# A capella block with 16 deposits, each with its 33-hash proof (32 levels and
# the length) against the deposit root of the block's eth1_data.
DEPOSIT_SLOT = 6554640
# A capella block with 108 transactions (38 kB) and 16 withdrawals.
PAYLOAD_SLOT = 7000038

# Published tree hashes, copied from the tests named: (source, byte, length,
# hex root). The data is `length` copies of `byte`; the leaves are the SHA-256
# of each 1 MiB piece of it.
MIB = 1024 * 1024
AWS = [
    ("botocore tests/unit/test_utils.py: test_empty_tree_hash",
     ord("a"), 0, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
    ("botocore tests/unit/test_utils.py: test_tree_hash_less_than_one_mb",
     ord("a"), 1024, "2edc986847e209b4016e141a6dc8716d3207350f416969382d431539bf292e4a"),
    ("botocore tests/unit/test_utils.py: test_tree_hash_exactly_one_mb",
     ord("a"), MIB, "9bc1b2a288b26af7257a36277ae3816a7d4f16e89c1e7e77d0a5c48bad62b360"),
    ("botocore tests/unit/test_utils.py: test_tree_hash_multiple_of_one_mb",
     ord("a"), 4 * MIB, "9491cb2ed1d4e7cd53215f4017c23ec4ad21d7050a1e6bb636c4f67e8cddb844"),
    ("botocore tests/unit/test_utils.py: test_tree_hash_offset_of_one_mb_multiple",
     ord("a"), 4 * MIB + 20, "12f3cbd6101b981cde074039f6f728071da8879d6f632de8afc7cdf00661b08f"),
    ("aws-sdk-go-v2 service/glacier/internal/customizations/treehash_test.go: all zeroes",
     ord("0"), 5767168, "154e26c78fd74d0c2c9b3cc4644191619dc4f2cd539ae2a74d5fd07957a3ee6a"),
]

# How far below the deposit count to look for the index of a block's first
# deposit. A block includes deposits soon after they are made, so the index is
# close to the count.
DEPOSIT_SEARCH = 2 ** 16


# ---------------------------------------------------------------------------
# Fetching
# ---------------------------------------------------------------------------

def fetch(url, cache):
    if cache:
        path = cache / (hashlib.sha256(url.encode()).hexdigest() + ".body")
        if path.exists():
            return path.read_bytes()
    req = urllib.request.Request(url, headers={"User-Agent": "merkle-test-vectors", "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as r:
        body = r.read()
    if cache:
        path.write_bytes(body)
    return body


def fetch_json(url, cache):
    return json.loads(fetch(url, cache))


# ---------------------------------------------------------------------------
# Hashing, for the checks made here
# ---------------------------------------------------------------------------

def sha(b):
    return hashlib.sha256(b).digest()


def dsha(b):
    return sha(sha(b))


def bitcoin_root(leaves):
    level = list(leaves)
    while len(level) > 1:
        if len(level) % 2 == 1:
            level.append(level[-1])
        level = [dsha(level[i] + level[i + 1]) for i in range(0, len(level), 2)]
    return level[0]


def fold(leaf, index, branch, h):
    """Fold a leaf up a branch with one sibling per level, lowest first."""
    node = leaf
    for s in branch:
        node = h(s + node) if index & 1 else h(node + s)
        index >>= 1
    return node


ZERO = [bytes(32)]
for _ in range(32):
    ZERO.append(sha(ZERO[-1] + ZERO[-1]))


def merkleize(chunks, limit):
    """SSZ merkleize: pad to `limit` places (a power of two)."""
    depth = max(limit - 1, 0).bit_length()
    if not chunks:
        return ZERO[depth]
    level = list(chunks)
    for k in range(depth):
        if len(level) % 2 == 1:
            level.append(ZERO[k])
        level = [sha(level[i] + level[i + 1]) for i in range(0, len(level), 2)]
    return level[0]


def uint64(n):
    """A number as a 32-byte little-endian chunk."""
    return n.to_bytes(32, "little")


def mix_in_length(root, n):
    return sha(root + uint64(n))


def pack(b):
    """Bytes as 32-byte chunks, the last one padded with zeros."""
    if not b:
        return []
    b = b + bytes(-len(b) % 32)
    return [b[i:i + 32] for i in range(0, len(b), 32)]


def deposit_leaf(d):
    return merkleize([
        merkleize(pack(d["pubkey"]), 2),
        d["withdrawal_credentials"],
        uint64(d["amount"]),
        merkleize(pack(d["signature"]), 4),
    ], 4)


def withdrawal_leaf(w):
    return merkleize([
        uint64(w["index"]),
        uint64(w["validator_index"]),
        pack(w["address"])[0],
        uint64(w["amount"]),
    ], 4)


def transaction_root(tx):
    # ByteList[2^30]: 2^25 chunks.
    return mix_in_length(merkleize(pack(tx), 2 ** 25), len(tx))


def tree_hash(byte, length):
    data = bytes([byte]) * length
    level = [sha(data[i:i + MIB]) for i in range(0, len(data), MIB)] or [sha(b"")]
    while len(level) > 1:
        nxt = [sha(level[i] + level[i + 1]) for i in range(0, len(level) - 1, 2)]
        if len(level) % 2 == 1:
            nxt.append(level[-1])
        level = nxt
    return level[0]


# ---------------------------------------------------------------------------
# Motoko output
# ---------------------------------------------------------------------------

def blob(b):
    return '"' + "".join("\\%02x" % x for x in b) + '"'


def blobs(bs, indent):
    if not bs:
        return "[]"
    pad = " " * indent
    return "[\n" + "".join(f"{pad}  {blob(b)},\n" for b in bs) + f"{pad}]"


def unhex(h):
    return bytes.fromhex(h[2:] if h.startswith("0x") else h)


HEADER = """// GENERATED by scripts/vectors/generate.py. Do not edit; run the script.
//
"""


# ---------------------------------------------------------------------------
# Bitcoin
# ---------------------------------------------------------------------------

def bitcoin(cache):
    out = []
    for height in BITCOIN_HEIGHTS:
        h = fetch(f"{MEMPOOL}/block-height/{height}", cache).decode().strip()
        header = unhex(fetch(f"{MEMPOOL}/block/{h}/header", cache).decode().strip())
        assert len(header) == 80 and dsha(header)[::-1].hex() == h, height
        root = header[36:68]  # internal byte order
        txids = fetch_json(f"{MEMPOOL}/block/{h}/txids", cache)
        leaves = [unhex(t)[::-1] for t in txids]
        assert bitcoin_root(leaves) == root, height
        n = len(leaves)
        branches = []
        for i in sorted({0, n // 2, n - 1}):
            p = fetch_json(f"{MEMPOOL}/tx/{txids[i]}/merkle-proof", cache)
            assert p["block_height"] == height and p["pos"] == i, (height, i)
            branch = [unhex(s)[::-1] for s in p["merkle"]]
            assert fold(leaves[i], i, branch, dsha) == root, (height, i)
            branches.append((i, branch))
        out.append((height, h, root, leaves, branches))
        print(f"bitcoin {height}: {n} transactions", file=sys.stderr)

    lines = [HEADER + f"""// Bitcoin blocks from {MEMPOOL}: the Merkle root from the raw header
// (checked against the block hash), the txids, and the Merkle proofs of
// /tx/:txid/merkle-proof. All hashes in internal byte order, the reverse of
// the hex that explorers show.

module {{
  public type Block = {{
    height : Nat;
    root : Blob;
    txids : [Blob];
    branches : [{{ index : Nat; branch : [Blob] }}];
  }};

  public let blocks : [Block] = ["""]
    for height, h, root, leaves, branches in out:
        bs = "".join(
            f"        {{\n          index = {i};\n          branch = {blobs(b, 10)};\n        }},\n"
            for i, b in branches
        )
        lines.append(f"""    {{
      // {h}
      height = {height};
      root = {blob(root)};
      txids = {blobs(leaves, 6)};
      branches = [
{bs}      ];
    }},""")
    lines.append("  ];\n};\n")
    (OUT / "BitcoinBlocks.mo").write_text("\n".join(lines))


# ---------------------------------------------------------------------------
# Ethereum
# ---------------------------------------------------------------------------

def ethereum(cache):
    # Deposits.
    block = fetch_json(f"{BEACON}/eth/v2/beacon/blocks/{DEPOSIT_SLOT}", cache)["data"]["message"]
    eth1 = block["body"]["eth1_data"]
    deposit_root = unhex(eth1["deposit_root"])
    count = int(eth1["deposit_count"])
    deposits = []
    for d in block["body"]["deposits"]:
        data = {
            "pubkey": unhex(d["data"]["pubkey"]),
            "withdrawal_credentials": unhex(d["data"]["withdrawal_credentials"]),
            "amount": int(d["data"]["amount"]),
            "signature": unhex(d["data"]["signature"]),
        }
        deposits.append((data, [unhex(p) for p in d["proof"]]))
    # The index of a deposit is not in the block: it is the position at which
    # the proof verifies. The deposits of a block are consecutive.
    leaf0, proof0 = deposit_leaf(deposits[0][0]), deposits[0][1]
    assert proof0[32] == uint64(count)
    first = next(
        (i for i in range(count - 1, max(count - DEPOSIT_SEARCH, 0) - 1, -1) if fold(leaf0, i, proof0, sha) == deposit_root),
        None,
    )
    assert first is not None, f"no index within {DEPOSIT_SEARCH} of {count} verifies the first deposit"
    for k, (data, proof) in enumerate(deposits):
        assert fold(deposit_leaf(data), first + k, proof, sha) == deposit_root, k
    print(f"ethereum deposits: slot {DEPOSIT_SLOT}, indices {first}..{first + len(deposits) - 1} of {count}", file=sys.stderr)

    # Transactions and withdrawals.
    payload = fetch_json(f"{BEACON}/eth/v2/beacon/blocks/{PAYLOAD_SLOT}", cache)["data"]["message"]["body"]["execution_payload"]
    header = fetch_json(f"{BEACON}/eth/v1/beacon/blinded_blocks/{PAYLOAD_SLOT}", cache)["data"]["message"]["body"]["execution_payload_header"]
    txs = [unhex(t) for t in payload["transactions"]]
    tx_root = unhex(header["transactions_root"])
    assert mix_in_length(merkleize([transaction_root(t) for t in txs], 2 ** 20), len(txs)) == tx_root
    ws = [{
        "index": int(w["index"]),
        "validator_index": int(w["validator_index"]),
        "address": unhex(w["address"]),
        "amount": int(w["amount"]),
    } for w in payload["withdrawals"]]
    w_root = unhex(header["withdrawals_root"])
    assert mix_in_length(merkleize([withdrawal_leaf(w) for w in ws], 16), len(ws)) == w_root
    print(f"ethereum payload: slot {PAYLOAD_SLOT}, {len(txs)} transactions, {len(ws)} withdrawals", file=sys.stderr)

    dep = "".join(f"""    {{
      index = {first + k};
      pubkey = {blob(d["pubkey"])};
      withdrawalCredentials = {blob(d["withdrawal_credentials"])};
      amount = {d["amount"]};
      signature = {blob(d["signature"])};
      proof = {blobs(p, 6)};
    }},
""" for k, (d, p) in enumerate(deposits))
    wds = "".join(f"""    {{
      index = {w["index"]};
      validatorIndex = {w["validator_index"]};
      address = {blob(w["address"])};
      amount = {w["amount"]};
    }},
""" for w in ws)
    txt = "".join(f'    "{t.hex()}",\n' for t in txs)
    (OUT / "EthereumBeacon.mo").write_text(HEADER + f"""// Ethereum mainnet beacon blocks from the Beacon API of {BEACON}.
//
// Deposits: the deposits of the block at slot {DEPOSIT_SLOT}, each with its
// proof against the deposit root of the block's eth1_data: 32 siblings in the
// deposit contract's tree of 2^32 places, and the length chunk. The index of
// a deposit is where its proof verifies.
//
// Payload: the transactions and withdrawals of the execution payload at slot
// {PAYLOAD_SLOT}, and their roots from the execution payload header of the
// blinded block. Transactions are hex text, which is two thirds the size of
// Blob literals.

module {{
  public type Deposit = {{
    index : Nat;
    pubkey : Blob;
    withdrawalCredentials : Blob;
    amount : Nat;
    signature : Blob;
    proof : [Blob];
  }};

  public type Withdrawal = {{
    index : Nat;
    validatorIndex : Nat;
    address : Blob;
    amount : Nat;
  }};

  public let depositRoot : Blob = {blob(deposit_root)};
  public let depositCount = {count};

  public let deposits : [Deposit] = [
{dep}  ];

  public let transactionsRoot : Blob = {blob(tx_root)};
  public let withdrawalsRoot : Blob = {blob(w_root)};

  public let withdrawals : [Withdrawal] = [
{wds}  ];

  public let transactions : [Text] = [
{txt}  ];
}};
""")


# ---------------------------------------------------------------------------
# AWS tree hash
# ---------------------------------------------------------------------------

def aws():
    for source, byte, length, root in AWS:
        assert tree_hash(byte, length).hex() == root, source
    items = "".join(f"""    {{
      source = "{source}";
      byte = {byte};
      length = {length};
      root = {blob(unhex(root))};
    }},
""" for source, byte, length, root in AWS)
    (OUT / "AwsTreeHash.mo").write_text(HEADER + f"""// The published test values of the tree hash of AWS Glacier: a bagged tree
// over the SHA-256 of every 1 MiB piece of the data. As in the tests they are
// copied from, the data is `length` copies of one `byte`.

module {{
  public let mib = {MIB};

  public let hashes : [{{ source : Text; byte : Nat8; length : Nat; root : Blob }}] = [
{items}  ];
}};
""")
    print(f"aws: {len(AWS)} tree hashes", file=sys.stderr)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cache", type=pathlib.Path, help="keep the responses in this directory")
    args = ap.parse_args()
    if args.cache:
        args.cache.mkdir(parents=True, exist_ok=True)
    OUT.mkdir(parents=True, exist_ok=True)
    aws()
    bitcoin(args.cache)
    ethereum(args.cache)


if __name__ == "__main__":
    main()
