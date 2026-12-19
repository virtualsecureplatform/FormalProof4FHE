#!/usr/bin/env python3
"""Compute the WHB1 and WHG1 vectors directly from the registered Lean profile.

The base row is 3 + 5*b0 + 7*b1 + 11*b14. Mask lane l adds l*(1+b1+2*b14).
Evaluate these polynomials directly on the bit-reversed 2^17 domain.
"""
from hashlib import shake_256
from pathlib import Path
import re
from struct import pack


def vector(mask=False):
    profile = (Path(__file__).resolve().parents[1] /
               "FormalProof4FHE/HasteBoots/WhirConcreteV13Profile.lean").read_text()
    match = re.search(r"def aux : Digest := bytes \[([^]]+)\]", profile)
    ctx = bytes(map(int, match[1].split(",")))
    assert len(ctx) == 64
    domain = b"\1" + pack("<Q", 7) + bytes([3])*32 + b"\1"
    header = domain + (b"WHG1" + ctx if mask else b"WHB1" + ctx + bytes(4))
    q = 18446744069414584321
    root = pow(1753635133440165772, 1 << 15, q)

    def symbol(i):
        x = pow(root, int(f"{i:017b}"[::-1], 2), q)
        high = pow(x, 1 << 14, q)
        return (3 + 5*x + 7*x*x + 11*high, 1 + x*x + 2*high)

    def leaf(i):
        columns = [symbol(4*i+j) for j in range(4)]
        cells = [(a+l*b) % q for l in range(4 if mask else 1) for a, b in columns]
        return shake_256(header + pack(f"<{len(cells)+2}Q", i, len(cells), *cells)).digest(64)

    layer = [leaf(i) for i in range(1 << 15)]
    for level in range(1, 16):
        layer = [shake_256(domain + pack("<BBI", 1, level, i) + layer[2*i] + layer[2*i+1]).digest(64)
                 for i in range(len(layer)//2)]
    return layer[0]


if __name__ == "__main__":
    print(vector().hex())
    print(vector(mask=True).hex())
