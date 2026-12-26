#!/usr/bin/env python3
"""Regenerate the registered v13 full_registration test vector from Lean constants.

Run in FormalProof4FHE. Uses closed-form multilinear evaluations for the
zero key and first control rotated by X^1024. No Rust NTT or row code.
"""
from hashlib import shake_256
from pathlib import Path
import re
from struct import pack

profile = (Path(__file__).resolve().parents[1] /
           "FormalProof4FHE/HasteBoots/WhirConcreteV13Profile.lean").read_text()


def context(name):
    match = re.search(r"def " + name + r" : Digest := bytes \[([^]]+)\]", profile)
    data = bytes(int(x) for x in match[1].split(","))
    assert len(data) == 64
    return data


Q = 18446744069414584321
S = Q // 8
ROOT = pow(1753635133440165772, 4096, Q)
KEY = bytes(1)
SETUP = b"\1" + pack("<Q", 3) + bytes([4])*32 + bytes(1)
LIFT = context("lift")
PLAIN = context("plain")
DIGITS = [((Q-2*S >> (8*i)) & 255, (2*S >> (8*i)) & 255) for i in range(8)]


def witness(z):
    # The upper quarter of the NAND table has both high index bits set.
    high = pow(z, 768, Q)
    lut = S * (1 - 2*high) % Q
    first = 1
    # Indicator for control < 216 in the final chunk of 256 controls.
    active = 0
    bit = pow(z, 1024, Q)
    for i in range(8):
        first = first * (1-bit) % Q
        active = (1-bit + bit*active if 216 >> i & 1 else (1-bit)*active) % Q
        bit = bit*bit % Q
    delta = -2*lut*first % Q
    rows = [0]*84
    for i, (low, upper) in enumerate(DIGITS):
        rows[24+3*i] = (low + (upper-low)*high)*first % Q
    for base in (57, 63, 75):
        rows[base:base+3] = [lut, lut, lut*active % Q]
    rows[63] = (lut + delta) % Q
    rows[69] = rows[81] = delta
    return rows


def digest(data):
    return shake_256(data).digest(64)


def tree(domain, rows, lift):
    depth, width, tag, ctx = ((19, 2, b"LWH1", LIFT) if lift else
                               (11, 4, b"WHG1", PLAIN))
    prefix = domain + tag + ctx
    body = bytes(8*width*rows)
    nodes = []
    for i in range(1 << depth):
        if rows == 84:
            # Adjacent bit-reversed points differ by a sign. All nonzero
            # monomials have even exponent, so both symbols coincide.
            z = pow(ROOT, int(f"{i:019b}"[::-1], 2), Q)
            body = pack("<168Q", *(x for v in witness(z) for x in (v, v)))
        nodes.append(digest(prefix + pack("<QQ", i, rows*width) + body))
    for level in range(1, depth+1):
        nodes = [digest(domain + pack("<BBI", 1, level, i//2) + nodes[i] + nodes[i+1])
                 for i in range(0, len(nodes), 2)]
    return nodes[0]


def group(domain, rows, count, lift):
    tag = (b"HasteBoots LiftWHIR group bound root v2" if lift else
           b"HasteBoots WHIR group bound root v1")
    prefix = domain + pack("<Q", len(tag)) + tag + (LIFT if lift else PLAIN)
    root = tree(domain, rows, lift)
    return [digest(prefix + root + pack("<II", i, count)) for i in range(count)]


if __name__ == "__main__":
    blind = group(KEY, 96, 16, True)
    switch = group(KEY, 13, 13, False)
    plan = group(SETUP, 84, 23, True)
    rotation = plan[:16] + group(SETUP, 6, 2, True)
    switching = group(SETUP, 15, 15, False)[:13] + group(SETUP, 12, 12, False)
    print(digest(b"".join(blind + switch + rotation + switching + plan)).hex())
