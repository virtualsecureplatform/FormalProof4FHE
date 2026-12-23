#!/usr/bin/env python3
"""Test the public wrap-count interval criterion with LLL on toy instances.

Requires fpylll and cysignals. The secret and errors only enter the sampler
and the independent checker. Every attempt is counted, including rejection.
"""

from itertools import product
from random import Random

from fpylll import IntegerMatrix, LLL


def dot(a, b):
    assert len(a) == len(b)
    return sum(x * y for x, y in zip(a, b))


def projections(a, q, e):
    """Reduce (2E lambda, A_tail lambda - q shift) over the integers."""
    n, r = len(a), len(a[0])
    basis = IntegerMatrix(n - 2 + r, n - 2 + r)
    for j in range(r):
        basis[j, j] = 2 * e
        for i in range(2, n):
            basis[j, r + i - 2] = a[i][j]
    for i in range(2, n):
        basis[r + i - 2, r + i - 2] = q
    LLL.reduction(basis)
    for row in basis:
        assert all(row[j] % (2 * e) == 0 for j in range(r))
        lam = [row[j] // (2 * e) for j in range(r)]
        if any(lam):
            yield lam


def search(a, b, q, e, m):
    best = None
    for lam in projections(a, q, e):
        z = [dot(ai, lam) for ai in a]
        shift = [(x + q // 2) // q for x in z]
        mask = [x - q * v for x, v in zip(z, shift)]
        noise = e * sum(map(abs, lam))
        width = sum(map(abs, mask[2:])) + 2 * noise
        best = width if best is None else min(width, best)
        if width >= q:
            continue
        top = sum(max(0, x) for x in mask[2:]) + noise - dot(b, lam)
        c00, c01, c10, c11 = [
            (top + x * mask[0] + y * mask[1]) // q
            for x, y in product(range(2), repeat=2)
        ]
        d = c11 - c10 - c01 + c00
        if abs(d) != 1:
            continue
        shift[0] += c10 - c00
        shift[1] += c01 - c00
        return best, (d * c00, [d * x for x in shift], [-d * x % m for x in lam])
    return best, None


def compile_rule(a, b, q, m, rule):
    w = q // m
    c, linear, coeff = rule
    h = [(w * x + dot(coeff, [v // m for v in ai])) % q for x, ai in zip(linear, a)]
    return h, (w * c - dot(coeff, [v // m for v in b])) % q


def check(a, b, q, m, rule, s, errors, e):
    c, linear, coeff = rule
    wraps = []
    for j, col in enumerate(zip(*a)):
        num = dot(s, col) + errors[j] - b[j]
        assert num % q == 0
        wraps.append(num // q)
    assert (c + dot(s, linear) + dot(coeff, wraps) + s[0] * s[1]) % m == 0
    h, offset = compile_rule(a, b, q, m, rule)
    w = q // m
    phase = (offset + dot(s, h) + w * s[0] * s[1]) % q
    assert min(phase, q - phase) <= len(b) * m * (len(s) + 1 + e)
    return any(x % w for x in h + [offset])


def ordinary_control(a, b, q, e):
    """Find a short full-mask projection without reading the bodies.

    Its output on the uniform branch is uniform if any coefficient is odd.
    The real error lies inside the checked window for every bounded noise.
    """
    zeros = [0] * len(b)
    for lam in projections([zeros, zeros] + a, q, e):
        if not any(x % 2 for x in lam):
            continue
        mask = [(dot(row, lam) + q // 2) % q - q // 2 for row in a]
        noise = e * sum(map(abs, lam))
        lo = sum(min(x, 0) for x in mask) - noise
        hi = sum(max(x, 0) for x in mask) + noise
        if hi - lo + 1 <= 3 * q // 4:
            assert (dot(b, lam) - lo) % q <= hi - lo
            return True
    return False


def run(n, bits, trials=12):
    rng = Random(9013 + n + 100 * bits)
    q, e, m, r = 2**bits, 16, 256, n
    passed = off_grid = narrow = control = overlap = 0
    for _ in range(trials):
        a = [[rng.randrange(q) for _ in range(r)] for _ in range(n)]
        s = [rng.randrange(2) for _ in range(n)]
        errors = [rng.randint(-e, e) for _ in range(r)]
        b = [(dot(s, col) + err) % q for col, err in zip(zip(*a), errors)]
        width, rule = search(a, b, q, e, m)
        narrow += width is not None and width < q
        weak = ordinary_control(a, b, q, e)
        control += weak
        if rule is not None:
            overlap += weak
            passed += 1
            off_grid += check(a, b, q, m, rule, s, errors, e)
    print(n, bits, trials, narrow, passed, off_grid, control, overlap, flush=True)


if __name__ == "__main__":
    print("n log2(q) attempts width_pass both_pass off_grid ordinary_control overlap")
    for bits in (16, 24):
        for n in (8, 16, 32, 64):
            run(n, bits)
