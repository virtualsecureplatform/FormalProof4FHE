#!/usr/bin/env python3
"""Compare high and mixed digits by Babai rounding on small public masks.

Requires fpylll and cysignals. Every lattice attempt is scored, including
the zero vector. All keys are checked with a reproducible error vector.
"""

from itertools import combinations, combinations_with_replacement, product
from random import Random

from fpylll import CVP, IntegerMatrix


def center(x, q):
    return (x + q // 2) % q - q // 2


def search(a, q, w, e, mixed):
    n, r = len(a), len(a[0])
    pairs = list(combinations(range(n), 2))
    high = e * e
    low = high + 2 * (n + 1 + e) * e
    digits = [(j, k, scale, cost) for j, k in combinations_with_replacement(range(r), 2)
              for scale, cost in ([(q, high), (1, low)] if mixed else [(q, high)])]
    m = len(digits)
    dim = m + len(pairs)
    basis = IntegerMatrix(dim, dim)
    target = [0] * dim
    for l, (j, k, scale, cost) in enumerate(digits):
        basis[l, l] = q * cost
        for p, (u, v) in enumerate(pairs):
            entry = a[u][j] * a[v][k] + a[v][j] * a[u][k]
            basis[l, m+p] = center(scale * entry, q*q)
    for p in range(len(pairs)):
        basis[m+p, m+p] = q*q
    target[m] = q*w
    vec = CVP.babai(basis, target)
    d = {}
    for l, (j, k, scale, cost) in enumerate(digits):
        assert vec[l] % (q * cost) == 0
        d[j, k] = d.get((j, k), 0) + scale * (vec[l] // (q * cost))

    def bilinear(x, y):
        return sum(z * x[j] * y[k] for (j, k), z in d.items())

    defect = [center(bilinear(a[u], a[v]) + bilinear(a[v], a[u]) - target[m+p], q*q)
              for p, (u, v) in enumerate(pairs)]
    assert all((x + target[m+p] - vec[m+p]) % (q*q) == 0 for p, x in enumerate(defect))
    bound = sum(map(abs, vec[:m])) + sum(map(abs, defect)) + q*(n+1)

    def correction(b):
        h = [(bilinear(row, row) - bilinear(row, b) - bilinear(b, row)) // q for row in a]
        return h, bilinear(b, b) // q

    return bound, correction


def run(n, bits, trials=8):
    rng = Random(20311 + n + bits*100)
    q, e = 2**bits, 2
    w, t = q // 16, q // 256
    passes = [0, 0]
    improved = new = 0
    for _ in range(trials):
        a = [[rng.randrange(q) for _ in range(n)] for _ in range(n)]
        cases = []
        for s in product(range(2), repeat=n):
            b = [(sum(x*y for x, y in zip(s, col)) + rng.randint(-e, e)) % q for col in zip(*a)]
            cases.append((s, b))
        bounds = []
        for mixed in (False, True):
            bound, correction = search(a, q, w, e, mixed)
            bounds.append(bound)
            passes[mixed] += bound <= q*t
            for s, b in cases:
                h, c = correction(b)
                phase = c + sum(x*y for x, y in zip(s, h)) + w*s[0]*s[1]
                assert q * abs(center(phase, q)) <= bound
        improved += bounds[1] < bounds[0]
        new += bounds[1] <= q*t < bounds[0]
    print(n, bits, trials, *passes, improved, new, flush=True)


if __name__ == "__main__":
    print("n bits trials high mixed improved mixed_only")
    for size in (3, 4, 6):
        for width in (14, 16, 18, 20, 21, 22, 24):
            run(size, width)
