#!/usr/bin/env python3
"""Exhaust a toy two-bit pivot, including all mask choices and signed unit errors."""

from itertools import product


def public_term(q, weight, a, b, c, d, y, z):
    """Return (h0, h1, constant) using only public rows and their bodies."""
    cross = (a * d + b * c) % q
    if cross % 2 == 0:
        return None
    u = weight * pow(cross, -1, q) % q
    return tuple(u * x % q for x in (a * c - a * z - c * y, b * d - b * z - d * y, y * z))


def main():
    q, weight, tolerance = 16, 4, 1
    missing = failed = passed = 0
    for a, b, c, d in product(range(q), repeat=4):
        for s, t in product(range(2), repeat=2):
            for e, f in product((-1, 1), repeat=2):
                y, z = (a * s + b * t + e) % q, (c * s + d * t + f) % q
                term = public_term(q, weight, a, b, c, d, y, z)
                if term is None:
                    missing += 1
                    continue
                h0, h1, offset = term
                delta = (offset + h0 * s + h1 * t + weight * s * t) % q
                assert delta * (a * d + b * c) % q == weight * e * f % q
                magnitude = min(delta, q - delta)
                assert magnitude >= weight
                if magnitude > tolerance:
                    failed += 1
                else:
                    passed += 1
    assert failed == 393216 and missing == 655360 and passed == 0
    print(f"unavailable={missing} outside_tolerance={failed} within_tolerance={passed}")


if __name__ == "__main__":
    main()
