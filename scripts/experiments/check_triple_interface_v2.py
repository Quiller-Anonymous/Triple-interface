#!/usr/bin/env python3
"""Small regressions for the pooled bank and the actual Vaughan strip."""

import cmath
from collections import defaultdict
from fractions import Fraction
import math


def response(primes: tuple[int, ...], shift: int) -> Fraction:
    return sum(
        (Fraction(1) if shift % q == 0 else Fraction(-1, q - 1) for q in primes),
        Fraction(),
    ) / len(primes)


def centers(primes: tuple[int, ...], height: int) -> list[Fraction]:
    arcs = sorted(Fraction(a, q) for q in primes for a in range(1, q))
    cyclic = arcs[1:] + [arcs[0] + 1]
    assert all(b - a > Fraction(2, height) for a, b in zip(arcs, cyclic))
    return arcs


def mobius_and_power_bases(limit: int) -> tuple[list[int], list[int]]:
    spf = list(range(limit + 1))
    for p in range(2, math.isqrt(limit) + 1):
        if spf[p] == p:
            for multiple in range(p * p, limit + 1, p):
                if spf[multiple] == multiple:
                    spf[multiple] = p
    mu, base = [0] * (limit + 1), [0] * (limit + 1)
    mu[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        mu[n] = 0 if m % p == 0 else -mu[m]
        base[n] = p if m == 1 or base[m] == p else 0
    return mu, base


def vaughan_strip(dyadic: int) -> tuple[dict[int, float], dict[int, float], int]:
    upper = math.isqrt(dyadic)
    lower = (upper + 1) // 2
    assert upper**2 + 4 * (lower + 1) <= 4 * dyadic + 1
    mu, base = mobius_and_power_bases(2 * dyadic)
    log_weight = [math.log(p) if p else 0.0 for p in base]
    coalesced = {}
    shells: dict[int, dict[int, float]] = defaultdict(dict)
    for d in range(dyadic, 2 * dyadic):
        for m in range(d + lower, min(2 * dyadic, d + upper + 1)):
            # The two original orientations, with cutoffs below the dyadic block.
            weight = mu[d] * log_weight[m] + mu[m] * log_weight[d]
            if not weight:
                continue
            product = d * m
            assert product not in coalesced
            coalesced[product] = weight
            shells[d + m][product] = weight
    return coalesced, max(shells.values(), key=len), lower + 1


def check_kernel_formula(primes: tuple[int, ...], height: int,
                         shell: dict[int, float]) -> None:
    assert len(shell) >= 2
    origin = min(shell)
    coeffs = [(n - origin, w) for n, w in shell.items()]

    def tent_fourier(shift: int) -> float:
        x = math.pi * shift / height
        return (math.sin(x) / x) ** 2 if shift else 1.0

    diagonal = math.fsum(w * w for _, w in coeffs)
    model = math.fsum(
        a * b * tent_fourier(n - m) * float(response(primes, n - m))
        for n, a in coeffs for m, b in coeffs
    )

    def integrate_arc(center: Fraction) -> float:
        # Trapezoid rule in the rescaled coordinate x=H*(frequency-center).
        divisions = 4096
        step = 2.0 / divisions
        samples = []
        for j in range(1, divisions):
            x = -1.0 + j * step
            frequency = float(center) + x / height
            value = sum(w * cmath.exp(2j * math.pi * n * frequency) for n, w in coeffs)
            samples.append((1.0 - abs(x)) * abs(value) ** 2)
        return step * math.fsum(samples)

    direct = math.fsum(
        math.fsum(integrate_arc(Fraction(a, q)) for a in range(1, q)) / (q - 1)
        for q in primes
    ) / len(primes)
    relative_error = abs(direct - model) / diagonal
    assert relative_error < 1e-6
    print(f"actual signed shell: {len(shell)} products, integral check error/diagonal={relative_error:.3g}")


def main() -> None:
    primes = (29, 31, 37, 41, 43, 47, 53)
    height = 8192
    arc_count = len(centers(primes, height))
    assert height < min(primes) ** 3
    cap = Fraction(1, min(primes) - 1) + Fraction(2, len(primes))
    peak = max(abs(response(primes, t)) for t in range(1, height + 1))
    assert peak <= cap < 1
    print(f"{arc_count} disjoint arcs: exact max response={peak} ({float(peak):.6f}), cap={cap}")

    dyadic = 4096
    coeffs, shell, gap = vaughan_strip(dyadic)
    products = sorted(coeffs)
    min_gap = min(b - a for a, b in zip(products, products[1:]))
    assert min_gap >= gap
    small_primes, small_height = (2, 3, 5), 32
    centers(small_primes, small_height)
    epsilon = Fraction(small_height**2, 3 * gap**2)
    assert epsilon < 1
    print(f"Vaughan strip D={dyadic}: {len(products)} nonzero products, "
          f"min gap={min_gap}, certified relative off-diagonal cap={float(epsilon):.6f}")
    check_kernel_formula(small_primes, small_height, shell)


if __name__ == "__main__":
    main()
