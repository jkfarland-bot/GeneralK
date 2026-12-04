#!/usr/bin/env python3
"""Compare the averaged fixed-difference model to its two-anchor expansion."""

import argparse
import csv
import math
import sys

import numpy as np

from check_far_gaps import TWIN_PRIME_CONSTANT
from check_proportional import EULER_GAMMA, prime_factors, primes_up_to, x_log_x


def generic_background(p):
    return 1 - 2 * (p - 3) / ((p - 1) * (p - 2) ** 2)


def anchor_background(p, exceptional):
    if exceptional:
        return 1 - (2 * p - 3) / ((p - 2) * (p - 1) ** 2)
    return generic_background(p)


def anchor_height(p, exceptional):
    if exceptional:
        return 1 + 1 / (p - 2) + 1 / (p - 1)
    return 1 + (p - 3) / ((p - 1) * (p - 2))


def archimedean(theta):
    theta = abs(theta)
    weight = max(0.0, 1 - theta)
    if theta > 1:
        return -((theta + 1) * math.log1p(1 / theta)
                 + (theta - 1) * math.log1p(-1 / theta)) / 2
    return weight * (1 - math.log(2 * math.pi)) - (
        x_log_x(1 + theta) + x_log_x(abs(1 - theta)) - 2 * x_log_x(theta)
    ) / 2


def prediction(window, difference, primes, exceptional):
    factors = []
    for p in primes:
        if p >= 3:
            local = 1 - 1 / (p * (p - 2))
            if p in exceptional:
                local = 1 + (p - 1) / (p * (p - 2))
            factors.append((p, local))
    for p in exceptional:
        if p > primes[-1]:
            factors.append((p, 1 + (p - 1) / (p * (p - 2))))
    kappa = TWIN_PRIME_CONSTANT * math.exp(math.fsum(
        math.log(local) - math.log1p(-1 / (p - 1) ** 2) for p, local in factors
    ))
    logarithmic_coefficient = kappa * math.fsum(
        (local - 1) * math.log(p) / local for p, local in factors
    )
    theta = difference / window
    weight = 1 + max(0, 1 - abs(theta))
    return weight * (1 - kappa * (math.log(window) + EULER_GAMMA) + logarithmic_coefficient) + (
        kappa * (archimedean(0) + archimedean(theta))
    )


def observed(window, difference, primes, exceptional):
    grid_limit = (window - 1) // 2
    grid = np.arange(-grid_limit, grid_limit + 1, dtype=np.int64)
    tents = 1 - 2 * np.abs(grid) / window
    tents[grid == 0] = 0
    tents[2 * grid == difference] = 0

    local_product = np.full(len(grid), 2.0)
    backgrounds = []
    res_shift = difference // 2
    for p in primes:
        if p < 3:
            continue
        is_exceptional = p in exceptional
        base = anchor_background(p, is_exceptional)
        backgrounds.append(math.log(base) - 2 * math.log1p(-1 / (p - 1) ** 2))
        roots = {0, res_shift % p}
        ratio = anchor_height(p, is_exceptional) / base
        for root in roots:
            local_product[(root + grid_limit) % p :: p] *= ratio
    for p in exceptional:
        if p > primes[-1]:
            base = anchor_background(p, True)
            backgrounds.append(math.log(base / generic_background(p)))
            local_product[grid_limit % p :: p] *= anchor_height(p, True) / base

    # Remove small prime factors from h-d. With the chosen cutoff, any
    # remaining factor is prime, and h itself has no omitted prime factors.
    largest_argument = window + abs(difference)
    if largest_argument > primes[-1]:
        residue = np.abs(2 * grid - difference)
        for p in primes:
            if p > math.isqrt(largest_argument):
                break
            if p == 2:
                while True:
                    divisible = (residue > 0) & (residue % 2 == 0)
                    if not divisible.any():
                        break
                    residue[divisible] //= 2
            else:
                block = residue[(res_shift + grid_limit) % p :: p]
                while True:
                    divisible = (block > 0) & (block % p == 0)
                    if not divisible.any():
                        break
                    block[divisible] //= p
        omitted = (residue > primes[-1]) & (tents > 0)
        for index in np.flatnonzero(omitted):
            p = int(residue[index])
            local_product[index] *= anchor_height(p, False) / generic_background(p)

    full_tent = window - 1 - max(0, 1 - abs(difference) / window)
    background_product = TWIN_PRIME_CONSTANT**2 * math.exp(math.fsum(backgrounds))
    return background_product * float(np.dot(tents, local_product)) - full_tent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("window", type=int)
    parser.add_argument("differences", nargs="+", type=int)
    args = parser.parse_args()
    if args.window < 2 or any(d == 0 or d % 2 for d in args.differences):
        parser.error("use a window ≥ 2 and nonzero even differences")
    prime_limit = max(1_000_000, args.window, math.isqrt(args.window + max(map(abs, args.differences))))
    primes = primes_up_to(prime_limit)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["window", "difference", "observed_complete_model", "predicted", "residual"])
    for d in args.differences:
        exceptional = prime_factors(abs(d))
        exact = observed(args.window, d, primes, exceptional)
        expansion = prediction(args.window, d, primes, exceptional)
        writer.writerow([args.window, d, f"{exact:.9f}", f"{expansion:.9f}", f"{exact-expansion:+.9f}"])


if __name__ == "__main__":
    main()
