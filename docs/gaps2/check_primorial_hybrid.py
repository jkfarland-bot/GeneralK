#!/usr/bin/env python3
"""Compare the primorial hybrid tent sum with the two-anchor expression."""

import argparse
import csv
import math
import sys

import numpy as np

from check_far_gaps import TWIN_PRIME_CONSTANT, shared_local
from check_fixed_difference import archimedean
from check_proportional import EULER_GAMMA, primes_up_to


def check_window(height, primes):
    cutoff = math.isqrt(height)
    log_difference = math.fsum(math.log(p) for p in primes if p <= cutoff)
    log_theta = log_difference - math.log(height)
    if log_theta <= 0:
        raise ValueError("the primorial at the square-root cutoff must exceed the window")

    grid_limit = (height - 1) // 2
    grid = np.arange(-grid_limit, grid_limit + 1)
    weights = 1 - 2 * np.abs(grid) / height
    weights[grid_limit] = 0
    residues = np.full(len(grid), 2.0)
    backgrounds = []
    lambdas = []
    for p in primes:
        if p == 2:
            continue
        if p <= cutoff:
            background = float(shared_local(1, p))
            anchor = float(shared_local(0, p))
            backgrounds.append(math.log(background) - math.log1p(-1 / (p - 1) ** 2))
            coefficient = 1 + (p - 1) / (p * (p - 2))
        else:
            background = 1 - 1 / (p - 1) ** 2
            anchor = p / (p - 1)
            coefficient = 1 - 1 / (p * (p - 2))
        lambdas.append((p, coefficient))
        if p < height:
            residues[grid_limit % p :: p] *= anchor / background

    hybrid = TWIN_PRIME_CONSTANT * math.exp(math.fsum(backgrounds)) * float(
        np.dot(weights, residues)
    ) - (height - 1)
    kappa = TWIN_PRIME_CONSTANT * math.exp(math.fsum(
        math.log(factor) - math.log1p(-1 / (p - 1) ** 2) for p, factor in lambdas
    ))
    arith = math.fsum((factor - 1) / factor * math.log(p) for p, factor in lambdas)
    # The moving anchor term is already below floating-point precision here.
    moving = archimedean(math.exp(log_theta)) if log_theta < 40 else 0.0
    prediction = 1 + kappa * (
        -math.log(height) - EULER_GAMMA + archimedean(0) + moving + arith
    )
    return cutoff, hybrid, prediction


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("heights", nargs="+", type=int)
    args = parser.parse_args()
    if min(args.heights) < 2:
        parser.error("use integer heights at least two")
    primes = primes_up_to(max(1_000_000, max(args.heights)))
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["height", "cutoff", "hybrid", "prediction", "normalized_difference"])
    for height in args.heights:
        try:
            cutoff, hybrid, prediction = check_window(height, primes)
        except ValueError as error:
            parser.error(str(error))
        writer.writerow([
            height, cutoff, f"{hybrid:.9f}", f"{prediction:.9f}",
            f"{(prediction - hybrid) / math.log(height)**2:+.9f}",
        ])


if __name__ == "__main__":
    main()
