#!/usr/bin/env python3
"""Check distant-gap sampling laws with reproducible finite samples."""

import argparse
import csv
from fractions import Fraction
from functools import lru_cache
import math
import random
import statistics
import sys

from check_proportional import primes_up_to


# Wrench, Evaluation of Artin's Constant and the Twin-Prime Constant (1961).
TWIN_PRIME_CONSTANT = 0.66016181584686957393


def generic_pair_pair_product(primes):
    """Factor out the fourth power of the twin-prime product above 3."""
    correction = math.fsum(
        math.log1p(-4 / (p - 2) ** 2) - 4 * math.log1p(-1 / (p - 1) ** 2)
        for p in primes if p >= 5
    )
    return (TWIN_PRIME_CONSTANT / 0.75) ** 4 * math.exp(correction)


def pair_local(h, p):
    return Fraction(p * (p - len({0, h % p})), (p - 1) ** 2)


def shared_local(h, p):
    if h % p == 0:
        return Fraction(1, p - 1) + Fraction(p - 1, p - 2)
    return Fraction(p - 2, (p - 1) ** 2) + Fraction(p - 3, p - 2)


def difference_local(h, difference, p):
    if difference % p == 0:
        return shared_local(h, p)
    if h % p in (0, difference % p):
        return 1 + Fraction(p - 3, (p - 1) * (p - 2))
    return 1 - Fraction(2 * (p - 3), (p - 1) * (p - 2) ** 2)


def observed_local(k1, k2, h, p):
    a = len({0, k1 % p})
    b = len({0, k2 % p})
    total = len({0, k1 % p, h % p, (h + k2) % p})
    return p * (p - total), (p - a) * (p - b)


def check_complete_residue_means():
    for p in (3, 5, 7, 11, 13, 17):
        for h in range(p):
            independent = sum(
                Fraction(*observed_local(k1, k2, h, p))
                for k1 in range(p)
                for k2 in range(p)
            ) / p**2
            shared = sum(Fraction(*observed_local(k, k, h, p)) for k in range(p)) / p
            assert independent == pair_local(h, p)
            assert shared == shared_local(h, p)
            for difference in range(1, p):
                fixed = sum(
                    Fraction(*observed_local(k + difference, k, h, p)) for k in range(p)
                ) / p
                assert fixed == difference_local(h, difference, p)


def cached_factorizer(limit, primes):
    smallest = list(range(limit + 1))
    for p in primes:
        if p * p > limit:
            break
        for n in range(p * p, limit + 1, p):
            if smallest[n] == n:
                smallest[n] = p

    @lru_cache(maxsize=65536)
    def factors(n):
        found = set()
        while n > 1:
            p = smallest[n]
            found.add(p)
            while n % p == 0:
                n //= p
        return frozenset(found)

    return factors


def estimate_case(k1, k2, shifts, baseline, factors):
    difference = k1 - k2
    gap_primes = factors(k1) | factors(k2)
    contributions = []
    for h, weight in shifts:
        if h in (difference, k1, -k2):
            continue
        if h % 2:
            contributions.append(-weight)
            continue
        product = 2 * baseline
        numerator, denominator = observed_local(k1, k2, h, 3)
        product *= numerator / denominator
        if product:
            special = (
                gap_primes
                | factors(abs(h))
                | factors(abs(h - difference))
                | factors(abs(h - k1))
                | factors(abs(h + k2))
            )
            for p in special:
                if p >= 5:
                    numerator, denominator = observed_local(k1, k2, h, p)
                    product *= numerator * (p - 2) ** 2 / (denominator * p * (p - 4))
        contributions.append(weight * (product - 1))
    return math.fsum(contributions)


def predict(shifts, factors, primes, mode, difference):
    odd_primes = [p for p in primes if p >= 3]
    if mode == "independent":
        baseline = math.exp(math.fsum(
            math.log1p(-1 / (p - 1) ** 2) for p in odd_primes
        ))
    else:
        shared_primes = factors(abs(difference)) if mode == "fixed-difference" else None
        baseline = math.exp(math.fsum(
            math.log1p(-(2 * p - 3) / ((p - 2) * (p - 1) ** 2))
            if shared_primes is None or p in shared_primes
            else math.log1p(-2 * (p - 3) / ((p - 1) * (p - 2) ** 2))
            for p in odd_primes
        ))
    contributions = []
    for h, weight in shifts:
        if mode == "fixed-difference" and h == difference:
            continue
        product = 0.0
        if h % 2 == 0:
            product = 2 * baseline
            special = factors(abs(h))
            if mode == "fixed-difference":
                special = special | factors(abs(h - difference))
            for p in special:
                if p < 3:
                    continue
                if mode == "independent":
                    product *= (p - 1) / (p - 2)
                elif mode == "shared" or p in shared_primes:
                    product *= float(shared_local(0, p) / shared_local(1, p))
                else:
                    anchor = 1 + Fraction(p - 3, (p - 1) * (p - 2))
                    background = 1 - Fraction(2 * (p - 3), (p - 1) * (p - 2) ** 2)
                    product *= float(anchor / background)
        contributions.append(weight * (product - 1))
    return math.fsum(contributions)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--height", type=int, default=64)
    parser.add_argument("--gap-start", type=int, nargs="+", default=[4096, 16384, 65536])
    parser.add_argument("--samples", type=int, default=2048)
    parser.add_argument("--seed", type=int, default=34173)
    parser.add_argument("--difference", type=int, help="also sample gaps k+d,k for this nonzero even d")
    args = parser.parse_args()
    if args.height < 2 or any(k < 2 * args.height for k in args.gap_start):
        parser.error("each gap-start must be at least twice the shift height")
    if args.samples < 2:
        parser.error("at least two samples are needed")
    if args.difference is not None:
        if args.difference == 0 or args.difference % 2:
            parser.error("difference must be a nonzero even integer")
        if any(k < 2 * (args.height + abs(args.difference)) for k in args.gap_start):
            parser.error("a fixed-difference sample needs K at least twice H + |d|")

    check_complete_residue_means()
    factor_limit = 4 * max(args.gap_start)
    primes = primes_up_to(max(1_000_000, factor_limit))
    factors = cached_factorizer(factor_limit, primes)
    baseline = generic_pair_pair_product(primes)
    shifts = [(h, 1 - abs(h) / args.height) for h in range(1 - args.height, args.height) if h]
    modes = ["independent", "shared"]
    if args.difference is not None:
        modes.append("fixed-difference")
    predictions = [predict(shifts, factors, primes, mode, args.difference) for mode in modes]
    generator = random.Random(args.seed)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["mode", "height", "gap_start", "samples", "observed", "predicted",
                     "residual", "sample_standard_error"])
    for start in args.gap_start:
        gaps = range(start + start % 2, 2 * start + 1, 2)
        for mode, prediction in zip(modes, predictions, strict=True):
            samples = []
            for _ in range(args.samples):
                if mode == "independent":
                    k1, k2 = generator.sample(gaps, 2)
                else:
                    k2 = generator.choice(gaps)
                    k1 = k2 + (args.difference if mode == "fixed-difference" else 0)
                samples.append(estimate_case(k1, k2, shifts, baseline, factors))
            average = statistics.mean(samples)
            error = statistics.stdev(samples) / math.sqrt(len(samples))
            writer.writerow([mode, args.height, start, len(samples), f"{average:.9f}",
                             f"{prediction:.9f}", f"{average - prediction:.9f}", f"{error:.9f}"])
            sys.stdout.flush()


if __name__ == "__main__":
    main()
