#!/usr/bin/env python3
"""Check the complete model and finite samples for gaps (a*k, b*k)."""

import argparse
from fractions import Fraction
import math
import random
import statistics

from check_far_gaps import (
    TWIN_PRIME_CONSTANT,
    cached_factorizer,
    estimate_case,
    generic_pair_pair_product,
    observed_local,
)
from check_proportional import EULER_GAMMA, primes_up_to


def local_factors(a, b, p):
    if a % p == 0 or b % p == 0:
        anchor = Fraction(p, p - 1)
    elif (a - b) % p == 0:
        anchor = Fraction(1, p - 1) + Fraction(p - 1, p - 2)
    else:
        anchor = 1 + Fraction(1, p - 1) - Fraction(1, (p - 2) ** 2)
    return (p - anchor) / (p - 1), anchor


def check_residue_means(a, b):
    for p in (3, 5, 7, 11, 13, 17):
        background, anchor = local_factors(a, b, p)
        for h in range(p):
            local_mean = sum(
                Fraction(*observed_local(a * k, b * k, h, p)) for k in range(p)
            ) / p
            assert local_mean == (anchor if h == 0 else background)


def complete_model(a, b, height, shifts, primes, factors):
    prime_factors = [(p, *local_factors(a, b, p)) for p in primes if p >= 3]
    ratios = {p: float(anchor / background) for p, background, anchor in prime_factors}
    baseline = TWIN_PRIME_CONSTANT * math.exp(math.fsum(
        math.log(float(background)) - math.log1p(-1 / (p - 1) ** 2)
        for p, background, _ in prime_factors
    ))

    def summand(h, weight):
        local_product = 0.0 if h % 2 else 2 * baseline * math.prod(
            ratios[p] for p in factors(abs(h)) if p >= 3
        )
        return weight * (local_product - 1)

    observed = math.fsum(summand(h, weight) for h, weight in shifts)
    lambdas = [(p, float(Fraction(p - 1, p) * anchor)) for p, _, anchor in prime_factors]
    kappa = TWIN_PRIME_CONSTANT * math.exp(math.fsum(
        math.log(factor) - math.log1p(-1 / (p - 1) ** 2) for p, factor in lambdas
    ))
    logarithmic_sum = math.fsum(
        (factor - 1) / factor * math.log(p) for p, factor in lambdas
    )
    expansion = 1 + kappa * (
        1 - EULER_GAMMA - math.log(2 * math.pi) - math.log(height) + logarithmic_sum
    )
    return observed, expansion


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("--height", type=int, default=64)
    parser.add_argument("--gap-start", type=int)
    parser.add_argument("--samples", type=int, default=32768)
    parser.add_argument("--seed", type=int, default=34173)
    args = parser.parse_args()
    a, b, height, start = args.a, args.b, args.height, args.gap_start
    if min(a, b) < 1 or a == b or height < 2:
        parser.error("use distinct positive slopes and height at least two")
    if start is not None and (start < 2 * height or args.samples < 2):
        parser.error("sampling requires gap-start at least twice the height and at least two samples")

    check_residue_means(a, b)
    factor_limit = height if start is None else 2 * max(a, b) * start + height
    primes = primes_up_to(max(1_000_000, a, b, factor_limit))
    factors = cached_factorizer(factor_limit, primes)
    shifts = [(h, 1 - abs(h) / height) for h in range(1 - height, height) if h]
    observed, expansion = complete_model(a, b, height, shifts, primes, factors)
    print(f"Complete model {observed:.9f}")
    print(f"Expansion {expansion:.9f}")
    print(f"Residual {observed - expansion:+.9f}")

    if start is not None:
        rng = random.Random(args.seed)
        gaps = range(start + start % 2, 2 * start + 1, 2)
        baseline = generic_pair_pair_product(primes)
        sample = []
        for _ in range(args.samples):
            k = rng.choice(gaps)
            sample.append(estimate_case(a * k, b * k, shifts, baseline, factors))
        print(f"Sample mean {statistics.mean(sample):.9f}")
        print(f"Sample standard error {statistics.stdev(sample) / math.sqrt(len(sample)):.9f}")


if __name__ == "__main__":
    main()
