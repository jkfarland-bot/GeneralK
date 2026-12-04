#!/usr/bin/env python3
"""Check the singular-series model with the Goldbach interval-length weight."""

import argparse
from fractions import Fraction
import math

from check_far_gaps import cached_factorizer, estimate_case, generic_pair_pair_product
from check_proportional import EULER_GAMMA, collision_coefficients, primes_up_to


def intersection_weight(x, gap1, gap2):
    """Use the paper's root-shift orientation, the negative of the prime-count shift."""
    length = max(0, min(gap1, gap2 + x) - max(0, x))
    return max(0, 1 - abs(x)) * length


def weight_pieces(gap1, gap2):
    breaks = sorted({Fraction(-1), Fraction(0), Fraction(1), *(
        b for b in (-gap2, gap1 - gap2, gap1) if -1 < b < 1
    )})
    for lower, upper in zip(breaks[:-1], breaks[1:], strict=True):
        middle = (lower + upper) / 2
        tent_slope = 1 if middle < 0 else -1
        if gap2 + middle < gap1:
            length_slope, length_constant = 1, gap2
        else:
            length_slope, length_constant = 0, gap1
        length_slope -= int(middle > 0)
        if length_slope * middle + length_constant <= 0:
            yield lower, upper, 0, 0
        else:
            yield lower, upper, tent_slope * length_slope, length_slope + tent_slope * length_constant


def abs_x_log_x(x):
    size = abs(x)
    return size * math.log(size) if size else 0.0


def integrate_abs_x_log_x(x):
    size = abs(x)
    value = size**2 * (math.log(size) / 2 - 1 / 4) if size else 0.0
    return value if x >= 0 else -value


def archimedean_term(weight, theta):
    contributions = []
    previous_derivative = 0
    for left, right, quadratic, linear in weight:
        lower, upper = float(left - theta), float(right - theta)
        derivative = 2 * quadratic * left + linear
        contributions.append(float(derivative - previous_derivative) * abs_x_log_x(lower) / 2)
        contributions.append(
            quadratic * (integrate_abs_x_log_x(upper) - integrate_abs_x_log_x(lower))
        )
        previous_derivative = 2 * quadratic * right + linear
    contributions.append(-float(previous_derivative) * abs_x_log_x(float(1 - theta)) / 2)
    return math.fsum(contributions)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("window", type=int)
    parser.add_argument("gap1", type=int)
    parser.add_argument("gap2", type=int)
    args = parser.parse_args()
    window, gap1, gap2 = args.window, args.gap1, args.gap2
    if window < 2 or min(gap1, gap2) <= 0 or gap1 == gap2 or gap1 % 2 or gap2 % 2:
        parser.error("require a window ≥ 2 and two distinct positive even gaps")

    prime_limit = max(1_000_000, window + gap1 + gap2)
    primes = primes_up_to(prime_limit)
    factors = cached_factorizer(window + gap1 + gap2, primes)
    generic_product = generic_pair_pair_product(primes)
    scaled1, scaled2 = Fraction(gap1, window), Fraction(gap2, window)
    shifts = [
        (h, float(intersection_weight(Fraction(h, window), scaled1, scaled2)))
        for h in range(1 - window, window) if h
    ]
    observed = estimate_case(gap1, gap2, shifts, generic_product, factors)
    pieces = tuple(weight_pieces(scaled1, scaled2))
    constant = 1 - EULER_GAMMA - math.log(2 * math.pi) - math.log(window)
    predicted = math.fsum(
        float(intersection_weight(Fraction(c, window), scaled1, scaled2))
        * (1 + kappa * constant + local_log_sum)
        - kappa * archimedean_term(pieces, Fraction(c, window))
        for c, kappa, local_log_sum in collision_coefficients(gap1, gap2, primes)
    )
    print(f"observed {observed:.9f}")
    print(f"predicted {predicted:.9f}")
    print(f"residual {observed - predicted:+.9f}")


if __name__ == "__main__":
    main()
