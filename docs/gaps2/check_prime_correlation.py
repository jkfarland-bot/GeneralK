#!/usr/bin/env python3
"""Compare cut-off Goldbach target autocorrelations to the first-order model.

With --centered, compare complete prime and von Mangoldt convolutions at all
even targets in [X, 2X] against N times the Hardy–Littlewood pair singular series.
The centered sums use the midpoint of the twin prime constant bracket. The
exception ceilings use the full bracket and inherit floating-point roundoff.
"""

import argparse
import csv
import math
import sys

import numpy as np


def prime_list(limit):
    flags = np.ones(limit + 1, dtype=bool)
    flags[:2] = False
    for prime in range(2, math.isqrt(limit) + 1):
        if flags[prime]:
            flags[prime * prime :: prime] = False
    return np.flatnonzero(flags)


def prime_log_values(limit, primes):
    values = np.zeros(limit + 1)
    small_primes = primes[primes <= limit]
    values[small_primes] = np.log(small_primes)
    return values


def mangoldt_values(limit, primes):
    values = prime_log_values(limit, primes)
    for prime in primes[primes <= math.isqrt(limit)]:
        prime = int(prime)
        power = prime * prime
        while power <= limit:
            values[power] = math.log(prime)
            power *= prime
    return values


def target_autocorrelation(values):
    extent = len(values) - 1
    padded_length = 1 << (4 * extent).bit_length()
    spectrum = np.fft.rfft(values, n=padded_length)
    return np.fft.irfft(np.abs(spectrum) ** 4, n=padded_length)


def archimedean_density(delta):
    delta = abs(delta)
    if delta <= 1:
        return 2 / 3 - delta**2 + delta**3 / 2
    return max(2 - delta, 0) ** 3 / 6


def local_product(shift, primes):
    if shift % 2:
        return 0.0
    denominators = (primes.astype(float) - 1) ** 4
    numerators = np.where(shift % primes == 0, primes - 1, -1)
    return math.exp(float(np.log1p(numerators / denominators).sum()))


def check_fft():
    values = np.array([0.0, 3.0, 0.0, 2.0, 1.0, 4.0, 2.0])
    convolution = np.convolve(values, values)
    direct = np.correlate(convolution, convolution, mode="full")[len(convolution) - 1 :]
    measured = target_autocorrelation(values)[: len(direct)]
    np.testing.assert_allclose(measured, direct, atol=1e-9)


def weighted_self_convolution(values):
    length = 2 * len(values) - 1
    padded_length = 1 << (length - 1).bit_length()
    spectrum = np.fft.rfft(values, n=padded_length)
    return np.fft.irfft(spectrum**2, n=padded_length)[:length]


def centered_counts(cutoff, primes):
    limit = 2 * cutoff
    first_even = cutoff + cutoff % 2
    targets = np.arange(first_even, limit + 1, 2)
    prime_weights = prime_log_values(limit, primes)
    mangoldt_weights = mangoldt_values(limit, primes)
    proper_power_count = np.count_nonzero(
        (prime_weights[:limit] == 0) & (mangoldt_weights[:limit] > 0)
    )
    prime_counts = weighted_self_convolution(prime_weights)[first_even : limit + 1 : 2].copy()
    mangoldt_counts = weighted_self_convolution(mangoldt_weights)[first_even : limit + 1 : 2].copy()
    return targets, prime_counts, mangoldt_counts, proper_power_count


def twin_prime_constant_bracket(primes, prime_cutoff):
    odd_primes = primes[(primes > 2) & (primes <= prime_cutoff)].astype(float)
    upper = math.exp(math.fsum(np.log1p(-1 / (odd_primes - 1) ** 2)))
    # The omitted factors are a subproduct of the telescoping product over all
    # integers m >= prime_cutoff of 1 - 1/m^2, where m stands for p - 1.
    return upper * (1 - 1 / prime_cutoff), upper


def even_pair_divisor_factors(limit, primes):
    # Entry j is the product over odd primes dividing the target 2*j.
    factors = np.ones(limit // 2 + 1)
    for prime in primes[(primes > 2) & (primes <= limit // 2)]:
        factors[prime::prime] *= (prime - 1) / (prime - 2)
    return factors


def centered_sums(prime_counts, mangoldt_counts, model):
    """Return the three squared sums and the cross term in VΛ − Vprime = VD + cross."""
    prime_error = prime_counts - model
    mangoldt_error = mangoldt_counts - model
    correction = mangoldt_counts - prime_counts
    return (
        float(np.dot(prime_error, prime_error)),
        float(np.dot(mangoldt_error, mangoldt_error)),
        float(np.dot(correction, correction)),
        float(2 * np.dot(prime_error, correction)),
    )


def sse_upper_from_model_bracket(counts, model_lower, model_upper):
    return float(np.maximum((counts - model_lower) ** 2, (counts - model_upper) ** 2).sum())


def check_centered():
    cutoff = 16
    limit = 2 * cutoff
    primes = prime_list(limit)
    targets, prime_counts, mangoldt_counts, proper_power_count = centered_counts(cutoff, primes)
    np.testing.assert_array_equal(targets, np.arange(16, 33, 2))
    for counts, weights in (
        (prime_counts, prime_log_values(limit, primes)),
        (mangoldt_counts, mangoldt_values(limit, primes)),
    ):
        direct = np.convolve(weights, weights)
        np.testing.assert_allclose(weighted_self_convolution(weights), direct, rtol=0, atol=1e-10)
        np.testing.assert_allclose(counts, direct[targets], rtol=0, atol=1e-10)
    # The six powers are 4, 8, 9, 16, 25 and 27. The upper endpoint 32 is excluded.
    np.testing.assert_equal(proper_power_count, 6)

    _, c2_upper = twin_prime_constant_bracket(primes, limit)
    series = 2 * c2_upper * even_pair_divisor_factors(limit, primes)[targets // 2]
    direct_series = [
        math.prod((1 - (1 if target % p == 0 else 2) / p) / (1 - 1 / p) ** 2 for p in primes)
        for target in targets
    ]
    np.testing.assert_allclose(series, direct_series, atol=1e-12, rtol=0)
    sse_prime, sse_mangoldt, sse_correction, cross_term = centered_sums(
        prime_counts, mangoldt_counts, targets * series
    )
    np.testing.assert_allclose(
        sse_mangoldt - sse_prime, sse_correction + cross_term, atol=1e-10, rtol=1e-12
    )


def write_centered(writer, cutoffs, primes, prime_cutoff):
    c2_lower, c2_upper = twin_prime_constant_bracket(primes, prime_cutoff)
    c2_midpoint = (c2_lower + c2_upper) / 2
    factors = even_pair_divisor_factors(2 * max(cutoffs), primes)
    writer.writerow([
        "cutoff", "even_targets", "c2_prime_cutoff", "c2_lower", "c2_upper",
        "sse_prime", "sse_mangoldt", "sse_correction", "signed_cross_term",
        "sse_prime_over_x_cubed", "sse_mangoldt_over_x_cubed", "sse_correction_over_x_cubed",
        "signed_cross_term_over_x_cubed", "sse_prime_over_sse_mangoldt",
        "proper_prime_powers_below_2x", "uniform_correction_budget",
        "prime_margin_lower", "mangoldt_margin_lower",
        "prime_exception_ceiling_estimate", "mangoldt_exception_ceiling_estimate",
    ])
    for cutoff in cutoffs:
        targets, prime_counts, mangoldt_counts, proper_power_count = centered_counts(cutoff, primes)
        scale = 2 * targets * factors[targets // 2]
        model_lower = c2_lower * scale
        model_upper = c2_upper * scale
        sse_prime, sse_mangoldt, sse_correction, cross_term = centered_sums(
            prime_counts, mangoldt_counts, c2_midpoint * scale
        )
        correction_budget = 2 * proper_power_count * math.log(2 * cutoff) ** 2
        prime_margin = 2 * c2_lower * cutoff
        mangoldt_margin = prime_margin - correction_budget
        prime_sse_upper = sse_upper_from_model_bracket(prime_counts, model_lower, model_upper)
        prime_ceiling = prime_sse_upper / prime_margin**2
        # At a genuine exception the Mangoldt count is at most the correction budget.
        # These ceilings are numerical estimates. Floating-point errors are not enclosed.
        mangoldt_ceiling = ""
        if mangoldt_margin > 0:
            mangoldt_sse_upper = sse_upper_from_model_bracket(mangoldt_counts, model_lower, model_upper)
            mangoldt_ceiling = f"{mangoldt_sse_upper / mangoldt_margin**2:.12g}"
        volume = cutoff**3
        writer.writerow([
            cutoff, len(targets), prime_cutoff, f"{c2_lower:.15g}", f"{c2_upper:.15g}",
            f"{sse_prime:.12g}", f"{sse_mangoldt:.12g}", f"{sse_correction:.12g}", f"{cross_term:.12g}",
            f"{sse_prime / volume:.12g}", f"{sse_mangoldt / volume:.12g}",
            f"{sse_correction / volume:.12g}", f"{cross_term / volume:.12g}",
            f"{sse_prime / sse_mangoldt:.12g}" if sse_mangoldt > 0 else "",
            proper_power_count, f"{correction_budget:.12g}", f"{prime_margin:.12g}",
            f"{mangoldt_margin:.12g}", f"{prime_ceiling:.12g}", mangoldt_ceiling,
        ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoffs", nargs="+", type=int, default=[10_000, 40_000, 160_000])
    parser.add_argument(
        "--centered", action="store_true",
        help="compare complete weighted counts on all even targets in [X, 2X]; "
        "exception ceilings are numerical estimates",
    )
    args = parser.parse_args()
    if any(cutoff < 12 for cutoff in args.cutoffs):
        parser.error("each cutoff must be at least 12")
    check_fft()
    check_centered()
    prime_cutoff = max(2 * max(args.cutoffs), 10_000)
    primes = prime_list(prime_cutoff)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if args.centered:
        write_centered(writer, args.cutoffs, primes, prime_cutoff)
        return
    writer.writerow(["cutoff", "shift", "observed_over_x_cubed", "predicted", "residual"])
    for cutoff in args.cutoffs:
        values = mangoldt_values(cutoff, primes)
        correlation = target_autocorrelation(values)
        even_moving = 2 * (cutoff // 4)
        for shift in (0, 1, 2, 6, even_moving):
            observed = correlation[shift] / cutoff**3
            predicted = archimedean_density(shift / cutoff) * local_product(shift, primes)
            writer.writerow(
                [cutoff, shift, f"{observed:.9f}", f"{predicted:.9f}", f"{observed - predicted:.9f}"]
            )


if __name__ == "__main__":
    main()
