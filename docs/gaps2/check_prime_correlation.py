#!/usr/bin/env python3
"""Compare cut-off Goldbach target autocorrelations to the first-order model."""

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


def mangoldt_values(limit, primes):
    values = np.zeros(limit + 1)
    small_primes = primes[primes <= limit]
    values[small_primes] = np.log(small_primes)
    for prime in small_primes[small_primes <= math.isqrt(limit)]:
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoffs", nargs="+", type=int, default=[10_000, 40_000, 160_000])
    args = parser.parse_args()
    if any(cutoff < 12 for cutoff in args.cutoffs):
        parser.error("each cutoff must be at least 12")
    check_fft()
    primes = prime_list(max(2 * max(args.cutoffs), 10_000))
    writer = csv.writer(sys.stdout, lineterminator="\n")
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
