"""Compare the moving-gap expansion with the existing g2 sieve."""

import argparse
import csv
import io
import math
import subprocess
import sys


EULER_GAMMA = 0.5772156649015328606
WINDOWS = (10_000, 30_000, 100_000, 300_000, 1_000_000)


def primes_up_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            count = (limit - p * p) // p + 1
            sieve[p * p :: p] = b"\x00" * count
    return [p for p in range(2, limit + 1) if sieve[p]]


def prime_factors(n):
    """Return the distinct prime divisors of a positive offset."""
    factors = set()
    p = 2
    while p * p <= n:
        if n % p == 0:
            factors.add(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        factors.add(n)
    return factors


def lambda_factor(k1, k2, c, p):
    left = len({0, k1 % p})
    right = len({0, k2 % p})
    combined = len({0, k1 % p, c % p, (c + k2) % p})
    return (p - 1) * (p - combined) / ((p - left) * (p - right))


def x_log_x(x):
    return 0.0 if x == 0 else x * math.log(x)


def collision_coefficients(k1, k2, primes):
    collisions = (0, k1 - k2, k1, -k2)
    exceptional = {2, 3}
    for n in (k1, k2, abs(k1 - k2), k1 + k2):
        exceptional.update(prime_factors(n))

    good = [p for p in primes if p not in exceptional]
    good_product = math.exp(math.fsum(math.log1p(-1 / (p - 2) ** 2) for p in good))
    good_log_sum = math.fsum(-math.log(p) / ((p - 1) * (p - 3)) for p in good)
    for c in collisions:
        factors = {p: lambda_factor(k1, k2, c, p) for p in exceptional}
        kappa = good_product * math.prod(factors.values())
        exceptional_log_sum = math.fsum(
            (local - 1) * math.log(p) * good_product
            * math.prod(other for q, other in factors.items() if q != p)
            for p, local in factors.items()
        )
        yield c, kappa, kappa * good_log_sum + exceptional_log_sum


def predict(k1, k2, window, primes):
    logarithm = math.log(window)
    terms = []
    for c, kappa, local_log_sum in collision_coefficients(k1, k2, primes):
        theta = c / window
        weight = max(0.0, 1.0 - abs(theta))
        scale_log = (
            x_log_x(abs(theta - 1)) / 2
            + x_log_x(abs(theta + 1)) / 2
            - x_log_x(abs(theta))
        )
        terms.append(
            weight - scale_log * kappa
            + weight * (
                kappa * (1 - EULER_GAMMA - math.log(2 * math.pi) - logarithm)
                + local_log_sum
            )
        )
    return math.fsum(terms)


def cases(window):
    rich_gap = 2310 * (3 * window // (4 * 2310))
    return (
        ("both-inside", window // 2, window // 2 + 2),
        ("across-endpoint", window - 2, window + 4),
        ("both-outside", 3 * window // 2, 3 * window // 2 + 2),
        ("growing-difference", 2 * window // 5, 6 * window // 5),
        ("small-prime-divisors", rich_gap, rich_gap + 30),
    )


def observed(sieve, k1, k2, window):
    result = subprocess.run(
        [sieve, str(k1), str(k2), str(window)], capture_output=True, text=True, check=True
    )
    for row in csv.DictReader(io.StringIO(result.stdout)):
        if int(row["H"]) == window:
            return float(row["F"])
    raise ValueError(f"The sieve did not report H = {window}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sieve", help="Compiled executable from docs/gaps2/g2.cpp")
    parser.add_argument("--windows", nargs="+", type=int, choices=WINDOWS, default=WINDOWS[:-1])
    parser.add_argument("--prime-cutoff", type=int, default=1_000_000)
    args = parser.parse_args()
    if args.prime_cutoff < 5:
        parser.error("--prime-cutoff must be at least 5")

    primes = primes_up_to(args.prime_cutoff)
    writer = csv.writer(sys.stdout)
    writer.writerow(("case", "k1", "k2", "H", "observed", "predicted", "observed_minus_predicted"))
    for window in args.windows:
        for label, k1, k2 in cases(window):
            value = observed(args.sieve, k1, k2, window)
            prediction = predict(k1, k2, window, primes)
            writer.writerow((label, k1, k2, window, f"{value:.9f}", f"{prediction:.9f}",
                             f"{value - prediction:.9f}"))
            sys.stdout.flush()


if __name__ == "__main__":
    main()
