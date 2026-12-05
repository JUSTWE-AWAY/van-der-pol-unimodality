"""Exact checker for van der Pol scalar-shoot certificates.

The reduction and the defect/parameter enclosures are proved in the two
scalar-shooting notes. This module only uses Python's standard library.
"""

import argparse
from fractions import Fraction
from functools import lru_cache
import gzip
import json
from math import comb
from pathlib import Path

A = Fraction(4047, 2000)
F_A = A ** 3 / 3 - A
TIME_SCALE = 2 ** 18
PARAMETER_SCALE = 2 ** 16
DATA_SCALE = 2 ** 44
DEFECT_SCALE = 2 ** 44


def add_scaled(target, source, factor):
    for index, coefficient in enumerate(source):
        target[index] += factor * coefficient


def product(left, right):
    result = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, first in enumerate(left):
        for j, second in enumerate(right):
            result[i + j] += first * second
    return result


@lru_cache(maxsize=None)
def bernstein_weights(degree):
    return tuple(
        tuple(Fraction(comb(i, j), comb(degree, j)) for j in range(i + 1))
        for i in range(degree + 1)
    )


def bernstein(power_coefficients):
    weights = bernstein_weights(len(power_coefficients) - 1)
    return [
        sum(coefficient * weight for coefficient, weight in zip(power_coefficients, row))
        for row in weights
    ]


@lru_cache(maxsize=None)
def time_polynomials(start, stop):
    t0 = Fraction(start, TIME_SCALE)
    step = Fraction(stop - start, TIME_SCALE)
    time = [t0, step]
    time_squared = product(time, time)
    one_minus_time_squared = [-value for value in time_squared]
    one_minus_time_squared[0] += 1
    b_poly = [A ** 2 * value for value in product(one_minus_time_squared, one_minus_time_squared)]
    b_poly[0] -= 1
    return step, time, one_minus_time_squared, product(time, b_poly)


def exact_defect(mu, sign, left, right):
    """Return a rigorous bound for |D(p)|/p on one closed time cell."""
    first, value0, deriv0 = left
    last, value1, deriv1 = right
    if not 0 <= first < last <= TIME_SCALE:
        raise ValueError("Invalid time cell")
    step, time, one_minus_time_squared, time_b = time_polynomials(first, last)
    y0 = Fraction(value0, DATA_SCALE)
    y1 = Fraction(value1, DATA_SCALE)
    d0 = step * Fraction(deriv0, DATA_SCALE)
    d1 = step * Fraction(deriv1, DATA_SCALE)

    # Cubic Hermite interpolation on the unit cell. Shared node values give
    # exact continuity, independently of the approximate generator.
    cubic = [y0, d0, 3 * (y1 - y0) - 2 * d0 - d1, 2 * (y0 - y1) + d0 + d1]
    positive_lower = min(bernstein(cubic))
    if positive_lower <= 0:
        raise ValueError("Candidate is not certified positive")

    derivative = [i * coefficient / step for i, coefficient in enumerate(cubic) if i]
    residual = [Fraction(0)] * 9
    add_scaled(residual, product(product(time, cubic), derivative), 1)
    add_scaled(residual, product(cubic, cubic), 1)
    add_scaled(residual, one_minus_time_squared, -2)
    add_scaled(residual, product(time_b, cubic), -2 * sign * mu)
    return max(abs(value) for value in bernstein(residual)) / positive_lower


def ceil_scaled(value):
    scaled = value * DEFECT_SCALE
    return -((-scaled.numerator) // scaled.denominator)


def exact_endpoint(mu, sign, points):
    if len(points) < 2 or points[0][0] != 0 or points[-1][0] != TIME_SCALE:
        raise ValueError("Incomplete time domain")
    if not all(len(point) == 3 and all(type(c) is int for c in point) for point in points):
        raise ValueError("Time nodes must be triples of integers")
    error = 0
    for left, right in zip(points, points[1:]):
        defect = exact_defect(mu, sign, left, right)
        length = Fraction(right[0] - left[0], TIME_SCALE)
        error += ceil_scaled(length * defect)
    return Fraction(points[-1][1], DATA_SCALE), Fraction(error, DEFECT_SCALE)


def parameter_error(mu_lo, mu_hi):
    # The uniform lower bound 2/5 is valid also as mu approaches zero.
    positive_lower = max(Fraction(2, 5), min(Fraction(1), mu_lo * F_A / A))
    return (A ** 2 - 1) ** 2 * (mu_hi - mu_lo) ** 2 / (15 * positive_lower ** 3)


def verify(path, extend_to_zero=False):
    if not (A ** 2 - 1 > Fraction(49, 16) and F_A > Fraction(2, 3)
            and Fraction(2, 5) * A < Fraction(5, 6)):
        raise ValueError("Uniform positive lower bound constants")
    with gzip.open(path, "rt", encoding="utf-8") as source:
        data = json.load(source)
    if data.get("format") != "vdp-scalar-residual-v1":
        raise ValueError("Unrecognized certificate format")
    cells = data["cells"]
    if not cells:
        raise ValueError("No parameter cells")
    active_nodes = set()
    expected = cells[0][0]
    if type(expected) is not int or expected <= 0:
        raise ValueError("Invalid left endpoint")
    for left, right in cells:
        if type(left) is not int or type(right) is not int or left != expected or right <= left:
            raise ValueError(f"Invalid or non-adjacent parameter cell {(left, right)}")
        active_nodes.update((left, right))
        expected = right
    if list(data["range"]) != [cells[0][0], cells[-1][1]]:
        raise ValueError("Certificate range does not match cells")

    endpoint_gaps = {}
    time_cells = 0
    for tick in sorted(active_nodes):
        mu = Fraction(tick, PARAMETER_SCALE)
        minus, plus = data["nodes"][str(tick)]
        below, below_error = exact_endpoint(mu, -1, minus)
        above, above_error = exact_endpoint(mu, 1, plus)
        endpoint_gaps[tick] = above - above_error - below - below_error
        time_cells += len(minus) + len(plus) - 2

    margin = min(
        min(endpoint_gaps[left], endpoint_gaps[right])
        - parameter_error(Fraction(left, PARAMETER_SCALE), Fraction(right, PARAMETER_SCALE))
        for left, right in cells
    )
    if margin <= 0:
        raise ValueError("The lower enclosure of the speed difference is not strictly positive")
    print(f"Verified parameter coverage [{Fraction(cells[0][0], PARAMETER_SCALE)}, "
          f"{Fraction(cells[-1][1], PARAMETER_SCALE)}]")
    print(f"{len(cells)} parameter cells, {len(active_nodes)} parameter nodes, "
          f"{time_cells} shooting cells")
    print(f"Minimum certified normalized gap: {margin} ({float(margin):.9g})")

    if extend_to_zero:
        first = cells[0][0]
        h = Fraction(first, PARAMETER_SCALE)
        lower = 1 - (A ** 2 - 1) * h
        if lower <= 0:
            raise ValueError("No positive weak-end interpolation bound")
        weak_error_factor = 4 * (A ** 2 - 1) ** 2 * h ** 2 / (15 * lower ** 3)
        weak_margin = endpoint_gaps[first] - weak_error_factor
        if weak_margin <= 0:
            raise ValueError("The zero-endpoint interpolation test failed")
        print(f"Certified open weak-end coverage (0, {h}]")
        print(f"Minimum bound for gap/(mu/{h}) there: {weak_margin} "
              f"({float(weak_margin):.9g})")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--extend-to-zero", action="store_true",
                        help="Check the exact interpolation proof down to positive mu=0 limit")
    args = parser.parse_args()
    verify(args.certificate, extend_to_zero=args.extend_to_zero)


if __name__ == "__main__":
    main()

