#!/usr/bin/env python3
"""Independent, integer-only verifier of ODANI_BERNSTEIN_V1 certificates.

Generator code is deliberately not imported. See CERTIFICATE_FORMAT.md.
"""

import argparse
import gzip
from fractions import Fraction
from math import comb
from pathlib import Path
import sys
from time import perf_counter


T, M, Q = 1 << 30, 1 << 24, 1 << 46
AN, AD = 4047, 2000
DEG = 8
MAGIC = "ODANI_BERNSTEIN_V1"
ROWS = {n: tuple(tuple(comb(n-j, k-j) for j in range(k+1))
                 for k in range(n+1)) for n in (DEG, 2*DEG)}


class CertificateError(Exception):
    pass


def convolution(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i+j] += ai*bj
    return out


def bernstein_numerators(a, n):
    if len(a) > n+1:
        raise CertificateError("unexpected polynomial degree")
    # These are binom(n,k) times the actual degree-n Bernstein coefficients.
    a = tuple(a) + (0,)*(n+1-len(a))
    return tuple(sum(x*w for x, w in zip(a, row)) for row in ROWS[n])


def positive(c):
    if c[0] + sum(min(x, 0) for x in c[1:]) > 0:
        return True
    return min(bernstein_numerators(c, DEG)) > 0


def residual_bernstein(t0, h, c, sigma):
    """Return affine Bernstein numerators (base, coefficient of mu-grid k).

    For F(z;k) in the format note we compute 2*F instead, exploiting
    2*V*V'=(V**2)'. The scaling factor is positive, so signs are unchanged.
    This square-derivative formulation is separate from the generator's.
    """
    d = [T*T-t0*t0, -2*t0*h, -h*h]  # T^2 * (1-t(z)^2)
    b = [AN*AN*x for x in convolution(d, d)]
    b[0] -= AD*AD*T**4
    v2 = convolution(c, c)
    bzv = convolution(b, convolution([t0, h], c))
    f0 = AD*AD*T**5*M
    fg = 4*h*AD*AD*T**3*M*Q*Q
    fl = -sigma*4*h*Q
    base, slope = [], []
    for j in range(2*DEG+1):
        # (t0+h*z)*(V^2)' + 2*h*V^2
        deriv = t0*(j+1)*v2[j+1] if j+1 < len(v2) else 0
        v = f0*(deriv+h*(j+2)*v2[j])
        if j < len(d):
            v -= fg*d[j]
        base.append(v)
        slope.append(fl*bzv[j] if j < len(bzv) else 0)
    return bernstein_numerators(base, 2*DEG), bernstein_numerators(slope, 2*DEG)


def check_segment(t0, h, c, sigma, lo, hi):
    if not positive(c):
        raise CertificateError("polynomial positivity is not certified")
    base, slope = residual_bernstein(t0, h, c, sigma)
    for k, (v, w) in enumerate(zip(base, slope)):
        # Minus is an upper barrier, requiring R >= 0. Plus is a lower
        # barrier, requiring R <= 0. Check the two closed mu endpoints.
        if -sigma*(v+lo*w) < 0 or -sigma*(v+hi*w) < 0:
            raise CertificateError(f"wrong residual sign at Bernstein index {k}")


class Reader:
    def __init__(self, file):
        self.path = Path(file)
        opener = gzip.open if self.path.suffix == ".gz" else open
        self.source = opener(self.path, "rt", encoding="ascii", newline=None)
        self.line = 0

    def close(self):
        self.source.close()

    def next(self):
        raw = self.source.readline()
        self.line += 1
        if not raw:
            self.error("unexpected file end")
        words = raw.split()
        if not words:
            self.error("blank line")
        return words

    def error(self, msg):
        raise CertificateError(f"{self.path}:{self.line}: {msg}")

    def unpack(self, words, keyword, n):
        if not words or words[0] != keyword or len(words) != n+1:
            self.error(f"expected {keyword} followed by {n} integers")
        try:
            return tuple(int(x) for x in words[1:])
        except ValueError:
            self.error("invalid integer")


def read_shoot(reader, first, sigma, lo, hi):
    keyword = "U" if sigma == -1 else "L"
    c0, = reader.unpack(first, keyword, 1)
    if c0 <= 0 or -sigma*(c0*c0-2*Q*Q) < 0:
        reader.error("incorrect initial inequality relative to sqrt(2)")
    t0, count = 0, 0
    words = reader.next()
    while words[0] == "S":
        h, *tail = reader.unpack(words, "S", DEG+1)
        if not 0 < h <= T-t0:
            reader.error("nonpositive or out-of-range segment size")
        c = [c0, *tail]
        try:
            check_segment(t0, h, c, sigma, lo, hi)
        except CertificateError as error:
            reader.error(f"{keyword} at t0={t0}/{T}: {error}")
        t0 += h
        c0 = sum(c)  # Exact continuity, also the next segment's initial value.
        count += 1
        words = reader.next()
    if t0 != T or count == 0:
        reader.error("shoot does not cover all of [0,1]")
    return c0, count, words


def verify_file(path, start, totals):
    reader = Reader(path)
    here, per_file = start, 0
    segments_before = totals["upper"] + totals["lower"]
    try:
        if reader.next() != [MAGIC]:
            reader.error("incorrect certificate version")
        words = reader.next()
        while words != ["END"]:
            lo, hi = reader.unpack(words, "C", 2)
            if lo != here or not 0 < lo < hi:
                reader.error(f"invalid or non-contiguous cell; expected start {here}")
            upper, nu, words = read_shoot(reader, reader.next(), -1, lo, hi)
            lower, nl, words = read_shoot(reader, words, +1, lo, hi)
            if words != ["E"]:
                reader.error("expected end of cell")
            gap = lower-upper
            if gap <= 0:
                reader.error(f"endpoint gap is not strictly positive: {gap}/{Q}")
            if totals["gap"] is None or gap < totals["gap"]:
                totals["gap"], totals["gap_cell"] = gap, (lo, hi)
            totals["upper"] += nu
            totals["lower"] += nl
            totals["cells"] += 1
            per_file += 1
            here = hi
            words = reader.next()
        if reader.source.readline():
            reader.error("trailing content after END")
        if per_file == 0:
            reader.error("empty parameter cover")
    finally:
        reader.close()
    print(f"PASS {path}: [{Fraction(start,M)}, {Fraction(here,M)}], "
          f"{per_file} cells, {totals['upper']+totals['lower']-segments_before} segments",
          flush=True)
    return here


def exact_grid(text):
    value = Fraction(text) * M
    if value.denominator != 1 or value <= 0:
        raise argparse.ArgumentTypeError(f"positive endpoint must be on denominator-{M} grid")
    return value.numerator


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lo", required=True, type=exact_grid)
    parser.add_argument("--hi", required=True, type=exact_grid)
    parser.add_argument("files", nargs="+")
    args = parser.parse_args()
    if args.lo >= args.hi:
        parser.error("--lo must be smaller than --hi")
    start = perf_counter()
    totals = {"cells": 0, "upper": 0, "lower": 0, "gap": None, "gap_cell": None}
    try:
        here = args.lo
        for path in args.files:
            here = verify_file(path, here, totals)
        if here != args.hi:
            raise CertificateError(f"coverage ends at {here}/{M}, expected {args.hi}/{M}")
    except (OSError, CertificateError, UnicodeError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    print(f"VERIFIED [{Fraction(args.lo,M)}, {Fraction(args.hi,M)}]: "
          f"{totals['cells']} cells, {totals['upper']} upper segments, "
          f"{totals['lower']} lower segments")
    print(f"Minimum strict gap = {totals['gap']}/{Q} in cell "
          f"[{totals['gap_cell'][0]}/{M},{totals['gap_cell'][1]}/{M}]")
    print(f"Both mu endpoints and all Bernstein coefficients were checked exactly; "
          f"elapsed {perf_counter()-start:.3f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
