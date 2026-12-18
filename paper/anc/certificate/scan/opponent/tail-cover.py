"""Check the geometry and aggregate charges for the low-concentration region.

Rows are in units of 1e-8. Each gives h, Hhi, Hlo, l, m, U, V,
alpha, beta. The marked continuation inequalities are verified separately.
"""

import argparse
from collections import defaultdict
from pathlib import Path


UNIT = 10**8
MAX_SPEND = 66_000_000
LOW = 49_000_000
BOUND = 14_500_000
MIN_ROOT = 1_500_000
MAX_ROOT = 9_000_000


def check(ok, *why):
    if not ok:
        raise ValueError(why)


def covers(intervals, left, right):
    """A closed interval is covered by a finite union of closed intervals."""
    end = left
    for lo, hi in sorted(intervals):
        if lo > end:
            break
        end = max(end, hi)
    return end >= right


def verify(path):
    groups = defaultdict(list)
    count = 0
    for line, data in enumerate(Path(path).read_text().splitlines(), 1):
        if not data.strip():
            continue
        h, hi, lo, l, m, u, v, a, b = map(int, data.split())
        check(m == v == BOUND, line, "threshold")
        check(0 < h <= lo <= hi <= MAX_ROOT and lo >= MIN_ROOT, line, "axes")
        check(0 <= l <= u <= UNIT, line, "bounds")
        check(0 <= a <= UNIT and 0 <= b <= UNIT, line, "multipliers")
        if lo == hi:
            check(hi == MIN_ROOT and b == 0, line, "residual region")
        # The charge divided by t is increasing. Its minimum as t tends
        # to zero and its maximum at the largest relevant spend suffice.
        base = UNIT**2 - a*l - b*m
        check(base >= LOW * UNIT, line, "low price")
        top = min(h+u, hi+v, MAX_SPEND)
        price = top*base + UNIT*(a*max(0, top-h)+b*max(0, top-lo))
        check(MAX_SPEND * price <= top * UNIT**3, line, "high price")
        groups[h, hi, lo].append((l, u))
        count += 1

    spans = []
    residual = False
    for (h, hi, lo), intervals in groups.items():
        # For a root H in [lo,hi] with A_H = BOUND, the smaller capped
        # sum A_h is at least BOUND+lo-h. In the residual region only
        # A_hi <= BOUND is required, so use the trivial lower bound zero.
        left = 0 if lo == hi else BOUND + lo - h
        # The upper bound follows from min(t,h) >= h/hi * min(t,hi).
        right = UNIT - ((UNIT - BOUND)*h)//hi
        check(covers(intervals, left, right), h, hi, lo, "coverage of A_h")
        if lo == hi:
            residual = True
        else:
            spans.append((lo, hi))
    check(residual, "missing residual region")
    check(covers(spans, MIN_ROOT, MAX_ROOT), "coverage of roots")
    return count, len(spans)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("table", type=Path)
    rows, bands = verify(parser.parse_args().table)
    print("Covered A_0.09 <= 0.145 using", rows, "rows and", bands, "root intervals")
