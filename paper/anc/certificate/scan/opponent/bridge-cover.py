"""Check the geometry and charges for the fixed-threshold region.

Rows are in units of 1e-8. Each gives h, Hhi, Hlo, l, m, U, V,
alpha, beta. The marked continuation inequalities are verified separately.
"""

import argparse
from collections import defaultdict
from pathlib import Path


UNIT = 10**8
MAX_SPEND = 66_000_000
LOW = 49_000_000
AXIS = 9_000_000
SMALL = 2_070_000
WEIGHT = 23_000_000
LIMIT = 28_000_000
MIN_BOUND = 14_500_000
MAX_BOUND = (UNIT * LIMIT - WEIGHT * (AXIS - SMALL) + UNIT + WEIGHT - 1) // (UNIT + WEIGHT)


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
        check(MIN_BOUND <= m <= v <= MAX_BOUND, line, "threshold")
        check(0 < h <= SMALL and lo == hi == AXIS, line, "axes")
        check(0 <= l <= u <= UNIT, line, "bounds")
        check(0 <= a <= UNIT and 0 <= b <= UNIT, line, "multipliers")
        # The charge divided by t is increasing. Its minimum as t tends
        # to zero and its maximum at the largest relevant spend suffice.
        base = UNIT**2 - a*l - b*m
        check(base >= LOW * UNIT, line, "low price")
        top = min(h+u, hi+v, MAX_SPEND)
        price = top*base + UNIT*(a*max(0, top-h)+b*max(0, top-lo))
        check(MAX_SPEND * price <= top * UNIT**3, line, "high price")
        groups[h, m, v].append((l, u))
        count += 1

    spans = []
    for (h, m, v), intervals in groups.items():
        # A_AXIS >= m > 0. Lowering the threshold to h increases this
        # total by at least AXIS - h.
        left = m + AXIS - h
        # A_SMALL <= (LIMIT - m)/WEIGHT. Summing the inequality
        # min(t,h) >= (h/SMALL) min(t,SMALL) gives the upper bound.
        right = UNIT - UNIT*h*(WEIGHT-LIMIT+m)//(SMALL*WEIGHT)
        check(covers(intervals, left, right), h, m, v, "coverage of A_h")
        spans.append((m, v))
    check(covers(spans, MIN_BOUND, MAX_BOUND), "coverage of A_0.09")
    return count, len(spans)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("table", type=Path)
    rows, bands = verify(parser.parse_args().table)
    print("Covered the fixed-threshold region using", rows, "rows and", bands, "intervals")

