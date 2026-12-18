"""Check all count regions, price inequalities, and interpolation allowances.
Every computation is integer. The marked test for the curves in the last
input file is done separately by marked.cpp.
"""
from bisect import bisect_left, bisect_right
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Spend, comparator price, coefficient, and count units.
E, P, F, N = 10**8, 10**12, 10**9, 32
M = 66000000


def up(x, y):
    return (x+y-1)//y


def ranges(a, b, h):
    # A degenerate side at b=2 handles two full upper-layer labels.
    w = 0 if b == 2*N and a < 3*N else h
    rmin, rmax, tmin, tmax = 10*E, 0, 10*E, 0
    for i, k in product([a, a+h], [b, b+w]):
        den = (100+s)*e*i + 100*(100-e)*k
        num = (100+s-c)*100*N*E
        rmin = min(rmin, num//den)
        rmax = max(rmax, up(num, den))
        # T = R + V = (c-s)/100 + (1+s e i / (10000 N))R.
        x = E*den*(c-s)*100*N + (10000*N+s*e*i)*num
        y = 10000*N*den
        tmin = min(tmin, x//y)
        tmax = max(tmax, up(x, y))
    if rmax < 9000000 or (b < 2*N and tmin > M):
        return None
    return w, max(9000000, rmin), rmax, tmin, min(tmax, M)


def starts():
    # b >= 1, a >= 2 and a >= ceil(b).
    # In the primary region a >= 6, a < 40 and b < 11.
    # The second region has a <= 6, with the last line covering a=b=6.
    if small:
        for b in range(N, 6*N, N):
            lo = max(2*N, b+N if b != 2*N else 2*N)
            for a in range(lo, (6 if b < 5*N else 7)*N, N):
                yield a, b, N
    else:
        for b in range(N, 12*N, N):
            for a in range(max(6*N, b+N), 40*N, N):
                yield a, b, N


def candidates(a, b, h, j):
    w, rm, rx, tm, tx = ranges(a, b, h)
    # Each target is a possible rounded rival-layer count. If one
    # layer is partly filled by the tested spend, intersect the possible
    # contribution to that layer with (cell_left-k-h,cell_right-k+h).
    I = range(a-N, a+(0 if j == 0 else -N)+h+1, h)
    K = range(b-N*(j > 0), b-N*(j >= 2)+w+1, h)
    for i, k in product(I, K):
        if k < N*(j != 3) or i < max(N, up(k, N)*N):
            continue
        if j < 2:
            base, size, A, B = (0, e, a-i, h) if j == 0 else (e, 100-e, b-k, w)
            if A-h >= N or A+B+h <= 0:
                continue
            left, right = max(0, A-h), min(N, A+B+h)
            lo = (base*N+size*left)*rm//(100*N)
            hi = up((base*N+size*right)*rx, 100*N)
        elif j == 2:
            lo, hi = rm, tx
        else:
            lo, hi = tm, tx
        hi = min(hi, M)
        if hi >= lo:
            yield (j, i, k), min(lo, M-1), min(M, max(hi, lo+1))


def pairs(cell):
    a, b, h = cell
    for j in (0, 1, 2 if b >= 2*N else 3):
        seq = list(candidates(a, b, h, j))
        for t, lo, hi in seq:
            for u, l, r in seq:
                if 0 <= t[1]-u[1] <= h and 0 <= t[2]-u[2] <= h and max(lo, l) <= min(hi, r):
                    yield t, u, max(lo, l), min(M, max(max(lo, l)+1, min(hi, r)))

class Endpoint:
    def __init__(self, key, t, p):
        j, i, k = key
        self.t, self.p = t, p
        assert 0 <= p and p*M <= t*P
        K = (100+s)*e*i + 100*(100-e)*k
        if j:
            K += s*e*N
        if j == 2:
            K += 10000*N
        D = (100+s-c)*E - ((100+s)*t if j == 0 else 100*t if j == 1 else 0)
        if j == 3:
            K = e*i + (100-e)*k
            D = E-t
        # Rival list in units of 1/(K E).
        self.K = K
        rest = [D*(e*min(N, i-l)+(100-e)*max(0, min(N, k-l))) for l in range(N, i, N)]
        self.rv = [(E-t)*K-sum(rest), *rest]
        assert min(self.rv) >= 0
        # z=(R,U), (U,V), and extended hinges with denominator den.
        U = K*E - e*D*(i + N*(j > 0)) - K*t*(j == 0)
        self.den = 100*K*E
        self.z = (self.den, 10000*N*D, 100*U)
        self.A = (100*U, c*K*E-s*U)
        self.hinge = (100*(K*t-e*N*D)*(j > 0), 100*(K*t-100*N*D)*(j >= 2))

    def distance(self, other):
        i, j = self.rv, other.rv
        assert len(i) >= len(j)
        return sum(abs(x*other.K-y*self.K) for x, y in zip(i, j+[0]*(len(i)-len(j))))


class Row:
    def __init__(self, key, l, r, pl, pr, fee):
        assert 0 <= l < r <= M and 0 <= fee <= E//100
        self.ends = Endpoint(key, l, pl), Endpoint(key, r, pr)
        self.fee = fee


def alpha(vec, z):
    return (sum(x*y for x, y in zip(vec[::2], z)), sum(x*y for x, y in zip(vec[1::2], z)))


def test_pair(X, Y, vec):
    # d = numerator / (12 K_x K_y E) bounds the expected positive
    # predecessor-mass change. Compare fees in units of 1/E.
    x, y = X.ends, Y.ends
    diff = max(u.distance(v) for u, v in zip(x, y))
    h = x[1].t
    s2 = max(M, 2*(M-h))
    den = 12*x[0].K*y[0].K*E
    for u, v in zip(x, y):
        assert u.t == v.t
        # 3 min(fee) max(1/2,1-h/M) >= d |p_x-p_y|/t.
        assert 3*min(X.fee, Y.fee)*s2*den*P*u.t >= 2*M*E**2*diff*abs(u.p-v.p)
    # Sum over triples of endpoint indices. The four sums are
    # cubic Bernstein coefficients times their binomial weights.
    ux = [alpha(vec, u.z) for u in x]
    uy = [alpha(vec, u.z) for u in y]
    D = x[0].den*y[0].den*F
    C = [0]*4
    for a, b, j in product(range(2), repeat=3):
        t = x[a].t
        val = (E*(x[a].p+y[a].p) - 2*t*P)*D
        for l in (0, 1):
            dx = E*x[j].hinge[l]-t*x[j].A[l]
            dy = E*y[j].hinge[l]-t*y[j].A[l]
            val -= P*(ux[b][l]*dy+uy[b][l]*dx)
        C[a+b+j] += val
    assert min(C) >= 0, C
    # The extra margin lets us replace the price rule by finitely
    # many rational piecewise-linear curves for the exact row oracle.
    for k in range(0 if x[0].t else 1, 4):
        assert C[k]*10**6 >= 6*D*P*x[1].t

def check_cell(cell, vec, table):
    a, b, h = cell
    assert sum(map(abs, vec)) <= 40*F
    w, *_ = ranges(*cell)
    for i, k in product((a, a+h), (b, b+w)):
        den = (100+s)*e*i+100*(100-e)*k
        D = 100+s-c
        z = (den, 100*D*N, den-e*D*i)
        assert min(alpha(vec, z)) >= 0
    checks = 0
    for t, u, left, right in pairs(cell):
        for j in range(bisect_right(grid, left)-1, bisect_left(grid, right)):
            lo, hi = grid[j:j+2]
            try:
                test_pair(table[h, t, lo, hi], table[h, u, lo, hi], vec)
            except Exception:
                print("Failed", cell, t, u, lo, hi)
                raise
            checks += 1
    assert checks
    return checks


def visit(cell):
    if ranges(*cell) is None:
        return 0
    if cell in regions:
        return check_cell(cell, regions.pop(cell), rows)
    a, b, h = cell
    d = h//2
    assert h == 2*d and d > 0, cell
    return sum(visit((i, k, d)) for i, k in product(
        (a, a+d), [b] if b == 2*N and a < 3*N else [b, b+d]))


def read(path, columns):
    for line in Path(path).read_text().splitlines():
        row = tuple(map(int, line.split()))
        assert len(row) == columns
        yield row


if __name__ == "__main__":
    _, mode, cell_path, record_path = sys.argv
    assert mode in ("bank", "small")
    small = mode == "small"
    e, s, c = (30, 0, 13) if small else (23, 23, 28)
    grid = sorted({0, M, 12500000} | set(range(1000000, M, 1000000)))
    regions = {}
    for a, b, h, *v in read(cell_path, 9):
        assert (a, b, h) not in regions
        regions[a, b, h] = v
    n = len(regions)
    rows = {}
    for h, j, i, k, a, b, l, r, fee, tilt in read(record_path, 10):
        key = j, i, k
        ind = h, key, a, b
        assert ind not in rows
        rows[ind] = Row(key, a, b, l, r, fee)
    count = sum(visit(cell) for cell in starts())
    assert not regions
    print(mode, n, "regions,", len(rows), "price segments,", count, "pair tests passed")

