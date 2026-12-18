"""Exact endpoint checks for the one-opponent posterior test.

Input has L T N, L+1 phase knots and T+1 tag cuts in units of 1/10000,
then L+1 reserve coefficients and (L+1)*2*T*(N+1) cost entries in units of
1/10**9, indexed by phase, tag, opponent bit and occupancy knot. See
posterior-opponent.md for the proof. The marked high check is separate.
"""

import argparse
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm
from pathlib import Path


DATA_UNIT = 10**9
SCALE = 10**14
COORD = 10**10
LOW = Q(49,100)
TILT = Q(33,10)
DEPTH = 11

# Each row gives the spend limits, bridge ratio, normalized width and
# cutoff in thousandths. The remaining pairs are left and right tail
# rates in units of 1/10000, indexed by 2*tag + opponent bit.
DATA = (
    (0, 20, 630, 320, 600,
     ((10235, 11193), (1101, 22), (7275, 6884), (9163, 7639),
      (6332, 4667), (5542, 3206), (4457, 4213), (6325, 4860))),
    (20, 50, 670, 300, 450,
     ((13388, 11777), (1420, 9), (9396, 7235), (10830, 7840),
      (7993, 4761), (7376, 3235), (6127, 4344), (8352, 4999))),
    (50, 80, 700, 280, 300,
     ((0, 18695), (0, 693), (10778, 8062), (14600, 8018),
      (9720, 5199), (8584, 3278), (7743, 4230), (10195, 4855))),
    (80, 110, 735, 250, 0,
     ((0, 17494), (2643, 10), (10628, 7842), (16382, 10158),
      (13726, 5898), (10753, 3340), (11224, 4035), (11337, 5049))),
    (110, 150, 755, 210, 0,
     ((0, 15198), (2751, 113), (9449, 7365), (13420, 11871),
      (14306, 5824), (10901, 2872), (11037, 4001), (12527, 4869))),
    (150, 200, 770, 170, 0,
     ((0, 11856), (1701, 434), (8169, 6025), (13146, 11372),
      (13410, 5623), (10031, 3205), (9787, 3422), (11885, 4556))),
    (200, 245, 790, 120, 0,
     ((0, 8849), (0, 674), (1660, 5313), (14082, 9069),
      (13835, 5279), (12011, 3297), (10855, 4258), (6476, 4604))),
    (245, 660, 800, 0, 0,
     ((0, 0), (0, 0), (0, 0), (0, 0),
      (0, 0), (0, 0), (0, 0), (0, 0))),
)
BANDS = tuple((Q(a, 1000), Q(b, 1000), Q(mid, 1000), Q(width, 1000),
               Q(eta, 1000), rates)
              for a, b, mid, width, eta, rates in DATA)


def check(ok, *why):
    if not ok:
        raise ValueError(why)


def floor(q, unit=1):
    return unit * q.numerator // q.denominator


def ceil(q, unit=1):
    return -floor(-q, unit)


def blend(row, mass, index):
    """mass times the interpolated entry at knot index index / mass."""
    if not mass:
        return 0
    i, r = divmod(index, mass)
    return mass * row[i] + (r and r * (row[i+1] - row[i]))


def chord(x, y, n, lo, hi):
    """Get a supporting line of the lower hull at a constrained minimizer.

    x is an increasing tuple of integers. y has the same indexing.
    lo/n and hi/n use the same units as x.
    """
    stack = []
    for i, z in enumerate(y):
        while len(stack) >= 2:
            a, b = stack[-2:]
            if (y[b]-y[a])*(x[i]-x[b]) < (z-y[b])*(x[b]-x[a]):
                break
            stack.pop()
        stack.append(i)
    k = min(stack, key=y.__getitem__)
    if lo <= n*x[k] <= hi and lo != hi:
        return y[k], 0, 1
    r = lo if n*x[k] < lo else hi
    h = 1
    while n*x[stack[h]] < r:
        h += 1
    a, b = stack[h-1:h+1]
    return x[b]*y[a] - x[a]*y[b], y[b]-y[a], x[b]-x[a]


def value(line, unit, x):
    a, b, d = line
    return (a*unit+b*x)//(d*unit)


@lru_cache(maxsize=4096)
def means(q, N):
    # A Taylor polynomial from below for exp(q).
    power = Q(1)
    for k in range(18, 0, -1):
        power = 1 + q*power/k
    return floor((1-1/power)*N, COORD), ceil(min(q, 1)*N, COORD)


class Certificate:
    def __init__(self, name, target, bands):
        self.bands = bands
        self.max_spend = bands[-1][1]
        check(0 < target <= 1, 'target')
        numbers = iter(map(int, Path(name).read_text().split()))
        self.L, self.T, self.N = L, T, N = tuple(next(numbers) for _ in range(3))
        check(L >= 1 and T >= 1 and N >= 2, 'dimensions')
        check(Q(1,2) <= self.max_spend < 1, 'spend parameters')
        end = 0
        for a, b, mid, width, eta, reward in self.bands:
            check(a == end and a < b <= self.max_spend, 'coverage')
            check(0 < LOW <= mid <= 1 and (not width or len(reward)==2*T), 'lower endpoints')
            check(not width or 0 < width <= 1-self.max_spend/(1-b), 'width')
            check(0 <= eta and (not eta or
                  eta*b < min(width*(1-b), 1-self.max_spend-b)), 'cutoff')
            end = b
        check(end == self.max_spend, 'spend coverage')
        self.goal = target
        self.knots = tuple(range(N+1))
        self.times = tuple(Q(next(numbers), 10000) for _ in range(L+1))
        self.tags = tuple(Q(next(numbers), 10000) for _ in range(T+1))
        for seq in (self.times, self.tags):
            check(seq[0] == 0 and all(a < b for a, b in zip(seq, seq[1:])), seq)
        check(self.tags[-1] == 1 and 1 in self.times, "axis endpoints")
        self.moments = self.tag_moments()
        self.T = T = 2*T
        check(0 <= TILT <= 4, 'pre credit')
        self.reserve = tuple(next(numbers) for _ in range(L+1))
        self.cost = tuple(tuple(tuple(next(numbers) for _ in range(N+1))
                                for _ in range(T)) for _ in range(L+1))
        check(next(numbers, None) is None, "extra table data")
        for i, rows in enumerate(self.cost):
            check(0 <= self.reserve[i] <= DATA_UNIT, "reserve range", i)
            for f in rows:
                check(all(0 <= y <= DATA_UNIT for y in f), 'cost range')
                check(i or f[0] == 0, "initial cost")
                check(all(N*y >= k*self.reserve[i] for k, y in enumerate(f)), "cost sign")
                slopes = [b-a for a, b in zip(f, f[1:])]
                check(all(0 <= N*s <= DATA_UNIT for s in slopes), "slopes")
                check(slopes == sorted(slopes), "convexity")

    def unmarked_lines(self, t0, t1, width, eta):
        """Endpoint formulas for each candidate predecessor path."""
        N = self.N
        paths = [(0, 0), (1-t0, 1-t1)]
        if eta:
            paths.append((eta*t0,eta*t1))
        if width:
            paths += [((1-t0)*a,(1-t1)*a) for a in (width,1-width)]
        for j in range(1, N):
            if t1 <= Q(N-j, N) and eta < Q(j,N-j):
                paths.append((t0*j/(N-j), t1*j/(N-j)))
        pieces = []
        for x0, x1 in paths:
            left = min(x0/(1-t0), x1/(1-t1))
            right = max(x0/(1-t0), x1/(1-t1))
            transitions = []
            for t, x in ((t0, x0), (t1, x1)):
                if not t:
                    continue
                D = lcm(t.denominator, x.denominator)
                T, X = int(t*D), int(x*D)
                coords = []
                for j in range(N+1):
                    gain = min(T*j, X*(N-j))
                    coords.append((X*j+gain, (D-X)*j-gain))
                transitions.append((D, T, X, coords))
            pieces.append((floor(left, COORD), ceil(right, COORD), transitions))
        return pieces

    def unmarked(self, start, end, mid, width, eta, reward):
        N = self.N
        cuts = {start, end}
        for i in range(1, N):
            for t in [Q(i,N), *(s*i/(N-i+s*i) for s in (width,1-width))]:
                if start < t < end:
                    cuts.add(t)
        density = 480 if width and start else 120
        cuts.update(Q(i,density) for i in range(1, ceil(self.max_spend, density))
                    if start < Q(i,density) < end)
        cuts = sorted(cuts)
        # For each fixed order, X <= E v. On an unmarked step replacing
        # the reserve a X by a v gives a lower bound after averaging.
        shift = tuple(tuple(tuple(N*y-k*self.reserve[j] for k, y in enumerate(f))
                           for f in rows) for j, rows in enumerate(self.cost))
        score_unit = N*DATA_UNIT
        time_cap = self.times[min(2, self.L)]
        count = 0
        for t0, t1 in zip(cuts, cuts[1:]):
            paths = self.unmarked_lines(t0, t1, width, eta)
            order = sorted((z, i) for i, p in enumerate(paths) for z in p[:2])
            x0 = tuple(sorted(set(x for x, i in order)))
            groups = tuple(tuple(i for z, i in order if z == x) for x in x0)
            b = mid
            r = 1-mid*t0

            def knot(f):
                # Upper bound the normalized Jensen gap by the worse end.
                result = []
                for _, _, trans in paths:
                    vals = [SCALE*10]*(N+1)
                    for D, T, X, coords in trans:
                        denom = b.denominator*r.denominator*T*score_unit
                        B = b.numerator*r.denominator*T
                        R = b.denominator*r.numerator
                        for j, (p, q) in enumerate(coords):
                            inc = blend(f, X, p)+blend(f, D-X, q)-D*f[j]
                            y = SCALE*(B*f[j]-R*inc)//denom
                            if y < vals[j]:
                                vals[j] = y
                    result.append(tuple(vals))
                return tuple(result)

            tables = tuple(tuple(knot(f) for f in rows) for rows in shift)

            def phase(i, a, b, depth):
                nonlocal count
                qs = [self.times[i] + w*(self.times[i+1]-self.times[i]) for w in (a, b)]
                interval = [means(q, N) for q in qs]
                scales = [SCALE*min(q,time_cap) for q in qs]
                scales = [scales[0], sum(scales), scales[1]]
                total = [[],[],[]]
                for k in range(self.T):
                    v0, v1 = tables[i][k], tables[i+1][k]
                    v = [[] for _ in range(3)]
                    for j, (y0, y1) in enumerate(zip(v0, v1)):
                        lines = []
                        for h, w in enumerate((a,b)):
                            if not w:
                                y = y0
                            elif w == 1:
                                y = y1
                            else:
                                p, q = w.numerator, w.denominator
                                y = [(s*(q-p)+t*p)//q for s,t in zip(y0,y1)]
                            lines.append(chord(self.knots, y, COORD, *interval[h]))
                        # Form the three phase Bernstein coefficients.
                        # The middle coefficient is doubled throughout.
                        for h, d in ((0,0),(1,1),(0,1),(1,0)):
                            line = lines[h]
                            point = interval[d][line[1]<0]
                            y = value(line, COORD, point)
                            if h == 1 and d == 0:
                                v[1][-1] += y
                            else:
                                v[h+d].append(y)
                    for h, column in enumerate(v):
                        total[h].append([min(column[i] for i in ids) for ids in groups])
                if all(self.conditional_hull(x0,column,
                                             min(Q(1),self.max_spend/(1-t1)),
                                             width,reward,sc)
                       for column,sc in zip(total,scales)):
                    count += 1
                    return
                check(depth < DEPTH, "unmarked", t0, t1, qs)
                mid = (a+b)/2
                phase(i, a, mid, depth+1)
                phase(i, mid, b, depth+1)
            for i in range(self.L):
                phase(i, Q(0), Q(1), 0)
        print("Unmarked phase rectangles", start, end, count, flush=True)

    def integral(self, k, n, a, b):
        from math import comb
        return sum((-1)**j*comb(n,j)*(b**(k+j+1)-a**(k+j+1))/(k+j+1)
                   for j in range(n+1))

    def tag_moments(self):
        data = []
        for a,b in zip(self.tags,self.tags[1:]):
            for bit in (0,1):
                w = self.integral(bit,1-bit,a,b)
                h = self.integral(bit+1,1-bit,a,b)/w
                h2 = self.integral(bit+2,1-bit,a,b)/w
                data.append((w, h, bit-h,h2))
        return data

    def conditional_hull(self, x0, values, bound, width, rates, scale):
        """Each support is valid jointly for all allowed opponent widths."""
        rows = []
        k0 = min(width,bound)
        pieces = []
        if k0:
            pieces.append((Q(0),k0))
        if k0<bound:
            pieces.append((k0,bound))
        for k, (column,(w,h,delta,h2)) in enumerate(zip(values,self.moments)):
            alpha,beta = rates[k] if width else (0,0)
            check(min(alpha,beta)>=0, 'fee sign')
            a, b = alpha*scale/10000, beta*scale/10000
            if a or b:
                W = int(width*COORD)
                check(W==width*COORD,'width scale')
                column = [v+floor((a*max(W-x,0)+b*max(x+W-COORD,0))/COORD)
                          for v,x in zip(column,x0)]
            rows.append((column,w,h,delta,k%2,h2,a,b))
        for start,end in pieces:
            left, right = start,end
            rising = falling = None
            # Any successful pair of supports proves the bound. The number
            # of bisections affects only whether such a pair is found.
            for _ in range(16):
                loc = (left+right)/2
                ends = [Q(0),Q(0)]
                for column,w,h,delta,bit,h2,a,b in rows:
                    point = COORD*(h+delta*loc)
                    line = chord(x0,column,point.denominator,point.numerator,
                                 point.numerator)
                    for j,mu in enumerate((start,end)):
                        r = min(width,mu)
                        lo = (width-r)*(1-2*h+h2)+r*(1-bit)*(1-h)
                        hi = (width-r)*h2+r*bit*h
                        arg = COORD*(h+delta*mu)
                        y = value(line,arg.denominator,arg.numerator)
                        ends[j] += w*(y-a*lo-b*hi)
                v,u = ends
                if min(v,u) >= 0:
                    break
                if u > v:
                    right = loc
                    rising = (v,u)
                elif u < v:
                    left = loc
                    falling = (v,u)
                else:
                    return False
                if rising and falling:
                    a,b = rising
                    c,d = falling
                    if b>=0 and c>=0 and b*c >= a*d:
                        break
            else:
                return False
        return True

    def arcs(self, two, opponent):
        """Integrate predecessor positions and a fixed opponent's bit."""
        out = []
        n = 2 if two else 1
        # Positions are ordered as zero, total, first only, second only.
        masks = (0,3,1,2) if two else (0,1)
        for tag, (a,b) in enumerate(zip(self.tags,self.tags[1:])):
            for j,mask in enumerate(masks):
                k = mask.bit_count()
                if opponent < n:
                    bit = (mask >> opponent)&1
                    out.append((2*tag+bit,j,self.integral(k,n-k,a,b)))
                else:
                    for bit in (0,1):
                        w = self.integral(k+bit,n-k+1-bit,a,b)
                        out.append((2*tag+bit,j,w))
        den = lcm(*(a.denominator for _, _, a in out))
        data = [(tag,j,int(den*z)) for tag,j,z in out]
        check(sum(w for _,_,w in data) == den, "order probabilities")
        return data, den

    @lru_cache(maxsize=1024)
    def mesh(self, q):
        """An exact phase interpolation, as cost rows, reserve and denominator."""
        i = next(i for i in range(self.L) if q <= self.times[i+1])
        w = (q-self.times[i])/(self.times[i+1]-self.times[i])
        p, r = w.numerator, w.denominator
        def mix(a, b):
            return (r-p)*a+p*b
        f = [[mix(x, y) for x, y in zip(u, v)]
             for u, v in zip(self.cost[i], self.cost[i+1])]
        return f, mix(self.reserve[i], self.reserve[i+1]), r*DATA_UNIT

    def common_tables(self, qs):
        meshes = [self.mesh(q) for q in qs]
        unit = lcm(*(u for _, _, u in meshes))
        rows, reserve = [], []
        for f, a, den in meshes:
            z = unit//den
            rows.append([[z*x for x in row] for row in f])
            reserve.append(a*z)
        return rows, reserve, unit

    def supports(self, scores, constant, weights, den, interval):
        """Summarize as lower support lines in X and the upper mean bound."""
        N = self.N
        high = [0]*(N+1)
        low = [0]*(N+1)
        for y, (_, _, w) in zip(scores, weights):
            stack = []
            for i, z in enumerate(y):
                while len(stack) >= 2:
                    a, b = stack[-2:]
                    if (y[b]-y[a])*(i-b) < (z-y[b])*(b-a):
                        break
                    stack.pop()
                stack.append(i)
            floor_y = min(y)
            arg = y.index(floor_y)
            for a, b in zip(stack, stack[1:]):
                for i in range(a, b):
                    val = ((b-i)*y[a]+(i-a)*y[b])//(b-a)
                    if i < arg:
                        low[i] += w*(val-floor_y)
                        high[i] += w*floor_y
                    else:
                        high[i] += w*val
            high[N] += w*y[N]
        # Keep the common weight denominator. This preserves exact zero
        # when the upper mean bound and the product are both zero.
        h = [y+den*c for y, c in zip(high, constant)]
        d = low
        lo, hi = interval
        lower = chord(self.knots, d, COORD, hi, hi)
        check(lower[1] <= 0, 'upper mean support')
        return chord(self.knots, h, COORD, lo, hi), lower

    @lru_cache(maxsize=256)
    def transitions(self, T, D, two, mark):
        N = self.N
        positions = [0, D-T]
        if two:
            m = int(self.max_spend*D)
            positions.extend((m, D-T-m))
        result = []
        for x in positions:
            check(0 <= x <= D-T, "predecessor mass")
            coordinates = []
            for j in range(N+1):
                z = min(T*N, (x+T)*(N-j))
                left = x*j+min(T*j, x*(N-j))
                right = (D-x)*j+T*(N-j)-(1-mark)*z
                coordinates.append((left, right, mark*z))
            result.append((x, coordinates))
        return result

    def endpoints(self, label, start, end, ratio, two, mark, terminal=False):
        for opp in range(1 if terminal else 3 if two else 2):
            self.opponent_case(label, start, end, ratio, two, mark, terminal, opp)

    def opponent_case(self, label, start, end, ratio, two, mark, terminal, opp):
        N = self.N
        weights, den = self.arcs(two, opp)
        goal = self.goal if mark else Q(0)
        check(start <= end and ratio*end <= 1, label, 'range')
        G = goal.denominator

        @lru_cache(maxsize=128)
        def edge(t0, t1, q0, q1):
            # One phase-strip edge, with q affine in the spend parameter.
            ts = (t0, t1)
            bs = [ratio*t for t in ts]
            qs = (q0, q1)
            post = [min(q+t, self.times[-1]) if mark and not terminal else q
                    for q, t in zip(qs, ts)]
            table, reserve, U = self.common_tables([q0, q1, *post])
            D = lcm(t0.denominator, t1.denominator, self.max_spend.denominator)
            B = lcm(bs[0].denominator, bs[1].denominator)
            T = [int(t*D) for t in ts]
            b = [int(y*B) for y in bs]
            scale = D*N*U*B*G
            bounds = [means(q, N) for q in qs]
            ans = []
            for i in range(2):
                tr = self.transitions(T[i], D, two, mark)
                coeffs = []
                for k in range(3):
                    # Bernstein product of two affine functions.
                    pairs = [(a, k-a) for a in (0, 1) if 0 <= k-a <= 1]
                    div = len(pairs)*scale
                    # The reserve contributes an affine function of X.
                    const = []
                    for j in self.knots:
                        raw = 0
                        for a, c in pairs:
                            h = (reserve[i+2]-reserve[i])*j*D + mark*T[i]*reserve[a+2]*(N-j)
                            raw += ((B-b[c])*h - b[i]*reserve[a]*j*D)*G
                        const.append(SCALE*raw//div)
                    scores = []
                    for tag, index, _ in weights:
                        x, coords = tr[index]
                        old = table[i][tag]
                        future = table[i+2][tag]
                        row = []
                        for j, (left, right, z) in enumerate(coords):
                            raw = len(pairs)*U*(z*B*G-goal.numerator*b[i]*D*N)
                            for a, c in pairs:
                                g = table[a+2][tag]
                                # This is D times (P_i - I) g_a.
                                delta = blend(g,x,left)+blend(g,D-x,right)-D*g[j]
                                h = D*(future[j]-old[j])+delta
                                raw += N*G*(b[i]*table[a][tag][j]*D - (B-b[c])*h)
                                if mark and not terminal:
                                    # Old credit replacement by a rival drawn
                                    # proportionally to its endpoint spend.
                                    tilt = TILT.numerator*T[i]*(x-(D-T[i])*(tag%2))
                                    diff = table[a][tag|1][j]-table[a][tag&~1][j]
                                    raw += N*G*B*tilt*diff//(TILT.denominator*D)
                            row.append(SCALE*raw//div)
                        scores.append(row)
                    nominal = tuple(((2-k)*p+k*r)//2 for p, r in zip(*bounds))
                    coeffs.append(self.supports(scores, const, weights, den, nominal))
                ans.append(coeffs)
            return ans, bounds

        def region(t0, t1, left, right, depth):
            sides = [edge(t0, t1, *z) for z in (left, right)]
            # Degree (2,1) for the shifted score, increased by (1,1)
            # for moving means and (1,0) for endpoint interpolation.
            # The omitted binomial denominators are positive.
            vals = [[0]*3 for _ in range(5)]
            for side, (data, _) in enumerate(sides):
                for i in range(2):
                    for k, mult in enumerate((1,2,1)):
                        high, low = data[i][k]
                        for r, (_, bounds) in enumerate(sides):
                            for e, (l, u) in enumerate(bounds):
                                val = value(high, COORD, l if high[1]>=0 else u)
                                val += value(low, COORD, u)
                                vals[i+k+e][side+r] += mult*val
            if min(min(row) for row in vals) >= 0:
                return 1
            check(depth < DEPTH+4, label, t0, t1, left, right, vals)
            if left != right and (t0 == t1 or min(min(r[0],r[2]) for r in vals) >= 0):
                mid = tuple((x+y)/2 for x,y in zip(left,right))
                return (region(t0,t1,left,mid,depth+1)
                        +region(t0,t1,mid,right,depth+1))
            mid = (t0+t1)/2
            a, b = sum(left)/2, sum(right)/2
            return (region(t0,mid,(left[0],a),(right[0],b),depth+1)
                    +region(mid,t1,(a,left[1]),(b,right[1]),depth+1))

        count = 0
        cuts = {start,end}
        if mark and not terminal:
            cuts.update(x-y for x in self.times for y in self.times if start < x-y < end)
        if not mark:
            for k in range(1, N):
                v = Q(k, N)
                extra = [v]
                if two:
                    extra.extend((self.max_spend*(1-v)/v, (1-self.max_spend)*v))
                cuts.update(t for t in extra if start < t < end)

        def strips(t):
            if mark and not terminal:
                return sorted([*self.times, *(max(Q(0), q-t) for q in self.times)])
            return self.times

        ts = sorted(cuts) if start != end else [start, end]
        for t0,t1 in zip(ts,ts[1:]):
            zs = list(zip(strips(t0),strips(t1)))
            for left,right in zip(zs,zs[1:]):
                if left != right:
                    count += region(t0,t1,left,right,0)
        print(label, opp, count, flush=True)

    def run(self):
        M = self.max_spend
        self.endpoints("Terminal", M, M, 1/M, False, 1, True)
        self.endpoints("Single unmarked", Q(0), Q(1), LOW, False, 0)
        self.endpoints("Two unmarked", Q(0), 1-M, LOW, True, 0)
        self.endpoints("Single low", Q(0), Q(1), LOW, False, 1)
        for start, end, ratio, width, eta, reward in self.bands:
            if end > 1-M:
                self.endpoints("Single bridge", max(1-M,start), end, ratio, False, 1)
            if start < 1-M:
                self.endpoints("Two bridge", start, min(end,1-M), ratio, True, 1)
            self.unmarked(start, end, ratio, width, eta, reward)

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("table", nargs="?", type=Path,
                        default=Path(__file__).with_suffix(".txt"))
    parser.add_argument("--target", type=Q, default=Q(60001, 100000))
    args = parser.parse_args()
    cert = Certificate(args.table, args.target, BANDS)
    cert.run()
    print("Endpoint checks passed at", cert.goal)
