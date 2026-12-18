// Marked continuation test. All score bounds are computed with integers.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <map>
#include <numeric>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using I = long long;
using B = __int128_t;
// Spend coordinates have scale E. The phase has 10 more binary places
// for subdividing a strip. Scores and probabilities use D and W.
constexpr I E = 100000000, R = E * 1024, D = 1LL << 44, W = 1LL << 54;
constexpr int NB = 370, NN = 41, TT = 8, QQ = 20;
constexpr I M = 66000000, low = 49000000, gamma0 = 60001000;
int L, T, N;
I knots[QQ], cuts[TT + 1], cost[QQ][TT][NN], reserve0[QQ];

I prob[NB + 1][NB + 1][TT];
I up(B a, B b) {
    assert(a >= 0 && b > 0);
    return (a + b - 1) / b;
}
I down(I a, I b) { return a >= 0 ? a / b : -((-a + b - 1) / b); }
I mul(I a, I b) { return B(a) * b >> 44; }
I mulup(I a, I b) { return -mul(a, -b); }
I disp(I v) { return max(0LL, v); }
void init(istream &f) {
    f >> L >> T >> N;
    assert(L == 11 && T == 4 && N == 20);
    T *= 2;
    assert(0 < L && L < QQ && 0 < T && T <= TT && N > 1 && N < NN);
    for (int i = 0; i <= L; i++) {
        f >> knots[i];
        knots[i] *= R / 10000;
        if (i)
            assert(knots[i] > knots[i - 1]);
    }
    assert(!knots[0] && knots[L] <= 5 * R && binary_search(knots, knots + L + 1, R));
    for (int k = 0; k <= T / 2; k++) {
        f >> cuts[k];
        if (k)
            assert(cuts[k] > cuts[k - 1]);
    }
    assert(!cuts[0] && cuts[T / 2] == 10000);
    for (int i = 0; i <= L; i++) {
        f >> reserve0[i];
        assert(0 <= reserve0[i] && reserve0[i] <= 1000000000);
    }
    for (int i = 0; i <= L; i++)
        for (int k = 0; k < T; k++)
            for (int v = 0; v <= N; v++) {
                I &y = cost[i][k][v];
                f >> y;
                assert(y >= 0 && y <= 1000000000);
                if (v > 0) {
                    I dx = y - cost[i][k][v - 1];
                    assert(dx >= 0 && N * dx <= 1000000000);
                    if (v > 1)
                        assert(dx >= cost[i][k][v - 1] - cost[i][k][v - 2]);
                } else if (i == 0)
                    assert(!y);
            }
    assert(f);
    // Adjacent priority cuts. Both binomial tails are rounded down.
    for (int k = 0; k < T / 2; k++)
        for (int dir = 0; dir < 2; dir++) {
            I p = dir ? 10000 - cuts[k] : cuts[k + 1];
            I w[NB + 2] = {W};
            for (int i = 1; i <= NB + 1; i++) {
                for (int j = i; j >= 0; j--)
                    w[j] = (B(10000 - p) * w[j] + (j ? B(p) * w[j - 1] : 0)) / 10000;
                I s = 0;
                for (int j = i; j > 0; j--) {
                    s += w[j];
                    prob[i - 1][dir ? i - j : j - 1][k] += s;
                }
            }
        }
    for (int n = 0; n <= NB; n++)
        for (int j = 0; j <= n; j++)
            for (int k = 0; k < T / 2; k++)
                prob[n][j][k] = disp(prob[n][j][k] - W) / (n + 1);
}
constexpr int GG = 9;
constexpr I P = 1000000000000LL;
struct Box {
    I h, H, Hlo, l, m, U, V, al, be;
    I top() const { return min({M, h + U, H + V}); }
    I partial(I t, int j) const {
        return min({E - t, j * h + U - disp(t - h), j * H + V - disp(t - H)});
    }
    I p(I t) const {
        B b = B(t) * E * E + B(al) * (B(disp(t - h)) * E - l * t) +
              B(be) * (B(disp(t - Hlo)) * E - m * t);
        b = max(b, B(t) * low * E);
        assert(b * M <= B(t) * E * E * E);
        return up(b * P, B(E) * E * E);
    }
};
using Width = pair<I, I>;
struct Arc {
    I x, y;
    array<I, GG> wt;
    int tag;
};
struct Law {
    I lo, hi, K, p0, p1, rate, eta, tilt;
    I missing[GG];
    vector<Arc> arcs;
    int J;
    I pos(I a, I b, I t) const {
        assert((b - a) % (hi - lo) == 0);
        return a + (t - lo) * ((b - a) / (hi - lo));
    }
    // p(t) is the chord of two upper comparison prices. Return both
    // outward roundings of that chord in units of D.
    pair<I, I> price(I t) const {
        B num = (B(p0) * (hi - t) + B(p1) * (t - lo)) * D, den = B(P) * (hi - lo);
        return {I(num / den), up(num, den)};
    }
    void build(I a, I b, I unit, I pa, I pb, I fee, I c, vector<Width> r, int grid) {
        lo = a;
        hi = b;
        K = unit;
        p0 = pa;
        p1 = pb;
        rate = fee;
        tilt = c;
        assert(0 <= a && a < b && b <= M && 0 < K && K <= 6000000);
        assert(pa >= 0 && pb >= 0 && pa <= P && pb <= P && (!a ? !pa : true));
        assert(0 <= fee && fee <= E / 100 && 0 <= c && c <= 400);
        eta = (b <= 2000000 ? 15 : b <= 5000000 ? 20 : b <= 8000000 ? 30 : 0);
        for (I e : {2000000, 5000000, 8000000})
            assert(e <= a || b <= e);
        int n = r.size();
        assert(0 < n && n < NB);
        I ex = 0, ey = 0;
        for (auto [x, y] : r) {
            assert(0 <= x && x <= K * E && 0 <= y && y <= K * E);
            ex += x;
            ey += y;
        }
        assert(ex == K * (E - a) && ey == K * (E - b));
        // The first width is exceptional. All remaining widths
        // vary proportionally along this spend interval.
        auto [x0, y0] = r.front();
        ex -= x0;
        ey -= y0;
        map<Width, int> groups;
        for (int i = 1; i < n; i++) {
            auto [x, y] = r[i];
            assert(B(ex) * y == B(ey) * x);
            groups[r[i]]++;
        }
        vector<Width> w{{x0, y0}};
        vector<int> m{1}, step{1};
        int sz = 2;
        for (auto [v, k] : groups) {
            w.push_back(v);
            m.push_back(k);
            step.push_back(sz);
            assert(sz <= 3000000 / (k + 1));
            sz *= k + 1;
        }
        int g = m.size();
        J = g + 1;
        assert(J <= GG && grid >= 0 && grid <= 1000);
        assert((ex - ey) % (b - a) == 0);
        I common = gcd(gcd(ex, ey), (ex - ey) / (b - a));
        vector<I> knots0;
        if (grid && common > grid && sz > grid) {
            for (int i = 0; i <= grid; i++) {
                I p = B(2) * min(i, grid - i) * min(i, grid - i) * common / (grid * grid);
                I z = 2 * i <= grid ? p : common - p;
                if (knots0.empty() || z > knots0.back())
                    knots0.push_back(z);
            }
            assert(knots0.front() == 0 && knots0.back() == common);
        }
        using WT = array<array<I, GG>, TT>;
        map<Width, WT> byMass;
        vector<I> composition(sz);
        for (int index = 0; index < sz; index++) {
            int k[GG], j = 0;
            I x = 0, y = 0;
            for (int l = 0; l < g; l++) {
                j += k[l] = (index / step[l]) % (m[l] + 1);
                x += k[l] * w[l].first;
                y += k[l] * w[l].second;
            }
            // Conditional distribution of the first j positions of a
            // uniform permutation of the rivals. Count its last type.
            B sum = index ? 0 : W;
            for (int l = 0; l < g; l++)
                if (k[l])
                    sum += B(composition[index - step[l]]) * (m[l] - k[l] + 1) / (n - j + 1);
            assert(sum >= 0 && sum <= W);
            composition[index] = sum;
            WT weight{};
            for (int h = 0; h < T / 2; h++) {
                I u = prob[n][j][h] * sum / W;
                for (int l = 0; l < g; l++) {
                    weight[2 * h][l] = B(u) * (m[l] - k[l]) / m[l];
                    weight[2 * h + 1][l] = B(u) * k[l] / m[l];
                }
                weight[2 * h][g] = prob[n + 1][j][h] * sum / W * (n - j + 1) / (n + 1);
                weight[2 * h + 1][g] = prob[n + 1][j + 1][h] * sum / W * (j + 1) / (n + 1);
            }
            auto deposit = [&](I v, I u, I num, I den) {
                if (!num)
                    return;
                WT &z = byMass[{v, u}];
                for (int h = 0; h < T; h++)
                    for (int l = 0; l < J; l++)
                        z[h][l] += B(weight[h][l]) * num / den;
            };
            if (knots0.empty())
                deposit(x, y, 1, 1);
            else {
                I f = ex / common, d = ey / common;
                I v = f ? (x - x0 * k[0]) / f : (y - y0 * k[0]) / d;
                assert(v >= 0 && v <= common && x == x0 * k[0] + f * v && y == y0 * k[0] + d * v);
                auto it = upper_bound(knots0.begin() + 1, knots0.end() - 1, v);
                I l = it[-1], h = *it;
                deposit(x0 * k[0] + f * l, y0 * k[0] + d * l, h - v, h - l);
                deposit(x0 * k[0] + f * h, y0 * k[0] + d * h, v - l, h - l);
            }
        }
        fill(missing, missing + J, W);
        for (const auto &[pt, items] : byMass)
            for (int k = 0; k < T; k++) {
                const auto &v = items[k];
                if (*max_element(v.begin(), v.begin() + J) < 64)
                    continue;
                arcs.push_back({pt.first, pt.second, v, k});
                for (int l = 0; l < J; l++)
                    missing[l] -= v[l];
            }
        for (int l = 0; l < J; l++)
            assert(0 <= missing[l] && missing[l] <= 1000000000LL);
    }
};
struct Values {
    I f[TT][NN], a;
    void load(I q, bool post) {
        q = min(q, knots[L]);
        int j = 0;
        while (j + 1 < L && knots[j + 1] < q)
            j++;
        I r = knots[j + 1] - q, s = q - knots[j];
        assert(r >= 0 && s >= 0);
        auto ler = [&](I x, I y, bool above) {
            B b = (B(x) * r + B(y) * s) * D, e = B(r + s) * 1000000000;
            return I((b + (above ? e - 1 : 0)) / e);
        };
        for (int k = 0; k < T; k++)
            for (int i = 0; i <= N; i++)
                f[k][i] = ler(cost[j][k][i], cost[j + 1][k][i], post);
        a = ler(reserve0[j], reserve0[j + 1], !post);
    }
};
struct Branch {
    I w, r;
    int j;
    Branch(I mass, I index) : w(mass) {
        j = mass ? min(N - 1, (int)(index / mass)) : 0;
        r = index - mass * j;
        assert(0 <= r && r <= w);
    }
    B value(const I *f) const { return B(w - r) * f[j] + B(r) * f[j + 1]; }
};
// The minimum of the lower hull on [X,u] separates as h(X)+g(u).
// Accumulate both on the occupancy grid before taking supporting lines.
struct Spline {
    B h[NN][GG]{}, g[NN][GG]{};
    void add(const I *v, const I *wt, int J) {
        int j[NN], m = 0;
        I least = v[0];
        for (int k = 0; k <= N; k++) {
            least = min(least, v[k]);
            while (m >= 2) {
                int i = j[m - 2], p = j[m - 1];
                if ((v[p] - v[i]) * (k - p) < (v[k] - v[p]) * (p - i))
                    break;
                --m;
            }
            j[m++] = k;
        }
        for (int b = 1; b < m; b++) {
            int i = j[b - 1], e = j[b];
            I r = down(v[e] - v[i], e - i);
            for (int k = i; k < e; k++) {
                I val = v[i] + r * (k - i);
                if (r >= 0)
                    for (int l = 0; l < J; l++)
                        h[k][l] += B(wt[l]) * val;
                else
                    for (int l = 0; l < J; l++) {
                        h[k][l] += B(wt[l]) * least;
                        g[k][l] += B(wt[l]) * (val - least);
                    }
            }
        }
        for (int l = 0; l < J; l++)
            h[N][l] += B(wt[l]) * v[N];
    }
};
struct Dual {
    I a = 0, b = 0, c = 0; // a + b ell + c upper
    void support(I *v, I l, I u) {
        int m = min_element(v, v + N + 1) - v;
        if (m * D >= l * N && m * D <= u * N) {
            a += v[m];
            return;
        }
        bool right = m * D < l * N;
        I y = right ? l : u;
        // Find a supporting line of the lower convex envelope at y.
        int j[NN], len = 0;
        for (int k = 0; k <= N; k++) {
            while (len >= 2) {
                int i = j[len - 2], p = j[len - 1];
                if ((v[p] - v[i]) * (k - p) < (v[k] - v[p]) * (p - i))
                    break;
                len--;
            }
            j[len++] = k;
        }
        for (int h = 1; h < len; h++) {
            int i = j[h - 1], p = j[h];
            if (y * N > D * p || (right && v[p] < v[i]))
                continue;
            if (!right && v[p] > v[i])
                break;
            assert(D * i <= y * N);
            a += down(p * v[i] - i * v[p], p - i);
            I slope = down(N * (v[p] - v[i]), p - i);
            if (right)
                b += slope;
            else
                c += slope;
            return;
        }
        assert(false);
    }
    I value(I l, I u) const { return a + mul(b, l) + mul(c, u); }
};
struct Phase {
    I base, rate; // q=(base-rate*t)/R, t an integer in units of E
    I operator()(I t) const { return base - rate * t; }
};
struct Face {
    Dual z[4];
    I l[2], u[2];
};
using Faces = array<Face, GG>;
long long faces = 0, arcs = 0;
Faces evaluate(const Law &law, I a, I b, Phase phase) {
    Faces out{};
    Values F[2], G[2];
    I t[2] = {a, b}, pl[2], pu[2];
    for (int i = 0; i <= 1; i++) {
        tie(pl[i], pu[i]) = law.price(t[i]);
        I q = phase(t[i]);
        assert(0 <= q && q <= knots[L]);
        F[i].load(q, false);
        G[i].load(q + t[i] * 1024, true);
        I v = D;
        for (int j = 28; j > 0; j--)
            v = D + B(v) * q / (R * j);
        I l = D - up(B(D) * D, v), u = min(D, up(B(D) * q, R));
        for (int l0 = 0; l0 < law.J; l0++)
            out[l0].l[i] = l, out[l0].u[i] = u;
    }
    // Collect sums over i+j+k. The binomial coefficients are included.
    I r0[4]{}, r1[4]{};
    I goal = up(B(gamma0) * D, E);
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++)
            for (int k = 0; k < 2; k++) {
                I s = mul(D - pu[k], G[j].a);
                I tax = mulup(goal, pu[k]);
                I fee = up(B(law.rate) * D * t[i], B(E) * E);
                r0[i + j + k] += B(s) * t[i] / E - tax - fee;
                r1[i + j + k] += s - F[j].a - tax;
            }
    Spline arr[4]{};
    faces++;
    arcs += law.arcs.size();
    I total = E * law.K, den = 9 * total;
    for (const auto &entry : law.arcs) {
        int k = entry.tag;
        I x[2], angle[2], d[2];
        for (int i = 0; i < 2; i++) {
            x[i] = law.pos(entry.x, entry.y, t[i]);
            d[i] = t[i] * law.K;
            assert(0 <= x[i] && x[i] + d[i] <= total);
            I mass = (k & 1) ? total - x[i] - d[i] : x[i];
            // Flip the opponent bit under the pre-opponent mixture.
            angle[i] = B(law.tilt) * D * t[i] * mass / (B(100) * E * total);
            assert(angle[i] >= 0 && angle[i] <= D);
        }
        I val[4][NN];
        for (int v = 0; v <= N; v++) {
            I Z[2], P1[2][2], old[2][2];
            for (int i = 0; i < 2; i++) {
                I extra = 9 * min(x[i] * (N - v), d[i] * v);
                if (law.eta)
                    extra = min(extra, law.eta * x[i] * v);
                Z[i] = B(D) * (9 * d[i] * (N - v) + extra) / (den * N);
                Branch A(9 * x[i], 9 * x[i] * v + extra);
                Branch B0(9 * (total - x[i]), 9 * ((total - x[i]) * v + d[i] * (N - v)));
                for (int j = 0; j < 2; j++) {
                    const I *g = G[j].f[k];
                    P1[i][j] = up(A.value(g) + B0.value(g), den);
                    I raw = F[j].f[k][v], slope = F[j].f[k ^ 1][v] - raw;
                    old[i][j] = raw + mul(angle[i] + (slope < 0), slope);
                }
            }
            I cross = P1[0][1] + P1[1][0], sum = old[0][1] + old[1][0];
            val[0][v] = Z[0] + old[0][0] - mulup(D - pl[0], P1[0][0]);
            val[3][v] = Z[1] + old[1][1] - mulup(D - pl[1], P1[1][1]);
            val[1][v] = 2 * Z[0] + Z[1] + old[0][0] + sum - mulup(D - pl[1], P1[0][0]) -
                        mulup(D - pl[0], cross);
            val[2][v] = 2 * Z[1] + Z[0] + old[1][1] + sum - mulup(D - pl[0], P1[1][1]) -
                        mulup(D - pl[1], cross);
        }
        for (int i = (!a); i < 4; i++)
            arr[i].add(val[i], entry.wt.data(), law.J);
    }
    for (int k = (!a); k < 4; k++)
        for (int h = 0; h < law.J; h++) {
            Face &f = out[h];
            I hh[NN], gg[NN];
            for (int j = 0; j <= N; j++) {
                hh[j] = I((arr[k].h[j][h] - B(3 * D) * law.missing[h]) >> 54) +
                        down((N - j) * r0[k] + j * r1[k], N);
                gg[j] = I(arr[k].g[j][h] >> 54);
            }
            I l = ((3 - k) * f.l[0] + k * f.l[1]) / 3, u = ((3 - k) * f.u[0] + k * f.u[1]) / 3;
            f.z[k].support(hh, l, u);
            f.z[k].support(gg, u, u);
        }
    return out;
}
// A polynomial in spend interpolation (degree 4) and phase (degree 2).
bool facePass(const Face &x) {
    I c[5]{};
    for (int k = 0; k < 4; k++)
        for (int j = 0; j < 2; j++)
            c[k + j] += x.z[k].value(x.l[j], x.u[j]);
    return *min_element(c, c + 5) >= 0;
}
bool crossPass(const Face &x, const Face &y) {
    I c[5]{};
    for (int k = 0; k < 4; k++)
        for (int j = 0; j < 2; j++)
            c[k + j] += x.z[k].value(y.l[j], y.u[j]) + y.z[k].value(x.l[j], x.u[j]);
    return *min_element(c, c + 5) >= 0;
}
using Band = pair<Phase, Phase>;
int current;
bool verify(const Law &law, I a, I b, const vector<Band> &rows) {
    auto test = [&](Phase z) { return evaluate(law, a, b, z); };
    auto good = [&](auto &self, Phase l, Phase h, const Faces &x, const Faces &y,
                    int depth) -> bool {
        bool pass = true;
        for (int d = 0; d < law.J; d++) {
            if (!facePass(x[d]) || !facePass(y[d]))
                return false;
            if (!crossPass(x[d], y[d]))
                pass = false;
        }
        if (pass)
            return true;
        if (depth >= 10)
            return false;
        assert(!((l.base + h.base) % 2) && !((l.rate + h.rate) % 2));
        Phase m{(l.base + h.base) / 2, (l.rate + h.rate) / 2};
        Faces z = test(m);
        return self(self, l, m, x, z, depth + 1) && self(self, m, h, z, y, depth + 1);
    };
    vector<Band> bad;
    Phase prev{-1, 0};
    Faces last{};
    for (auto [l, h] : rows) {
        Faces x = (l.base == prev.base && l.rate == prev.rate) ? last : test(l);
        last = test(h);
        prev = h;
        if (!good(good, l, h, x, last, 0))
            bad.emplace_back(l, h);
    }
    if (bad.empty())
        return true;
    if (b - a <= 1) {
        auto [q, r] = bad[0];
        printf("FAIL row %d t=[%lld,%lld] q=[%.9f,%.9f]\n", current, a, b, double(q(a)) / R,
               double(r(a)) / R);
        fflush(stdout);
        return false;
    }
    I m = (a + b) / 2;
    return verify(law, a, m, bad) && verify(law, m, b, bad);
}
bool verifyLaw(const Law &law) {
    I a = law.lo, b = law.hi;
    vector<I> grid{a, b};
    for (int i = 0; i < L; i++)
        for (int j = i + 1; j <= L; j++) {
            I t = (knots[j] - knots[i]) / 1024;
            if (a < t && t < b)
                grid.push_back(t);
        }
    sort(grid.begin(), grid.end());
    for (int i = 1; i < (int)grid.size(); i++) {
        a = grid[i - 1];
        b = grid[i];
        if (a == b)
            continue;
        vector<Phase> phases;
        for (int j = 0; j <= L; j++) {
            phases.push_back({knots[j], 0});
            if (knots[j] >= 1024 * b)
                phases.push_back({knots[j], 1024});
        }
        sort(phases.begin(), phases.end(),
             [&](Phase l, Phase h) { return l(a) + l(b) < h(a) + h(b); });
        vector<Band> rows;
        for (int k = 1; k < (int)phases.size(); k++)
            rows.emplace_back(phases[k - 1], phases[k]);
        if (!verify(law, a, b, rows))
            return false;
    }
    return true;
}
bool checkBox(const Box &box, int grid) {
    auto [h, H, Hlo, l, m, U, V, al, be] = box;
    assert(h >= 300000 && h <= Hlo && Hlo <= H && H < E);
    assert(l >= 0 && l <= U && U <= E && m >= 0 && m <= V && V <= E);
    assert(al >= 0 && be >= 0 && al <= 3 * E && be <= 3 * E);
    vector<I> g{0, box.top()};
    auto add = [&](I v) {
        if (0 < v && v < box.top())
            g.push_back(v);
    };
    add(h);
    add(H);
    add(Hlo);
    add(2000000);
    add(5000000);
    add(8000000);
    for (I j = 1; j * h < E; j++) {
        add(E - j * h - U);
        add(E - j * H - V);
        add((j + 1) * h + U - j * H - V);
    }
    sort(g.begin(), g.end());
    g.erase(unique(g.begin(), g.end()), g.end());
    for (int i = 1; i < (int)g.size(); i++) {
        I a = g[i - 1], b = g[i], x = 0, y = 0;
        vector<Width> r(1);
        for (int j = 1; x != E - a || y != E - b; j++) {
            assert(j < NB);
            I s = box.partial(a, j), t = box.partial(b, j);
            I p = s - x, q = t - y;
            assert(p >= q && q >= 0);
            if (p != q) {
                assert(!r[0].first && p - q == b - a);
                r[0] = {p, q};
            } else if (p)
                r.push_back({p, q});
            x = s;
            y = t;
        }
        assert(r.front().first);
        Law law;
        law.build(a, b, 1, box.p(a), box.p(b), 0, 330, r, grid);
        if (!verifyLaw(law))
            return false;
    }
    return true;
}
// Counts are in units 1/32. The entry higher than the two
// thresholds, if any, is assigned to the very first rival.
struct Record {
    I h, j, i, k, a, b, pa, pb, fee, c;
    bool check(int grid, bool small) const {
        constexpr I n = 32;
        assert(0 < h && h <= n && 0 <= j && j <= 3);
        assert(i >= n && i <= n * 40 && i >= k && k >= (j < 3 ? n : 0) && k <= n * 12);
        assert(0 <= a && a < b && b <= M);
        I H = small ? 30 : 23;
        I K = 2829 * i + 7700 * k;
        if (j == 1)
            K += 529 * n;
        if (j == 2)
            K += 10529 * n;
        if (small)
            K = 3000 * i + 7000 * k + (j == 2 ? 10000 * n : 0);
        if (j == 3)
            K = H * i + (100 - H) * k;
        assert(K <= 6000000);
        auto scalar = [&](I t) {
            if (j == 3)
                return E - t;
            if (small)
                return 87 * E - (j == 2 ? 0 : 100) * t;
            return 95 * E - (j == 0 ? 123 : j == 1 ? 100 : 0) * t;
        };
        vector<Width> widths{{(E - a) * K, (E - b) * K}};
        for (I l = n; l < i; l += n) {
            I mult = H * min(n, disp(i - l)) + (100 - H) * min(n, disp(k - l));
            I x = mult * scalar(a), y = mult * scalar(b);
            widths[0].first -= x;
            widths[0].second -= y;
            widths.emplace_back(x, y);
        }
        Law law;
        law.build(a, b, K, pa, pb, fee, c, widths, grid);
        return verifyLaw(law);
    }
};
int main(int argc, char **argv) {
    assert(argc == 7);
    ifstream f(argv[1]), g(argv[2]);
    init(f);
    int lo = atoi(argv[3]), hi = atoi(argv[4]), grid = atoi(argv[5]), fail = 0, n = 0;
    bool small = string(argv[6]) == "small";
    bool bank = small || string(argv[6]) == "bank";
    assert(bank || string(argv[6]) == "box");
    Box b;
    Record r;
    while (g >> ws && g.peek() != EOF) {
        if (bank)
            g >> r.h >> r.j >> r.i >> r.k >> r.a >> r.b >> r.pa >> r.pb >> r.fee >> r.c;
        else
            g >> b.h >> b.H >> b.Hlo >> b.l >> b.m >> b.U >> b.V >> b.al >> b.be;
        assert(g);
        current = ++n;
        if (n < lo || n > hi)
            continue;
        fail += !(bank ? r.check(grid, small) : checkBox(b, grid));
        if (n == lo || n % (bank ? 250 : 10) == 0 || n == hi) {
            printf("row %d faces %lld arcs %lld failures %d\n", n, faces, arcs, fail);
            fflush(stdout);
        }
    }
    assert(1 <= lo && lo <= hi && hi <= n && g.eof());
    return fail ? 1 : 0;
}
