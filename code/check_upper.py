#!/usr/bin/env python3
# Copyright (c) Isak Paulo de Andrade Ruas. Upper bound (Section 3): exact checks of every step of the proof.
"""
Exact checks of the upper-bound proof (Section 3 of the paper; Theorem 1.1, upper half).
Stdlib only.  Exact integers (and Fractions for the restart identity); no floats decide anything.

Notation.  p prime (odd unless stated), N = p^a, d a unit mod p,
lam = d^{-1} mod N, e = min(v_p(m), a) >= 1, s = min(v_p(c), a), L = ord_N(d), L1 = ord_p(d),
w = v_p(d^{L1} - 1) capped at a, H = w + s, and
    P f(r) = f(lam r) + f(lam (m r + c)),      D = P^L - I,
    X_g f(r) = f(m r + g),   M_u f(r) = f(u r),   T(b) = ord_{p^b}(d)   (T(0) = 1),
    V_h = {f : f(r) depends only on r mod p^h},
    S_h f(r) = sum_{k<p} f(r + k p^{h-1}),    F_h = {g in V_h : S_h g = 0},
    Psi_l(t) = sum_{0 <= t_1 < ... < t_l < t} X_{d^{t_1} c} X_{d^{t_2} c} ... X_{d^{t_l} c},
    kJ = ceil(min(a, w + s) / e) = min(ceil(a/e), 1 + floor((w - 1 + s)/e)).

Checks (labels follow a longer write-up of the proof; see README for the map to the paper):
  L1.1  S_h V_h in V_{h-1};  S_h = p on V_{h-1};  p f - S_h f in F_h         (so V_h = V_{h-1} + F_h)
  L2.1  B = X_c M_lam;  M_lam X_g = X_{dg} M_lam;  P^n = (I+X_c)(I+X_{dc})...(I+X_{d^{n-1}c}) M_lam^n
  L2.3  P_z^L = sum_j z^j Psi_j(L) with P_z = A + z B  (Psi_j(L) computed independently by path measures)
  L3.1  X_g V_h in V_{h-e};  X_g F_h in F_{h-e}  (h > e)
  P3.2  trivial bound: D V_h in V_{h-e}  (also for c = 0 mod p^a)
  L4.1  LTE: v_p(x^n - 1) = v_p(x - 1) + v_p(n) for x = 1 mod p
  C4.2  T(b) = L1 p^{max(0, b-w)};  for b >= w+1 the p powers d^{i T(b-1)} are exactly 1 + k p^{b-1} mod p^b
  L5.1  fibre sweep: sum_{i<p} X_{d^{t0 + i T(b-1)} c} g = 0 for g in F_h, b = h - s >= w + 1  (+ negative control)
  L6.1  periodicity: Psi_l(t + T(h-s)) g = Psi_l(t) g for g in F_h when h - s - (l-1) e >= w + 1  (+ control)
  P6.2  Psi_j(L) F_h = 0 when h - s - (j-1) e >= w + 1
  T7.1a pure heights: D F_h in V_{rho(h)},  rho(h) = max(0, h - e (1 + ceil((h - w - s)^+ / e)))
  T7.1b level drop: D V_h in V_{max(min(h, w+s) - e, 0)}   (and whether the level is attained)
  T7.2  D^{kJ} f is constant, (P - 2I) D^{kJ} = 0;  (lower-bound consistency, not proved)
  L7.3  kJ = ceil(min(a, w+s)/e) = min(ceil(a/e), 1 + floor((w-1+s)/e))
  C7.4  per height: D^{kappa(h)} F_h in V_0,  kappa(h) = max(1, ceil(h/e) - ceil((h - w - s)^+ / e))
  C7.5  generalized 2-eigenspace of P = V_0  (exact rank certificate mod a prime)
  C8.1  restart identity Q^L = 2^{-L} I + (1 - 2^{-L}) 1 pi^T when min(a, w+s) <= e  (Fractions)
  C8.2  Collatz (p, d, m, c) = (3, 2, 3, 1): kJ = 1 and D V_a in V_0
  C8.4  arbitrary weights: (P_w - (w0+w1) I)(P_w^L - w0^L I)^{kJ} = 0
  T8.5  several contracting branches: bound under hypothesis (S); counterexamples when (S) fails
  R8.6  p = 2 with d = 1 mod 4 (proof applies);  d = 3 mod 4 control (naive w fails)
  X     cross-check with certify_results.json: k_exact <= kJ (in fact =) for every certified case, and the
        per-height chain index k_v <= kappa(a - v) for every certified chain (in fact = whenever a - v > e)

Usage:  python3 check_upper.py [--quick]
"""
import sys
import os
import json
import random
from fractions import Fraction

QUICK = '--quick' in sys.argv
FAILS = []
COUNTS = {}


def record(name, ok, detail=""):
    c = COUNTS.setdefault(name, [0, 0])
    c[0] += 1
    if ok:
        c[1] += 1
    else:
        FAILS.append((name, detail))


# ----------------------------------------------------------------------------- arithmetic
def vp(x, p, cap=10 ** 9):
    """p-adic valuation of the integer x, capped at cap (x = 0 gives cap)."""
    if x == 0:
        return cap
    v = 0
    while x % p == 0 and v < cap:
        x //= p
        v += 1
    return v


def divisors(n):
    small, large = [], []
    i = 1
    while i * i <= n:
        if n % i == 0:
            small.append(i)
            if i * i != n:
                large.append(n // i)
        i += 1
    return small + large[::-1]


def order_mod(d, n, phi):
    """Multiplicative order of d mod n, where phi is a multiple of it (exact, by divisors)."""
    if n == 1:
        return 1
    for t in divisors(phi):
        if pow(d, t, n) == 1:
            return t
    raise ValueError("not a unit")


def T_of(d, p, b):
    """T(b) = ord_{p^b}(d), T(0) = 1."""
    if b == 0:
        return 1
    return order_mod(d, p ** b, p ** (b - 1) * (p - 1))


def kJ(a, e, w, s):
    return -(-min(a, w + s) // e)


def k_formula(a, e, w, s):
    return min(-(-a // e), 1 + (w - 1 + s) // e)


# ----------------------------------------------------------------------------- the chain
class Chain:
    def __init__(self, p, a, d, m, c):
        self.p, self.a, self.d, self.m, self.c = p, a, d, m, c
        N = p ** a
        self.N = N
        self.lam = pow(d, -1, N)
        self.L = T_of(d, p, a)
        self.L1 = T_of(d, p, 1)
        self.w = vp((pow(d, self.L1, N) - 1) % N, p, a)          # min(w, a)
        self.e = vp(m % N, p, a)
        self.s = vp(c % N, p, a)
        self.H = self.w + self.s
        self.kJ = kJ(a, self.e, self.w, self.s)
        self.sig = [self.lam * r % N for r in range(N)]
        self.tau = [self.lam * (m * r + c) % N for r in range(N)]
        self.T = [T_of(d, p, b) for b in range(a + 1)]

    def P(self, f, w0=1, w1=1):
        if (w0, w1) == (1, 1):
            return [f[i] + f[j] for i, j in zip(self.sig, self.tau)]
        return [w0 * f[i] + w1 * f[j] for i, j in zip(self.sig, self.tau)]

    def A(self, f):
        return [f[i] for i in self.sig]

    def B(self, f):
        return [f[j] for j in self.tau]

    def X(self, g, f):
        N, m = self.N, self.m
        return [f[(m * r + g) % N] for r in range(N)]

    def M(self, u, f):
        N = self.N
        return [f[u * r % N] for r in range(N)]

    def Ppow(self, f, n, w0=1, w1=1):
        for _ in range(n):
            f = self.P(f, w0, w1)
        return f

    def D(self, f, w0=1, w1=1):
        g = self.Ppow(f, self.L, w0, w1)
        c0 = w0 ** self.L
        return [x - c0 * y for x, y in zip(g, f)]

    def nu(self, h):
        return max(min(h, self.H) - self.e, 0)

    def tag(self):
        return "p=%d a=%d d=%d m=%d c=%d" % (self.p, self.a, self.d, self.m, self.c)


# ----------------------------------------------------------------------------- levels
def in_V(f, p, h):
    M = p ** h
    return all(f[r] == f[r % M] for r in range(len(f)))


def level(f, p, a):
    for h in range(a + 1):
        if in_V(f, p, h):
            return h
    return a


def S_op(f, p, h):
    N = len(f)
    q = p ** (h - 1)
    return [sum(f[(r + k * q) % N] for k in range(p)) for r in range(N)]


def in_F(f, p, h):
    return in_V(f, p, h) and not any(S_op(f, p, h))


def basis_V(p, a, h):
    N, M = p ** a, p ** h
    return [[1 if r % M == x else 0 for r in range(N)] for x in range(M)]


def basis_F(p, a, h):
    """delta_x - delta_{x + p^{h-1}} (level-h indicators), x = y + k p^{h-1}, k < p - 1: a basis of F_h."""
    N, M, q = p ** a, p ** h, p ** (h - 1)
    out = []
    for y in range(q):
        for k in range(p - 1):
            x = y + k * q
            out.append([(1 if r % M == x else 0) - (1 if r % M == x + q else 0) for r in range(N)])
    return out


def rand_V(p, a, h, R, lo=-9, hi=9):
    M = p ** h
    vals = [R.randint(lo, hi) for _ in range(M)]
    return [vals[r % M] for r in range(p ** a)]


def rand_F(p, a, h, R):
    f = rand_V(p, a, h, R)
    Sf = S_op(f, p, h)
    return [p * x - y for x, y in zip(f, Sf)]


# ----------------------------------------------------------------------------- path measures
def path_measures(ch, lmax, tmax):
    """hist[t][l] = counting measure (list over Z/N) of beta = sum_{i=1}^{l} m^{l-i} c d^{t_i}
    over 0 <= t_1 < ... < t_l < t.  Then (Psi_l(t) g)(r) = sum_y hist[t][l][y] g(m^l r + y)."""
    N, m, c, d = ch.N, ch.m, ch.c, ch.d
    cur = [[0] * N for _ in range(lmax + 1)]
    cur[0][0] = 1
    hist = [[row[:] for row in cur]]
    mi = [m * y % N for y in range(N)]
    dt = 1
    for _ in range(tmax):
        sh = c * dt % N
        nxt = [row[:] for row in cur]
        for l in range(1, lmax + 1):
            prev, row = cur[l - 1], nxt[l]
            for y in range(N):
                v = prev[y]
                if v:
                    row[(mi[y] + sh) % N] += v
        cur = nxt
        hist.append([row[:] for row in cur])
        dt = dt * d % N
    return hist


def apply_measure(ch, meas, l, g):
    N, ml = ch.N, pow(ch.m, l, ch.N)
    nz = [(y, v) for y, v in enumerate(meas) if v]
    return [sum(v * g[(ml * r + y) % N] for y, v in nz) for r in range(N)]


def push(meas, M):
    out = [0] * M
    for y, v in enumerate(meas):
        if v:
            out[y % M] += v
    return out


def fiber_constant(vec, p, h):
    """vec on Z/p^h is constant on the level-h fibres z + k p^{h-1}."""
    q = p ** (h - 1)
    return all(vec[z] == vec[z % q] for z in range(len(vec)))


def Pz_graded(ch, t, g, lmax):
    """[z^l] P_z^t M_d^t g for l <= lmax, P_z = A + z B; equals Psi_l(t) g by the product formula."""
    N = ch.N
    dt = pow(ch.d, t, N)
    vec = [[g[dt * r % N] for r in range(N)]] + [[0] * N for _ in range(lmax)]
    for _ in range(t):
        new = [ch.A(vec[0])]
        for l in range(1, lmax + 1):
            a_ = ch.A(vec[l])
            b_ = ch.B(vec[l - 1])
            new.append([x + y for x, y in zip(a_, b_)])
        vec = new
    return vec


# ============================================================================= checks
def check_L11(ch, R):
    p, a = ch.p, ch.a
    for h in range(1, a + 1):
        for _ in range(3):
            f = rand_V(p, a, h, R)
            Sf = S_op(f, p, h)
            record("L1.1 S_h V_h in V_{h-1}", in_V(Sf, p, h - 1), ch.tag())
            g = [p * x - y for x, y in zip(f, Sf)]
            record("L1.1 p f - S_h f in F_h", in_F(g, p, h), ch.tag())
            f0 = rand_V(p, a, h - 1, R)
            record("L1.1 S_h = p on V_{h-1}", S_op(f0, p, h) == [p * x for x in f0], ch.tag())
        record("L1.1 basis_F(h) in F_h", all(in_F(g, p, h) for g in basis_F(p, a, h)), ch.tag())


def check_L21(ch, R, nmax):
    N, d, c, lam = ch.N, ch.d, ch.c, ch.lam
    f = [R.randint(-50, 50) for _ in range(N)]
    record("L2.1a B = X_c M_lam", ch.B(f) == ch.X(c, ch.M(lam, f)), ch.tag())
    for _ in range(3):
        gam = R.randrange(N)
        record("L2.1b M_lam X_g = X_dg M_lam", ch.M(lam, ch.X(gam, f)) == ch.X(d * gam % N, ch.M(lam, f)), ch.tag())
    Pf = f
    ns = set(range(0, min(ch.L, nmax) + 1)) | {ch.L}
    for n in range(0, ch.L + 1):
        if n > 0:
            Pf = ch.P(Pf)
        if n not in ns:
            continue
        g = ch.M(pow(lam, n, N), f)                     # M_lam^n f
        for t in range(n - 1, -1, -1):                  # rightmost factor acts first
            Xg = ch.X(pow(d, t, N) * c % N, g)
            g = [x + y for x, y in zip(g, Xg)]
        record("L2.1c P^n = prod(I + X_{d^t c}) M_lam^n", g == Pf, ch.tag() + " n=%d" % n)
        if n == ch.L:
            record("L2.1d P^L = prod_{t<L}(I + X_{d^t c})", ch.M(pow(lam, n, N), f) == f, ch.tag())


def check_L23(ch, R, hist, lmax):
    """P_z^L = sum_{j<=L} z^j Psi_j(L).  For N <= 27 all degrees are kept and summed against P^L;
    for every case the degrees l <= lmax are compared with the independent path-measure formula."""
    N, L = ch.N, ch.L
    g = [R.randint(-20, 20) for _ in range(N)]
    full = (N <= 27)
    vec = Pz_graded(ch, L, g, max(L, lmax) if full else lmax)
    if full:
        PLg = ch.Ppow(g, L)
        record("L2.3b sum_j [z^j] P_z^L g = P^L g (all degrees)", [sum(col) for col in zip(*vec)] == PLg, ch.tag())
    record("L2.3 [z^0] P_z^L g = g", vec[0] == g, ch.tag())
    for l in range(1, lmax + 1):
        record("L2.3 [z^l] P_z^L g = Psi_l(L) g (path measures)",
               vec[l] == apply_measure(ch, hist[L][l], l, g), ch.tag() + " l=%d" % l)


def check_L31(ch, R):
    p, a, e, N = ch.p, ch.a, ch.e, ch.N
    gams = [ch.c % N, 0, R.randrange(N), R.randrange(N)]
    for h in range(0, a + 1):
        for _ in range(2):
            f = rand_V(p, a, h, R)
            for gam in gams:
                record("L3.1a X_g V_h in V_{h-e}", in_V(ch.X(gam, f), p, max(h - e, 0)), ch.tag())
        if 1 <= h and h > e:
            for _ in range(2):
                g = rand_F(p, a, h, R)
                for gam in gams:
                    record("L3.1b X_g F_h in F_{h-e}", in_F(ch.X(gam, g), p, h - e), ch.tag())


def check_LTE():
    # L4.1: v_p(x^n - 1) = v_p(x - 1) + v_p(n) for x = 1 mod p, p odd
    R = random.Random(41)
    for p in (3, 5, 7, 11, 13):
        for _ in range(300):
            x = 1 + p * R.randint(1, 10 ** 6)
            n = R.randint(1, 3000)
            record("L4.1 LTE", vp(pow(x, n) - 1, p) == vp(x - 1, p) + vp(n, p), "p=%d x=%d n=%d" % (p, x, n))
    # C4.2 over all units d mod p^B (exact orders by divisors, independent of LTE)
    for p, B in ((3, 7), (5, 5), (7, 4), (11, 3), (13, 3)):
        Q = p ** B
        units = [d for d in range(1, Q) if d % p] if not QUICK else [d for d in range(1, min(Q, 400)) if d % p]
        for d in units:
            L1 = T_of(d, p, 1)
            w = vp((pow(d, L1, Q) - 1) % Q, p, B)          # min(w, B)
            Ts = [T_of(d, p, b) for b in range(B + 1)]
            ok = all(Ts[b] == L1 * p ** max(0, b - w) for b in range(1, B + 1))
            record("C4.2 T(b) = L1 p^{max(0,b-w)}", ok, "p=%d d=%d" % (p, d))
            for b in range(2, B + 1):
                pw = sorted(pow(d, i * Ts[b - 1], p ** b) for i in range(p))
                full = sorted((1 + k * p ** (b - 1)) % p ** b for k in range(p))
                if b >= w + 1:
                    record("C4.2(iii) d^{iT(b-1)} sweeps the fibre of 1 (b >= w+1)", pw == full, "p=%d d=%d b=%d" % (p, d, b))
                else:
                    record("C4.2 control: no sweep for b <= w", pw == [1] * p, "p=%d d=%d b=%d" % (p, d, b))
    # Wieferich-type and large primes
    for p, d in ((1093, 2), (3511, 2), (1093, 3), (3511, 3), (11, 3), (5, 7), (7, 18), (3, 80)):
        B = 3 if p > 100 else 6
        L1 = T_of(d, p, 1)
        w = vp(pow(d, L1) - 1, p)
        Ts = [T_of(d, p, b) for b in range(B + 1)]
        record("C4.2 T(b) = L1 p^{max(0,b-w)} (named cases)",
               all(Ts[b] == L1 * p ** max(0, b - w) for b in range(1, B + 1)), "p=%d d=%d" % (p, d))


def check_L51(ch, R, hist_unused=None):
    p, a, s, w, N, c, d = ch.p, ch.a, ch.s, ch.w, ch.N, ch.c, ch.d
    t0s = list(range(ch.L)) if ch.L <= 60 else sorted(set(list(range(20)) + [R.randrange(ch.L) for _ in range(20)]))
    for h in range(1, a + 1):
        b = h - s
        if b < 1:
            continue
        tau0 = ch.T[b - 1]
        gs = [rand_F(p, a, h, R) for _ in range(2)]
        for t0 in t0s:
            shifts = [pow(d, t0 + i * tau0, N) * c % N for i in range(p)]
            # multiset criterion: the p shifts form a full level-h fibre
            red = sorted(x % p ** h for x in shifts)
            fib = sorted((shifts[0] + k * p ** (h - 1)) % p ** h for k in range(p))
            sweeps = (red == fib)
            if b >= w + 1:
                record("L5.1 shifts form a full level-h fibre", sweeps, ch.tag() + " h=%d t0=%d" % (h, t0))
                for g in gs:
                    tot = [0] * N
                    for gam in shifts:
                        tot = [x + y for x, y in zip(tot, ch.X(gam, g))]
                    record("L5.1 fibre sweep sum = 0", not any(tot), ch.tag() + " h=%d t0=%d" % (h, t0))
            else:
                record("L5.1 control: no sweep when b = h - s <= w", not sweeps, ch.tag() + " h=%d t0=%d" % (h, t0))


def check_L61_P62(ch, R, hist, lmax, direct=False):
    p, a, s, w, e, L = ch.p, ch.a, ch.s, ch.w, ch.e, ch.L
    ctrl_fail = ctrl_tot = 0
    for h in range(1, a + 1):
        if h - s < 1:
            continue
        Tp = ch.T[h - s]
        for l in range(1, lmax + 1):
            star = (h - s - (l - 1) * e >= w + 1)
            boundary = (h - s - (l - 1) * e == w) and h - s - (l - 1) * e >= 1
            if not (star or boundary):
                continue
            ts = range(0, L + 1) if L <= 200 else sorted(set(list(range(60)) + [R.randrange(L + 1) for _ in range(60)]))
            allper = True
            for t in ts:
                nu = [x - y for x, y in zip(hist[t + Tp][l], hist[t][l])]
                per = fiber_constant(push(nu, p ** h), p, h)
                if star:
                    record("L6.1 Psi_l(t+T(h-s)) = Psi_l(t) on F_h  [measure criterion]", per,
                           ch.tag() + " h=%d l=%d t=%d" % (h, l, t))
                allper &= per
            if boundary:
                ctrl_tot += 1
                ctrl_fail += (not allper)
            # P6.2 at t = L
            van = fiber_constant(push(hist[L][l], p ** h), p, h)
            if star:
                record("P6.2 Psi_j(L) F_h = 0  [measure criterion]", van, ch.tag() + " h=%d j=%d" % (h, l))
            if direct and star:
                for _ in range(2):
                    g = rand_F(p, a, h, R)
                    for t in sorted(set([0, 1, L // 3, L - 1])):
                        v1 = Pz_graded(ch, t, g, l)[l]
                        v2 = Pz_graded(ch, t + Tp, g, l)[l]
                        record("L6.1 Psi_l(t+T(h-s)) g = Psi_l(t) g  [direct, via P_z]", v1 == v2,
                               ch.tag() + " h=%d l=%d t=%d" % (h, l, t))
                    vL = Pz_graded(ch, L, g, l)[l]
                    record("P6.2 Psi_j(L) g = 0  [direct, via P_z]", not any(vL), ch.tag() + " h=%d j=%d" % (h, l))
    return ctrl_fail, ctrl_tot


def rho(h, e, H):
    """Theorem 7.1(a): D F_h in V_{rho(h)},  rho(h) = max(0, h - e (1 + ceil((h - H)^+ / e)))."""
    return max(0, h - e * (1 + (-(-max(0, h - H) // e))))


def kappa(h, e, H):
    """Corollary 7.4: D^{kappa(h)} F_h in V_0,  kappa(h) = max(1, ceil(h/e) - ceil((h - H)^+ / e))."""
    return max(1, -(-h // e) - (-(-max(0, h - H) // e)))


def check_T7(ch, R, full_basis):
    p, a, e, H = ch.p, ch.a, ch.e, ch.H
    attained = True
    for h in range(0, a + 1):
        fs = basis_V(p, a, h) if full_basis else [rand_V(p, a, h, R) for _ in range(3)]
        mx = 0
        for f in fs:
            lv = level(ch.D(f), p, a)
            mx = max(mx, lv)
        record("P3.2 trivial bound D V_h in V_{h-e}", mx <= max(h - e, 0), ch.tag() + " h=%d" % h)
        record("T7.1b level drop D V_h in V_{max(min(h,w+s)-e,0)}", mx <= ch.nu(h), ch.tag() + " h=%d lvl=%d nu=%d" % (h, mx, ch.nu(h)))
        if mx != ch.nu(h):
            attained = False
        if h >= 1:
            gs = basis_F(p, a, h) if full_basis else [rand_F(p, a, h, R) for _ in range(3)]
            mxF = 0
            okk = True
            for g in gs:
                Dg = ch.D(g)
                mxF = max(mxF, level(Dg, p, a))
                x = Dg
                for _ in range(kappa(h, e, H) - 1):
                    x = ch.D(x)
                okk &= in_V(x, p, 0)
            record("T7.1a pure height: D F_h in V_{rho(h)}", mxF <= rho(h, e, H), ch.tag() + " h=%d" % h)
            record("C7.4 per-height: D^{kappa(h)} F_h in V_0", okk, ch.tag() + " h=%d" % h)
            COUNTS.setdefault("_rho_attained", [0, 0])
            COUNTS["_rho_attained"][0] += 1
            COUNTS["_rho_attained"][1] += (mxF == rho(h, e, H))
    return attained


def check_T72(ch, R, full_basis):
    N, k = ch.N, ch.kJ
    fs = [[1 if r == x else 0 for r in range(N)] for x in range(N)] if full_basis else \
        [[R.randint(-30, 30) for _ in range(N)] for _ in range(4)]
    sharp_witness = False
    for f in fs:
        g = f
        prev = None
        for _ in range(k):
            prev = g
            g = ch.D(g)
        record("T7.2 D^{kJ} f is constant", in_V(g, ch.p, 0), ch.tag())
        Pg = ch.P(g)
        record("T7.2 (P - 2I) D^{kJ} f = 0", all(x == 2 * y for x, y in zip(Pg, g)), ch.tag())
        Pp = ch.P(prev)
        if any(x != 2 * y for x, y in zip(Pp, prev)):
            sharp_witness = True
    return sharp_witness


def check_kJ_identity():
    for a in range(1, 16):
        for e in range(1, a + 1):
            for w in list(range(1, 20)) + [10 ** 6]:
                for s in range(0, a + 1):
                    record("L7.3 kJ = min(ceil(a/e), 1+floor((w-1+s)/e))", kJ(a, e, w, s) == k_formula(a, e, w, s),
                           "a=%d e=%d w=%d s=%d" % (a, e, w, s))


def check_restart(ch):
    """C8.1: when min(a, w+s) <= e, P^L f - f = kappa(f) 1, pi = kappa/(2^L - 1) is stationary, and the
    restart identity holds exactly (Fractions)."""
    N, L = ch.N, ch.L
    kap = []
    for x in range(N):
        f = [1 if r == x else 0 for r in range(N)]
        g = ch.D(f)
        if not in_V(g, ch.p, 0):
            record("C8.1 restart: D f constant", False, ch.tag())
            return
        kap.append(g[0])
    record("C8.1 restart: D f constant", True, ch.tag())
    den = 2 ** L - 1
    pi = [Fraction(k, den) for k in kap]
    record("C8.1 pi sums to 1", sum(pi) == 1, ch.tag())
    # pi^T P = 2 pi^T  <=>  sum_r pi(r) [f(sig r) + f(tau r)] = 2 pi(f) for all f
    piP = [Fraction(0)] * N
    for r in range(N):
        piP[ch.sig[r]] += pi[r]
        piP[ch.tau[r]] += pi[r]
    record("C8.1 pi^T P = 2 pi^T", all(x == 2 * y for x, y in zip(piP, pi)), ch.tag())
    # Q^L = 2^{-L} I + (1 - 2^{-L}) 1 pi^T on a random f
    R = random.Random(N * 7 + L)
    f = [Fraction(R.randint(-9, 9)) for _ in range(N)]
    QLf = f
    for _ in range(L):
        QLf = [(QLf[i] + QLf[j]) / 2 for i, j in zip(ch.sig, ch.tau)]
    pf = sum(x * y for x, y in zip(pi, f))
    rhs = [Fraction(1, 2 ** L) * x + (1 - Fraction(1, 2 ** L)) * pf for x in f]
    record("C8.1 Q^L = 2^{-L} I + (1-2^{-L}) 1 pi^T", QLf == rhs, ch.tag())


def check_weights(ch, R):
    N, k, L = ch.N, ch.kJ, ch.L
    for (w0, w1) in ((1, 2), (3, 5), (2, -1), (0, 1), (-2, 3), (5, 0)):
        W = w0 + w1
        fs = [[1 if r == x else 0 for r in range(N)] for x in range(N)] if N <= 27 else \
            [[R.randint(-9, 9) for _ in range(N)] for _ in range(3)]
        ok = True
        for f in fs:
            g = f
            for _ in range(k):
                g = ch.D(g, w0, w1)
            ok &= in_V(g, ch.p, 0)
            Pg = ch.P(g, w0, w1)
            ok &= all(x == W * y for x, y in zip(Pg, g))
        record("C8.4 weights: (P_w - W)(P_w^L - w0^L)^{kJ} = 0", ok, ch.tag() + " w=(%d,%d)" % (w0, w1))


# ----------------------------------------------------------------------------- multi-branch
def multi_index(p, a, d, w0, branches, kmax=10):
    """Exact least k >= 1 with (P - W)(P^L - w0^L)^k = 0, full basis.  branches = [(wi, mi, ci)]."""
    N = p ** a
    lam = pow(d, -1, N)
    L = T_of(d, p, a)
    W = w0 + sum(b[0] for b in branches)
    s0 = [lam * r % N for r in range(N)]
    sb = [[lam * (mi * r + ci) % N for r in range(N)] for (_, mi, ci) in branches]
    wb = [b[0] for b in branches]

    def P(f):
        out = [w0 * f[s0[r]] for r in range(N)]
        for wi, si in zip(wb, sb):
            out = [o + wi * f[si[r]] for r, o in enumerate(out)]
        return out
    best = 0
    for x in range(N):
        f = [1 if r == x else 0 for r in range(N)]
        g = P(f)
        g = [u - W * v for u, v in zip(g, f)]
        k = 0
        while any(g):
            h = g
            for _ in range(L):
                h = P(h)
            g = [u - w0 ** L * v for u, v in zip(h, g)]
            k += 1
            if k > kmax:
                return None
        best = max(best, k)
    return max(best, 1)


def multi_bound(p, a, d, branches):
    """least k with nu^k(a) = 0, nu(h) = max(0, max_i(min(h, w + s_i) - e_i)); and hypothesis (S)."""
    N = p ** a
    L1 = T_of(d, p, 1)
    w = vp((pow(d, L1, N) - 1) % N, p, a)
    es = [vp(mi % N, p, a) for (_, mi, _) in branches]
    ss = [vp(ci % N, p, a) for (_, _, ci) in branches]
    S = all(si < ei + sj for si, ei in zip(ss, es) for sj in ss)

    def nu(h):
        return max(0, max(min(h, w + si) - ei for si, ei in zip(ss, es)))
    h, k = a, 0
    while True:
        h = nu(h)
        k += 1
        if h == 0:
            break
    return k, S, w, es, ss


def check_multi(R):
    # random multi-branch maps with mixed (e_i, s_i); the bound is a theorem only under (S)
    held = tot = 0
    viol_tot = viol_exceed = 0
    for it in range(240 if not QUICK else 40):
        p, a = R.choice([(3, 2), (3, 3), (3, 3), (5, 2), (7, 2), (3, 4)] if it % 8 == 0 else
                        [(3, 2), (3, 3), (3, 3), (5, 2), (7, 2)])
        N = p ** a
        d = R.choice([x for x in range(2, 3 * p * p) if x % p])
        nb = R.choice([2, 3])
        branches = []
        for _ in range(nb):
            ei = R.choice([1, 1, 2])
            si = R.choice([0, 0, 1, 2]) if a > 2 else R.choice([0, 0, 1])
            mi = p ** ei * R.choice([u for u in range(1, 2 * p) if u % p]) % N
            ci = p ** si * R.choice([u for u in range(1, 3 * p) if u % p]) % N
            branches.append((R.choice([1, 1, 2, 3]), mi, ci))
        if all(ci % N == 0 for (_, _, ci) in branches):
            continue
        kb, S, w, es, ss = multi_bound(p, a, d, branches)
        k = multi_index(p, a, d, R.choice([1, 2]), branches)
        if S:
            tot += 1
            ok = (k is not None and k <= kb)
            held += ok
            record("T8.5 multi-branch bound under (S)", ok, "p=%d a=%d d=%d br=%s k=%s bound=%d" % (p, a, d, branches, k, kb))
        else:
            viol_tot += 1
            viol_exceed += (k is None or k > kb)
    # the counterexample from prop1/multi_branch.py: (S) fails and the nu-bound is exceeded
    p, a, d = 3, 4, 4
    br = [(1, 6, 3), (1, 3, 1)]
    kb, S, w, es, ss = multi_bound(p, a, d, br)
    k = multi_index(p, a, d, 1, br)
    record("T8.5 counterexample: (S) fails and index > nu-bound", (not S) and k == 3 and kb == 2,
           "k=%s bound=%d S=%s" % (k, kb, S))
    br = [(1, 3, 3), (1, 3, 2)]
    kb, S, w, es, ss = multi_bound(p, a, d, br)
    k = multi_index(p, a, d, 1, br)
    record("T8.5 counterexample: (S) fails and index > nu-bound", (not S) and k == 3 and kb == 2,
           "k=%s bound=%d S=%s" % (k, kb, S))
    # Example 6.2: d=10, m=3 mod 27, Collatz-type vs random unit shifts ((S) holds, bound 2)
    ct = [7, 4, 1, 8, 5, 2, 19, 16, 13]
    rn = [19, 7, 2, 11, 11, 13, 4, 16, 11]
    kb1, S1, _, _, _ = multi_bound(3, 3, 10, [(1, 3, cc) for cc in ct])
    k1 = multi_index(3, 3, 10, 1, [(1, 3, cc) for cc in ct])
    k2 = multi_index(3, 3, 10, 1, [(1, 3, cc) for cc in rn])
    record("T8.5 d=10 m=3 mod 27: k=1 (Collatz shifts), k=2 (random) <= bound 2",
           S1 and kb1 == 2 and k1 == 1 and k2 == 2, "k1=%s k2=%s bound=%d" % (k1, k2, kb1))
    return held, tot, viol_exceed, viol_tot


def check_p2():
    out = []
    for (a, d, m, c) in [(4, 5, 2, 1), (5, 5, 2, 1), (5, 9, 2, 1), (5, 5, 4, 1), (5, 5, 2, 2), (5, 17, 2, 1),
                         (5, 13, 6, 3), (4, 9, 4, 2), (5, 21, 2, 4)]:
        p = 2
        N = p ** a
        w = vp((d - 1) % N, 2, a)
        e = vp(m % N, 2, a)
        s = vp(c % N, 2, a)
        k = multi_index(2, a, d, 1, [(1, m, c)])
        record("R8.6 p=2, d=1 mod 4: index <= kJ", k is not None and k <= kJ(a, e, w, s), "a=%d d=%d m=%d c=%d" % (a, d, m, c))
        out.append((a, d, m, c, k, kJ(a, e, w, s)))
    ctrl = []
    for (a, d, m, c) in [(4, 3, 2, 1), (5, 7, 2, 1)]:
        N = 2 ** a
        k = multi_index(2, a, d, 1, [(1, m, c)])
        ctrl.append((a, d, m, c, k, kJ(a, vp(m % N, 2, a), vp((d - 1) % N, 2, a), vp(c % N, 2, a))))
    record("R8.6 control p=2, d=3 mod 4: naive w = v_2(d-1) bound fails", all(k > kk for (_, _, _, _, k, kk) in ctrl), str(ctrl))
    return out, ctrl


def rank_mod(M, q):
    M = [row[:] for row in M]
    n, ncol, r = len(M), len(M[0]), 0
    for col in range(ncol):
        piv = next((i for i in range(r, n) if M[i][col] % q), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][col], -1, q)
        M[r] = [x * inv % q for x in M[r]]
        for i in range(n):
            if i != r and M[i][col] % q:
                fac = M[i][col]
                M[i] = [(x - fac * y) % q for x, y in zip(M[i], M[r])]
        r += 1
    return r


def check_C75(ch):
    """Corollary 7.5: the generalized 2-eigenspace of P is V_0.  Certificate: rank(P-2I) = rank((P-2I)^2) = N-1
    modulo q (rank mod q <= rank over Q, and the constants lie in the kernel, so both ranks are N-1 over Q;
    equal ranks of A and A^2 force ker A^n = ker A = V_0)."""
    N, q = ch.N, (1 << 61) - 1
    A_ = [[0] * N for _ in range(N)]
    for r in range(N):
        A_[r][ch.sig[r]] += 1
        A_[r][ch.tau[r]] += 1
        A_[r][r] -= 2
    A2 = [[sum(A_[i][k] * A_[k][j] for k in range(N)) % q for j in range(N)] for i in range(N)]
    r1, r2 = rank_mod([[x % q for x in row] for row in A_], q), rank_mod(A2, q)
    record("C7.5 generalized 2-eigenspace of P = constants", r1 == r2 == N - 1, ch.tag() + " ranks %d %d" % (r1, r2))


def check_c_zero():
    """c = 0 mod p^a (s = a, the case of Proposition 4.3): the trivial level bound (Lemma 2.1) still gives index <= ceil(a/e);
    whether equality holds is recorded as an observation."""
    obs = []
    for (p, a, d, m) in [(3, 2, 2, 3), (3, 3, 2, 3), (3, 4, 2, 3), (3, 3, 8, 3), (3, 3, 2, 9), (5, 2, 2, 5),
                         (5, 3, 7, 5), (3, 4, 26, 3)]:
        N = p ** a
        e = vp(m % N, p, a)
        k = multi_index(p, a, d, 1, [(1, m, 0)])
        record("P3.2 c = 0 mod p^a: index <= ceil(a/e)", k is not None and k <= -(-a // e), "p=%d a=%d d=%d m=%d" % (p, a, d, m))
        obs.append((p, a, d, m, k, -(-a // e)))
    return obs


def check_certify():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir, 'data', 'certify_results.json')
    if not os.path.exists(path):
        return None
    rows = json.load(open(path))
    eq = 0
    kv_tot = kv_eq = 0
    for r in rows:
        k = kJ(r['a'], r['e'], r['w'], r['s'])
        tag = str({x: r[x] for x in ('p', 'a', 'd', 'm', 'c')})
        record("X certify: k_formula == kJ", k == r['k_formula'], tag)
        record("X certify: k_exact <= kJ (upper bound)", r['k_exact'] <= k, tag)
        eq += (r['k_exact'] == k)
        # Corollary 7.4 (per height): the chain at xi = p^v (height h = a - v) needs at most kappa(h)
        # applications of D; certify stores k_v = 0 when h <= e (chain of length 1).
        for v, kv in enumerate(r.get('k_v', [])):
            h = r['a'] - v
            bound = kappa(h, r['e'], r['w'] + r['s'])
            record("X certify: per-height k_v <= kappa(h)  (Cor 7.4)", kv <= bound, tag + " v=%d" % v)
            if h > r['e']:
                kv_tot += 1
                kv_eq += (kv == bound)
    return len(rows), eq, kv_tot, kv_eq


# ============================================================================= driver
def cases():
    out = []
    # p = 3: d with (L1, w): 2 (2,1) 4 (1,1) 8 (2,2) 10 (1,2) 26 (2,3) 28 (1,3) 80 (2,4) 82 (1,4) 1 (1,inf)
    for a in (1, 2, 3):
        for d in (2, 4, 8, 10, 26, 28, 80, 82, 1):
            for m in (3, 6, 9, 18, 27, 0):
                for c in (1, 2, 3, 6, 9, 18):
                    out.append((3, a, d, m, c))
    for d in (2, 8, 10, 26, 28, 80, 1):
        for m in (3, 6, 9, 27):
            for c in (1, 3, 9, 27):
                out.append((3, 4, d, m, c))
    for d in (2, 8, 26, 80):
        for m in (3, 9):
            for c in (1, 3, 9):
                out.append((3, 5, d, m, c))
    # p = 5: 2 (4,1) 7 (4,2) 26 (1,2) 57 (4,?) 126 (1,3)
    for a in (2, 3):
        for d in (2, 7, 26, 57, 126, 1):
            for m in (5, 10, 25, 0):
                for c in (1, 2, 5, 25):
                    out.append((5, a, d, m, c))
    # p = 7: 2 (3,1) 3 (6,1) 18 (3,3) 50 (1,2)
    for a in (2, 3):
        for d in (2, 3, 18, 50):
            for m in (7, 49):
                for c in (1, 7):
                    out.append((7, a, d, m, c))
    # p = 11: 3 (5,2) Wieferich base 3;  2 (10,1)
    for d in (2, 3):
        for c in (1, 11):
            out.append((11, 2, d, 11, c))
    seen, res = set(), []
    for (p, a, d, m, c) in out:
        N = p ** a
        if c % N == 0:
            continue
        key = (p, a, d % N, m % N, c % N)
        if key not in seen:
            seen.add(key)
            res.append((p, a, d, m, c))
    if QUICK:
        R = random.Random(5)
        res = [x for x in res if x[0] ** x[1] <= 27] + R.sample([x for x in res if x[0] ** x[1] > 27], 25)
    return res


BIG = [  # measure-only checks (large N): named cases
    (3, 7, 80, 3, 1), (3, 6, 80, 3, 1), (3, 7, 730, 3, 9), (5, 5, 126, 5, 5), (3, 6, 26, 9, 1),
    (3, 6, 2, 3, 27), (3, 6, 28, 3, 9), (5, 4, 7, 5, 1), (7, 4, 18, 7, 1), (3, 6, 2, 3, 1), (3, 7, 26, 9, 3),
]


def main():
    R = random.Random(20261202)
    RC = random.Random(75)          # separate stream: sampling for C7.5 does not perturb other checks
    check_kJ_identity()
    check_LTE()
    cs = cases()
    attained_all = 0
    sharp_all = 0
    sharp_tot = 0
    ctrl_f = ctrl_t = 0
    restart_cases = 0
    for (p, a, d, m, c) in cs:
        ch = Chain(p, a, d, m, c)
        N = ch.N
        small = N <= 81
        check_L11(ch, R)
        check_L21(ch, R, nmax=12 if N > 81 else 40)
        lmax = -(-a // ch.e) + 1
        hist = path_measures(ch, lmax, 2 * ch.L)
        if N <= 125:
            check_L23(ch, R, hist, lmax)
        check_L31(ch, R)
        check_L51(ch, R)
        cf, ct = check_L61_P62(ch, R, hist, lmax, direct=(N <= 27))
        ctrl_f += cf
        ctrl_t += ct
        if N <= 243:
            attained_all += check_T7(ch, R, full_basis=(N <= 81))
            sw = check_T72(ch, R, full_basis=small)
            if small:
                sharp_tot += 1
                sharp_all += sw
        if min(a, ch.H) <= ch.e and N <= 125:
            check_restart(ch)
            restart_cases += 1
        if N <= 81:
            check_weights(ch, R)
        if N <= 27 or (N == 81 and RC.random() < 0.15):
            check_C75(ch)
    # Collatz
    for a in range(1, 6):
        ch = Chain(3, a, 2, 3, 1)
        record("C8.2 Collatz kJ = 1", ch.kJ == 1, ch.tag())
        ok = all(in_V(ch.D(f), 3, 0) for f in ([[1 if r == x else 0 for r in range(ch.N)] for x in range(ch.N)]
                                               if ch.N <= 81 else [rand_V(3, a, a, R) for _ in range(3)]))
        record("C8.2 Collatz D V_a in V_0 (restart form R1)", ok, ch.tag())
    # large cases, measure-only
    for (p, a, d, m, c) in (BIG if not QUICK else BIG[:3]):
        ch = Chain(p, a, d, m, c)
        lmax = -(-a // ch.e) + 1
        hist = path_measures(ch, lmax, 2 * ch.L)
        check_L51(ch, R)
        check_L61_P62(ch, R, hist, lmax)
        # T7.1 per j via measures: Psi_j(L) V_h in V_nu(h)  <=>  push_{p^h} mu_j(L) is p^{j e + nu(h)}-invariant
        for h in range(1, a + 1):
            nu = ch.nu(h)
            for j in range(1, lmax + 1):
                sh = j * ch.e + nu
                if sh >= h:
                    continue
                v = push(hist[ch.L][j], p ** h)
                q = p ** sh
                record("T7.1b level drop per j (measure criterion, large N)",
                       all(v[z] == v[(z + q) % p ** h] for z in range(p ** h)), ch.tag() + " h=%d j=%d" % (h, j))
    held, tot, viol_exceed, viol_tot = check_multi(random.Random(8500))
    p2, p2c = check_p2()
    c0 = check_c_zero()
    cert = check_certify()

    # ------------------------------------------------------------------ report
    print("Upper bound: lemma checks (exact arithmetic)%s" % (" [quick]" if QUICK else ""))
    print("cases (p,a,d,m,c) with full lemma checks: %d; large-N measure-only cases: %d" % (len(cs), len(BIG) if not QUICK else 3))
    rho_att = COUNTS.pop("_rho_attained", [0, 0])
    w = max(len(k) for k in COUNTS)
    for k in sorted(COUNTS, key=lambda x: (x.split()[0].replace('X', 'Z'), x)):
        n, okc = COUNTS[k]
        print("  %-*s  %7d / %-7d %s" % (w, k, okc, n, "OK" if okc == n else "FAIL"))
    print("negative control L6.1 at the boundary h-s-(l-1)e = w: periodicity fails in %d of %d (h,l) pairs" % (ctrl_f, ctrl_t))
    print("T7.1b level min(h,w+s)-e attained for every h in %d of %d cases with N <= 243 (observation, not proved)"
          % (attained_all, sum(1 for x in cs if x[0] ** x[1] <= 243)))
    print("T7.1a level rho(h) of D F_h attained in %d of %d (case, h) pairs (observation, not proved)" % (rho_att[1], rho_att[0]))
    print("T7.2 lower-bound consistency (P-2I)D^{kJ-1} != 0 in %d of %d full-basis cases (observation, not proved)"
          % (sharp_all, sharp_tot))
    print("C8.1 restart identity checked exactly in %d cases with min(a,w+s) <= e" % restart_cases)
    print("T8.5 multi-branch under (S): bound held in %d of %d random cases; without (S) the nu-bound was "
          "exceeded in %d of %d random cases" % (held, tot, viol_exceed, viol_tot))
    print("R8.6 p=2, d=1 mod 4 (a,d,m,c,index,kJ):", p2)
    print("R8.6 control p=2, d=3 mod 4 (a,d,m,c,index,naive kJ):", p2c)
    print("P3.2 c = 0 mod p^a (p,a,d,m,index,ceil(a/e)): %s; equality in %d of %d (observation)"
          % (c0, sum(1 for x in c0 if x[4] == x[5]), len(c0)))
    if cert:
        print("X certify_results.json: %d cases, k_exact == kJ in %d; per-height chains with h > e: %d, "
              "k_v == kappa(h) in %d (equality is an observation)" % cert)
    if FAILS:
        print("FAILURES (%d), first 10:" % len(FAILS))
        for f in FAILS[:10]:
            print("   ", f)
        sys.exit(1)
    print("ALL OK")


if __name__ == '__main__':
    main()
