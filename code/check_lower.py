#!/usr/bin/env python3
# Copyright (c) Isak Paulo de Andrade Ruas. Lower bound (Section 4): exact sanity checks (stdlib only, exact integers).
"""
Exact checks for every step of the lower-bound proof (Section 4 of the paper), and for the lower-bound
theorem itself against the certification data (certify_results.json).

Setting.  p prime (odd for Theorem 1.1), N = p^a, d a unit mod N,
lambda = d^{-1} mod N, e = v_p(m) >= 1 (capped at a), s = v_p(c) < a, c = p^s c'.
    P f(r) = f(lambda r) + f(lambda (m r + c)),   L = ord_N(d),  D = P^L - I,
    L1 = ord_p(d),  w = v_p(d^{L1} - 1)  (only min(w, a) matters),
    K  = k_J - 1 = floor(min(a-1, w-1+s)/e),
    a' = min(a, w+s),  a'' = a' - s = min(a-s, w),  v0 = a - a',
    H  = <d> in (Z/N)^*,  T_K = {sum_{i<K} m^i h_i : h_i in H}.
Witness: f = indicator of the class x0 + p^{a'} Z, with x0 - m^K r0 in c T_K (mod p^{a'});
canonical choices x0 = c(1 + m + ... + m^{K-1}), r0 = 0, or x0 = r0 = y* = c (1-m)^{-1}.

Everything is exact integer arithmetic (or exact arithmetic modulo a prime, used only in the
one-sided direction "nonzero mod q implies nonzero").  No floats decide anything.

Labels ("Lemma 1" ... "Lemma 8", "Appendix A1/A2") follow a longer write-up of the proof; the README
maps them to the paper.  Groups labelled "Proposition" and "Remark" are supplementary observations.

Usage:  python3 check_lower.py [--quick] [--procs K] [--budget B]
"""
import sys, os, json, math, random, argparse, time
from multiprocessing import Pool
from itertools import product
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
Q61 = (1 << 61) - 1


# ------------------------------------------------------------------------------ arithmetic
def vp(x, p, cap):
    """p-adic valuation of the integer x, capped at cap (x = 0 gives cap)."""
    if x == 0:
        return cap
    v = 0
    while x % p == 0 and v < cap:
        x //= p
        v += 1
    return v


def vp_exact(x, p):
    """Uncapped p-adic valuation of a nonzero integer; None for x = 0 (valuation +infinity)."""
    if x == 0:
        return None
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def divisors(n):
    ds = [i for i in range(1, math.isqrt(n) + 1) if n % i == 0]
    return sorted(set(ds + [n // i for i in ds]))


def mult_order(d, p, b):
    """ord_{p^b}(d) for a unit d (p prime): the least divisor p^i delta (delta | p-1, i < b) of
    phi(p^b) with d^t = 1 mod p^b."""
    n = p ** b
    for t in sorted(p ** i * dl for i in range(b) for dl in divisors(p - 1)):
        if pow(d, t, n) == 1 % n:
            return t
    raise ValueError("not a unit")


def params(p, a, d, m, c):
    N = p ** a
    L = mult_order(d, p, a)
    L1 = mult_order(d, p, 1)
    w = vp((pow(d, L1, p ** (a + 1)) - 1) % p ** (a + 1), p, a)     # min(w, a)
    e = vp(m % N, p, a)
    s = vp(c % N, p, a)
    assert e >= 1 and s < a
    kJ = min(-(-a // e), 1 + (w - 1 + s) // e)
    K = kJ - 1
    ap = min(a, w + s)
    app = ap - s
    assert K == (ap - 1) // e                         # k_J = 1 + floor((a'-1)/e)
    I = [i for i in range(K) if i * e < app]
    return dict(N=N, L=L, L1=L1, w=w, e=e, s=s, kJ=kJ, K=K, ap=ap, app=app, v0=a - ap, I=I)


# ------------------------------------------------------------------------------ operators
def tables(p, b, d, m, c):
    """sigma, tau as lists on Z/p^b."""
    n = p ** b
    lam = pow(d, -1, n)
    s0 = [lam * r % n for r in range(n)]
    s1 = [lam * (m * r + c) % n for r in range(n)]
    return s0, s1


def P_apply(f, s0, s1, w0=1, w1=1):
    if w0 == 1 and w1 == 1:
        return [f[x] + f[y] for x, y in zip(s0, s1)]
    return [w0 * f[x] + w1 * f[y] for x, y in zip(s0, s1)]


def D_apply(f, s0, s1, L, w0=1, w1=1):
    """(P^L - w0^L I) f."""
    g = f
    for _ in range(L):
        g = P_apply(g, s0, s1, w0, w1)
    c0 = w0 ** L
    return [x - c0 * y for x, y in zip(g, f)]


def in_F(g, p, a, v):
    """g (function on Z/p^a) lies in F_v = functions of r mod p^{a-v} (F_v = constants for v >= a)."""
    if v >= a:
        return len(set(g)) <= 1
    step = p ** (a - v)
    return all(g[r] == g[r % step] for r in range(len(g)))


def lift(ft, p, b, a):
    """function on Z/p^b -> function on Z/p^a (constant on classes mod p^b)."""
    n = p ** b
    return [ft[r % n] for r in range(p ** a)]


def translation_counts(p, a, d, m, c, L):
    """n_j(b) for all j: number of words u in {0,1}^L with |u| = j and phi_u(r) = m^j r + b.
    DP over letters; state after t letters is the composite r -> lambda^t m^j r + beta."""
    N = p ** a
    lam = pow(d, -1, N)
    # cur[j][beta] = number of words of length t with j ones and translation part beta
    cur = [Counter({0: 1})]
    lam_t = 1                                    # lambda^t
    for t in range(L):
        nxt = [Counter() for _ in range(len(cur) + 1)]
        for j, cnt in enumerate(cur):
            for beta, k in cnt.items():
                # append sigma: r -> lambda * (A r + beta)
                nxt[j][lam * beta % N] += k
                # append tau:   r -> lambda * (m (A r + beta) + c)
                nxt[j + 1][lam * (m * beta + c) % N] += k
        cur = nxt
        lam_t = lam_t * lam % N
    return cur


# ------------------------------------------------------------------------------ witness data
def T_multiset(p, b, d, m, K, e):
    """Multiset {sum_{i in I_b} m^i h_i mod p^b : h_i in H_b}, as Counter, with I_b = {i<K : ie<b}."""
    n = p ** b
    Hb = sorted({pow(d, t, n) for t in range(mult_order(d, p, b))})
    I = [i for i in range(K) if i * e < b]
    cur = Counter({0: 1})
    for i in I:
        mi = pow(m, i, n)
        nxt = Counter()
        for t, k in cur.items():
            for h in Hb:
                nxt[(t + mi * h) % n] += k
        cur = nxt
    return cur, Hb, I


def witness_core(p, a, d, m, c, x0=None, r0=None, which='sum'):
    """Data of the explicit witness at level a'.  Returns dict with the class indicator f (on Z/p^{a'}),
    the test points r_j, the constant C, the set cT (mod p^{a'}) and the predicted D_1^K f."""
    pr = params(p, a, d, m, c)
    K, e, ap, app, L, L1, s = pr['K'], pr['e'], pr['ap'], pr['app'], pr['L'], pr['L1'], pr['s']
    Mp = p ** ap
    if x0 is None:
        if which == 'sum':                       # x0 = c (1 + m + ... + m^{K-1}), r0 = 0
            x0 = c * sum(pow(m, i, Mp) for i in range(K)) % Mp
            r0 = 0
        else:                                    # x0 = r0 = y* = c (1 - m)^{-1}
            x0 = c * pow(1 - m, -1, Mp) % Mp
            r0 = x0
    Tm, Hb, I = T_multiset(p, app, d, m, K, e)
    T = set(Tm)
    cT = {c * t % Mp for t in T}
    C = L ** (K - len(I)) * (L // L1) ** len(I)
    step = p ** (ap - K * e - 1)
    rj = [(r0 + j * step) % Mp for j in range(p)]
    mK = pow(m, K, Mp)

    def pred(r):                                 # Lemma 8: predicted value of D_1^K f at r
        return C if (x0 - mK * r) % Mp in cT else 0
    return dict(pr, x0=x0, r0=r0, Mp=Mp, T=T, Tm=Tm, cT=cT, C=C, rj=rj, pred=pred)


# ------------------------------------------------------------------------------ case lists
def load_results():
    path = os.path.join(HERE, os.pardir, 'data', 'certify_results.json')
    with open(path) as fh:
        return json.load(fh)


def small_cases(R, maxN=125, maxL=60, limit=None, seed=11):
    cs = [r for r in R if r['N'] <= maxN and r['L'] <= maxL and r.get('tag') != 'wieferich']
    rnd = random.Random(seed)
    rnd.shuffle(cs)
    if limit:
        cs = cs[:limit]
    return [(r['p'], r['a'], r['d'], r['m'], r['c']) for r in cs]


class Tally:
    def __init__(self):
        self.rows = []

    def add(self, name, n, bad, note=''):
        self.rows.append((name, n, bad, note))
        flag = 'PASS' if bad == 0 else 'FAIL'
        print(f"  [{flag}] {name}: {n} checks, {bad} failures {note}", flush=True)


# ------------------------------------------------------------------------------ Lemma 1
def check_lemma1(cases, tally):
    """ker(P - 2I) = constants: (a) tau has a unique fixed point x* and tau^n = const x* for
    n >= ceil(a/e); (b) rank(P - 2I) = N - 1 over F_q (q = 2^61 - 1), which forces
    rank over Q >= N - 1, hence nullity over Q = 1 (constants are in the kernel)."""
    n = bad = 0
    for (p, a, d, m, c) in cases:
        N = p ** a
        pr = params(p, a, d, m, c)
        lam = pow(d, -1, N)
        al, be = lam * m % N, lam * c % N
        xstar = be * pow(1 - al, -1, N) % N
        fixed = [x for x in range(N) if (al * x + be) % N == x]
        nn = -(-a // pr['e'])
        ok = fixed == [xstar]
        for r in range(N):
            y = r
            for _ in range(nn):
                y = (al * y + be) % N
            ok &= (y == xstar)
        n += 1
        bad += (not ok)
    tally.add("Lemma 1(a) tau contracts every point to its unique fixed point in ceil(a/e) steps", n, bad)
    n = bad = 0
    for (p, a, d, m, c) in cases:
        N = p ** a
        if N > 81 or n >= 150:
            continue
        s0, s1 = tables(p, a, d, m, c)
        M = [[0] * N for _ in range(N)]
        for r in range(N):
            M[r][s0[r]] += 1
            M[r][s1[r]] += 1
            M[r][r] -= 2
        rank = rank_mod(M, Q61)
        n += 1
        bad += (rank != N - 1)
    tally.add("Lemma 1(b) rank_Fq(P - 2I) = N - 1, so ker over Q is exactly the constants", n, bad)


def rank_mod(M, q):
    A = [[x % q for x in row] for row in M]
    rows, cols = len(A), len(A[0])
    rk = 0
    for col in range(cols):
        piv = next((i for i in range(rk, rows) if A[i][col]), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][col], -1, q)
        A[rk] = [x * inv % q for x in A[rk]]
        for i in range(rows):
            if i != rk and A[i][col]:
                f = A[i][col]
                A[i] = [(x - f * y) % q for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk


# ------------------------------------------------------------------------------ Lemma 2
def check_lemma2(cases, tally):
    """Path expansion.  (a) For L <= 12 enumerate all 2^L words: the composite of the letters is
    r -> m^{|u|} r + b_u, the all-sigma word is the identity, the one-tau words are r -> m r + c d^t.
    (b) For every case: P^L f = sum_j sum_b n_j(b) f(m^j r + b) with n_0 = delta_0 and
    n_1 = the multiset c<d> (each element once)."""
    n = bad = 0
    for (p, a, d, m, c) in cases:
        N = p ** a
        L = mult_order(d, p, a)
        if L > 12:
            continue
        lam = pow(d, -1, N)
        ok = True
        one_tau = Counter()
        for u in product((0, 1), repeat=L):
            A, B = 1, 0                               # composite r -> A r + B (letters applied in order)
            for letter in u:
                if letter == 0:
                    A, B = lam * A % N, lam * B % N
                else:
                    A, B = lam * m * A % N, lam * (m * B + c) % N
            j = sum(u)
            ok &= (A == pow(m, j, N))
            if j == 0:
                ok &= (B == 0)
            if j == 1:
                t = u.index(1)
                ok &= (B == c * pow(d, t, N) % N)
                one_tau[B] += 1
        ok &= (one_tau == Counter(c * pow(d, t, N) % N for t in range(L)))
        n += 1
        bad += (not ok)
    tally.add("Lemma 2(a) all 2^L words: linear part m^|u|, one-tau words r -> m r + c d^t", n, bad)
    n = bad = 0
    rnd = random.Random(2)
    for (p, a, d, m, c) in cases:
        N = p ** a
        L = mult_order(d, p, a)
        if N * L > 4000:
            continue
        nj = translation_counts(p, a, d, m, c, L)
        s0, s1 = tables(p, a, d, m, c)
        f = [rnd.randint(-9, 9) for _ in range(N)]
        g = f
        for _ in range(L):
            g = P_apply(g, s0, s1)
        h = [sum(k * f[(pow(m, j, N) * r + b) % N] for j, cnt in enumerate(nj) for b, k in cnt.items())
             for r in range(N)]
        ok = (g == h) and nj[0] == Counter({0: 1})
        ok &= (nj[1] == Counter(c * pow(d, t, N) % N for t in range(L)))
        n += 1
        bad += (not ok)
    tally.add("Lemma 2(b) P^L = sum_j D_j with D_0 = I and D_1 f(r) = sum_{h in <d>} f(m r + c h)", n, bad)


# ------------------------------------------------------------------------------ Lemma 3
def check_lemma3(cases, tally):
    """P(F_v) in F_v; D_j(F_v) in F_{v + j e}; P on F_v is the level-(a-v) operator (same d, m, c)."""
    n = bad = 0
    rnd = random.Random(3)
    for (p, a, d, m, c) in cases:
        N = p ** a
        L = mult_order(d, p, a)
        if N * L > 4000:
            continue
        pr = params(p, a, d, m, c)
        e = pr['e']
        nj = translation_counts(p, a, d, m, c, L)
        s0, s1 = tables(p, a, d, m, c)
        ok = True
        for v in range(a + 1):
            b = a - v
            ft = [rnd.randint(-9, 9) for _ in range(p ** b)]
            f = lift(ft, p, b, a)
            Pf = P_apply(f, s0, s1)
            ok &= in_F(Pf, p, a, v)
            if b >= 1:
                t0, t1 = tables(p, b, d, m, c)
                ok &= (Pf == lift(P_apply(ft, t0, t1), p, b, a))
            for j, cnt in enumerate(nj):
                if j == 0:
                    continue
                Djf = [sum(k * f[(pow(m, j, N) * r + bb) % N] for bb, k in cnt.items()) for r in range(N)]
                ok &= in_F(Djf, p, a, v + j * e)
        n += 1
        bad += (not ok)
    tally.add("Lemma 3 F_v is P-invariant, P|F_v = level-(a-v) operator, D_j(F_v) in F_{v+je}", n, bad)


# ------------------------------------------------------------------------------ Lemma 4
def check_lemma4(cases, tally):
    """On F_{v0} (v0 = a - a'): D^K f - D_1^K f and D^{K+1} f are constant (K = k_J - 1).
    Also the general form: for f in F_v, D^k f - D_1^k f in F_{v + k e + 1} for k = 0..3."""
    n = bad = 0
    rnd = random.Random(4)
    for (p, a, d, m, c) in cases:
        N = p ** a
        L = mult_order(d, p, a)
        if N * L > 6000:
            continue
        pr = params(p, a, d, m, c)
        K, e, v0 = pr['K'], pr['e'], pr['v0']
        s0, s1 = tables(p, a, d, m, c)
        H = [pow(d, t, N) for t in range(L)]

        def D1(g):
            return [sum(g[(m * r + c * h) % N] for h in H) for r in range(N)]
        ok = True
        for trial in range(2):
            ft = [rnd.randint(-5, 5) for _ in range(p ** (a - v0))]
            f = lift(ft, p, a - v0, a)
            g, g1 = f, f
            for _ in range(K):
                g = D_apply(g, s0, s1, L)
                g1 = D1(g1)
            ok &= len({x - y for x, y in zip(g, g1)}) == 1
            ok &= len(set(D_apply(g, s0, s1, L))) == 1
        for v in range(a):
            f = lift([rnd.randint(-5, 5) for _ in range(p ** (a - v))], p, a - v, a)
            g, g1 = f, f
            for k in range(4):
                ok &= in_F([x - y for x, y in zip(g, g1)], p, a, v + k * e + 1)
                ok &= in_F(g1, p, a, v + k * e)
                g = D_apply(g, s0, s1, L)
                g1 = D1(g1)
        n += 1
        bad += (not ok)
    tally.add("Lemma 4 on F_{v0}: D^K f - D_1^K f and D^{K+1} f constant; general F_v version", n, bad)


# ------------------------------------------------------------------------------ Lemma 5
def check_lemma5(cases, tally):
    """D_1^k f(r) = sum_{h in H^k} f(m^k r + c sum_i m^i h_i), checked for k = 1..3 with L^k <= 4000."""
    n = bad = 0
    rnd = random.Random(5)
    for (p, a, d, m, c) in cases:
        N = p ** a
        L = mult_order(d, p, a)
        H = [pow(d, t, N) for t in range(L)]
        f = [rnd.randint(-9, 9) for _ in range(N)]
        g = f
        ok = True
        for k in range(1, 4):
            g = [sum(g[(m * r + c * h) % N] for h in H) for r in range(N)]
            if L ** k > 4000:
                break
            mk = pow(m, k, N)
            sums = Counter()
            for hs in product(H, repeat=k):
                sums[c * sum(pow(m, i, N) * h for i, h in enumerate(hs)) % N] += 1
            formula = [sum(cnt * f[(mk * r + b) % N] for b, cnt in sums.items()) for r in range(N)]
            ok &= (formula == g)
        n += 1
        bad += (not ok)
    tally.add("Lemma 5 closed form of D_1^k (k = 1..3)", n, bad)


# ------------------------------------------------------------------------------ Lemma 6
def check_lemma6(tally, quick=False):
    """For 1 <= b <= w: ord_{p^b}(d) = L1 and reduction mod p is injective on <d mod p^b>.
    (Also, not needed for the lower bound: p | ord_{p^b}(d) for every b > w, p odd.)"""
    n = bad = n2 = bad2 = 0
    primes = [q for q in range(3, 60 if quick else 110) if all(q % r for r in range(2, q))]
    for p in primes:
        for d in list(range(2, 120)) + [p * p + 1, p ** 3 + 1, pow(2, p - 1, p ** 4), pow(3, p - 1, p ** 4) + p ** 3]:
            if d % p == 0:
                continue
            L1 = mult_order(d, p, 1)
            w = vp_exact(pow(d, L1) - 1, p)
            for b in range(1, 6):
                Lb = mult_order(d, p, b)
                if w is None or b <= w:
                    Hb = {pow(d, t, p ** b) for t in range(Lb)}
                    ok = (Lb == L1) and len({h % p for h in Hb}) == len(Hb)
                    n += 1
                    bad += (not ok)
                else:
                    n2 += 1
                    bad2 += (Lb % p != 0)
    tally.add("Lemma 6 ord_{p^b}(d) = L1 and <d mod p^b> injects into F_p^* for b <= w", n, bad)
    tally.add("Lemma 6' (context) p | ord_{p^b}(d) for b > w", n2, bad2)


# ------------------------------------------------------------------------------ Lemma 7
def check_lemma7(cases, tally):
    """For b <= w: (h_i)_{i in I_b} -> sum m^i h_i is injective on H_b^{I_b}, and every fiber
    {y + p^{b-1} x : x in Z/p} meets T_b in at most L1 <= p-1 points; if it meets T_b in two or
    more points then e | b-1 and (b-1)/e is in I_b."""
    n = bad = 0
    seen = set()
    for (p, a, d, m, c) in cases:
        L1 = mult_order(d, p, 1)
        w = params(p, a, d, m, c)['w']
        e = vp(m % p ** a, p, a)
        for b in range(1, min(w, a) + 1):
            for K in range(1, 5):
                key = (p, d % p ** b, m % p ** b, e, b, K)
                if key in seen:
                    continue
                seen.add(key)
                Tm, Hb, I = T_multiset(p, b, d, m, K, e)
                ok = len(Hb) == L1 and all(k == 1 for k in Tm.values()) and len(Tm) == L1 ** len(I)
                nb = p ** b
                fib = Counter()
                for t in Tm:
                    fib[t % p ** (b - 1)] += 1
                mx = max(fib.values())
                ok &= mx <= L1 <= p - 1
                if mx >= 2:
                    ok &= ((b - 1) % e == 0 and (b - 1) // e in I)
                n += 1
                bad += (not ok)
    tally.add("Lemma 7 digit uniqueness and fiber bound |fiber cap T_b| <= L1 <= p-1", n, bad)


# ------------------------------------------------------------------------------ Lemma 8
def check_lemma8(cases, tally):
    """For the class indicator f = 1_{x0 + p^{a'} Z}: D_1^K f(r) = C * [x0 - m^K r in c T] with
    C = L^{K-|I|} (L/L1)^{|I|}.  Checked at level a' for every x0, by iterating D_1 directly."""
    n = bad = 0
    for (p, a, d, m, c) in cases:
        pr = params(p, a, d, m, c)
        K, ap, app, e, L, L1 = pr['K'], pr['ap'], pr['app'], pr['e'], pr['L'], pr['L1']
        Mp = p ** ap
        if K == 0:
            continue
        Hap = Counter(pow(d, t, Mp) for t in range(L))       # multiset <d> mod p^{a'} (L elements)
        if Mp * Mp * K * len(Hap) > 3e5:
            continue
        Tm, Hb, I = T_multiset(p, app, d, m, K, e)
        cT = {c * t % Mp for t in Tm}
        C = L ** (K - len(I)) * (L // L1) ** len(I)
        mK = pow(m, K, Mp)
        ok = True
        for x0 in range(Mp):
            g = [1 if r == x0 else 0 for r in range(Mp)]
            for _ in range(K):
                g = [sum(k * g[(m * r + c * h) % Mp] for h, k in Hap.items()) for r in range(Mp)]
            pred = [C if (x0 - mK * r) % Mp in cT else 0 for r in range(Mp)]
            ok &= (g == pred)
        n += 1
        bad += (not ok)
    tally.add("Lemma 8 D_1^K(1_{x0+p^a'Z})(r) = C [x0 - m^K r in cT], all x0", n, bad)


# ------------------------------------------------------------------------------ Theorem
def theorem_case(task):
    """Lower-bound witness for one certification case.
    fast : lemma-based (Lemma 8 closed form at the test points) -- runs for every case;
    direct: brute force D^K f and (P - 2I) D^K f at level a' (independent of Lemmas 4-8)."""
    p, a, d, m, c, kexact, budget = task
    out = dict(p=p, a=a, d=d, m=m, c=c)
    pr = params(p, a, d, m, c)
    out['K'] = pr['K']
    out['K_matches_certified'] = (pr['K'] == kexact - 1)
    if pr['K'] == 0:
        out['trivial'] = True
        return out
    for which in ('sum', 'fixed'):
        W = witness_core(p, a, d, m, c, which=which)
        vals = [W['pred'](r) for r in W['rj']]
        fast_ok = vals[0] == W['C'] and min(vals) == 0
        out['fast_' + which] = fast_ok
        Mp, L, K = W['Mp'], W['L'], W['K']
        if K * L * Mp <= budget:
            s0, s1 = tables(p, W['ap'], d, m, c)
            f = [1 if r == W['x0'] else 0 for r in range(Mp)]
            g = f
            for _ in range(K):
                g = D_apply(g, s0, s1, L)
            vals = sorted(set(g))
            two_values = len(vals) == 2 and vals[1] - vals[0] == W['C']
            top = [r for r in range(Mp) if g[r] == vals[-1]] if vals else []
            pred_top = [r for r in range(Mp) if W['pred'](r)]
            h = [x - 2 * y for x, y in zip(P_apply(g, s0, s1), g)]
            rj_vals = [g[r] for r in W['rj']]
            out['direct_' + which] = (two_values and top == pred_top and any(h)
                                      and len(set(rj_vals)) > 1)
            if which == 'sum':
                # difference witness at level a': 1_{x0} - 1_{x0 + p^{a'-1}}
                f2 = [0] * Mp
                f2[W['x0']] += 1
                f2[(W['x0'] + p ** (W['ap'] - 1)) % Mp] -= 1
                g2 = f2
                for _ in range(K):
                    g2 = D_apply(g2, s0, s1, L)
                h2 = [x - 2 * y for x, y in zip(P_apply(g2, s0, s1), g2)]
                out['direct_difference'] = any(h2)
                # the same witness viewed on Z/p^a (no reduction to level a'), small cases only
                N = p ** a
                if K * L * N <= budget / 10:
                    S0, S1 = tables(p, a, d, m, c)
                    F = [1 if r % Mp == W['x0'] else 0 for r in range(N)]
                    G = F
                    for _ in range(K):
                        G = D_apply(G, S0, S1, L)
                    out['direct_fulllevel'] = any(x - 2 * y for x, y in zip(P_apply(G, S0, S1), G))
    return out


def check_theorem(R, tally, procs, budget, quick):
    tasks = []
    for r in R:
        if quick and r['N'] > 729 and r.get('tag') != 'wieferich':
            continue
        tasks.append((r['p'], r['a'], r['d'], r['m'], r['c'], r['k_exact'], budget))
    t0 = time.time()
    with Pool(procs) as pool:
        res = list(pool.imap_unordered(theorem_case, tasks, chunksize=4))
    nK = sum(1 for x in res if x['K_matches_certified'])
    tally.add("Theorem: K = k_J - 1 equals (certified exact index) - 1", len(res), len(res) - nK)
    nontriv = [x for x in res if not x.get('trivial')]
    for key, name in [('fast_sum', "Theorem (Lemma-8 path) x0 = c(1+m+..+m^{K-1}), r0 = 0: D^K f not constant on {r_j}"),
                      ('fast_fixed', "Theorem (Lemma-8 path) x0 = r0 = y* = c/(1-m): same"),
                      ('direct_sum', "Theorem (direct brute force, level a') x0 = c[K]_m: two values, gap C, right max-set, (P-2I)D^K f != 0"),
                      ('direct_fixed', "Theorem (direct brute force, level a') x0 = y*: same"),
                      ('direct_difference', "Theorem (direct) difference witness 1_{x0} - 1_{x0+p^{a'-1}} at level a'"),
                      ('direct_fulllevel', "Theorem (direct, on Z/p^a itself) f = 1_{x0 + p^{a'}Z}: (P-2I)D^K f != 0")]:
        xs = [x for x in nontriv if key in x]
        tally.add(name, len(xs), sum(1 for x in xs if not x[key]))
    print(f"    ({len(res)} cases, {len(nontriv)} with K >= 1; {time.time() - t0:.0f}s wall; "
          f"K distribution {dict(sorted(Counter(x['K'] for x in res).items()))})", flush=True)
    wief = [x for x in res if x['p'] > 1000]
    print("    Wieferich-type cases (p, a, d, m, c, K, fast_sum, fast_fixed):",
          [(x['p'], x['a'], x['d'], x['m'], x['c'], x['K'], x.get('fast_sum'), x.get('fast_fixed')) for x in wief],
          flush=True)
    return res


# ------------------------------------------------------------------------------ Proposition
def check_characterization(cases, tally):
    """For f = 1_{x0 + p^{a'} Z}: D^K f is non-constant  iff  x0 mod p^{Ke} lies in c T_K mod p^{Ke}.
    Direct brute force at level a' (matrix of D^K, all x0 at once); also D^{K+1} = const on F_{v0}."""
    n = bad = 0
    for (p, a, d, m, c) in cases:
        pr = params(p, a, d, m, c)
        K, ap, e, L = pr['K'], pr['ap'], pr['e'], pr['L']
        Mp = p ** ap
        if K == 0 or Mp * Mp * (K + 1) * L > 2e6:
            continue
        s0, s1 = tables(p, ap, d, m, c)
        Tm, Hb, I = T_multiset(p, pr['app'], d, m, K, e)
        adm = {c * t % p ** (K * e) for t in Tm}
        ok = True
        for x0 in range(Mp):
            g = [1 if r == x0 else 0 for r in range(Mp)]
            for _ in range(K):
                g = D_apply(g, s0, s1, L)
            nonconst = len(set(g)) > 1
            ok &= (nonconst == ((x0 % p ** (K * e)) in adm))
            ok &= len(set(D_apply(g, s0, s1, L))) == 1          # index on F_{v0} is exactly K + 1
        n += 1
        bad += (not ok)
    tally.add("Proposition: class indicator is a witness iff x0 in cT_K + p^{Ke}Z; D^{K+1}(F_v0) = consts", n, bad)


# ------------------------------------------------------------------------------ Remarks
def check_remarks(R, cases, tally, quick):
    # (R1) beta<lambda> = c<d> as sets
    n = bad = 0
    for (p, a, d, m, c) in cases:
        N = p ** a
        lam = pow(d, -1, N)
        L = mult_order(d, p, a)
        A = {lam * c * pow(lam, t, N) % N for t in range(L)}
        B = {c * pow(d, t, N) % N for t in range(L)}
        n += 1
        bad += (A != B)
    tally.add("Remark: beta<lambda> = c<d> (the coset is c H)", n, bad)

    # (R2) the level-a difference witness 1_{x0} - 1_{x0+p^{a-1}} at level a with x0 = c in beta<lambda>
    stats = Counter()
    stats_ck = Counter()
    iff_n = [0, 0]
    for r in R:
        if r.get('tag') == 'wieferich' or r['N'] * r['L'] * r['k_exact'] > (2e5 if quick else 1e6):
            continue
        p, a, d, m, c = r['p'], r['a'], r['d'], r['m'], r['c']
        pr = params(p, a, d, m, c)
        K, N, L = pr['K'], pr['N'], pr['L']
        s0, s1 = tables(p, a, d, m, c)
        f = [0] * N
        f[c % N] += 1
        f[(c + p ** (a - 1)) % N] -= 1
        g = f
        for _ in range(K):
            g = D_apply(g, s0, s1, L)
        works = any(x - 2 * y for x, y in zip(P_apply(g, s0, s1), g))
        if K == 0:
            regime = 'K=0 (any non-constant f works)'
        elif pr['w'] + pr['s'] >= a:
            regime = 'K=1 and w+s>=a' if K == 1 else 'K>=2 and w+s>=a'
        else:
            regime = 'K>=1 and w+s<a'

        stats[(regime, works)] += 1
        if pr['w'] + pr['s'] < a and K >= 1:
            # same level-a difference witness but with the "correct" base point x0 = c[K]_m
            x0 = c * sum(pow(m, i, N) for i in range(K)) % N
            f = [0] * N
            f[x0] += 1
            f[(x0 + p ** (a - 1)) % N] -= 1
            g = f
            for _ in range(K):
                g = D_apply(g, s0, s1, L)
            stats_ck[any(x - 2 * y for x, y in zip(P_apply(g, s0, s1), g))] += 1
        if pr['w'] + pr['s'] >= a and K >= 1:
            # a' = a: the level-a witness is the difference witness with x0 = c, so by the
            # Proposition it works iff c lies in c T_K + p^{Ke} Z
            Tm, Hb, I = T_multiset(p, pr['app'], d, m, K, pr['e'])
            adm = {c * t % p ** (K * pr['e']) for t in Tm}
            iff_n[0] += 1
            iff_n[1] += (works != ((c % p ** (K * pr['e'])) in adm))
    good = stats[('K=1 and w+s>=a', True)]
    badr = stats[('K=1 and w+s>=a', False)]
    tally.add("Remark: level-a witness 1_c - 1_{c+p^{a-1}} works whenever K = 1 and w+s >= a", good + badr, badr)
    print("    level-a witness outcomes by regime (regime, works): count ->",
          dict(sorted(stats.items())), flush=True)
    tally.add("Remark: if w+s >= a and K >= 1, level-a witness works iff c in c T_K + p^{Ke} Z", iff_n[0], iff_n[1])
    print(f"    regime w+s<a, level-a difference witness with x0 = c[K]_m: works {stats_ck[True]}, "
          f"fails {stats_ck[False]} (informational: the level must be a', not a)", flush=True)

    # (R3) fixed witness 1_1 - 1_{1+p} at a = 2, e = 1, s = 0, w >= 2: works iff c mod p in <d mod p>
    n = bad = 0
    miss = 0
    primes = [q for q in range(3, 32) if all(q % t for t in range(2, q))]
    for p in primes:
        for d in range(2, 30):
            if d % p == 0:
                continue
            for m in (p, 2 * p, 4 * p):
                for c in range(1, 8):
                    if c % p == 0:
                        continue
                    N = p * p
                    L = mult_order(d, p, 2)
                    if L % p == 0:
                        continue                         # w = 1: k = 1, nothing to witness
                    s0, s1 = tables(p, 2, d, m, c)
                    f = [0] * N
                    f[1] += 1
                    f[1 + p] -= 1
                    g = D_apply(f, s0, s1, L)
                    works = any(x - 2 * y for x, y in zip(P_apply(g, s0, s1), g))
                    pred = (c % p) in {pow(d, t, p) for t in range(p)}
                    n += 1
                    bad += (works != pred)
                    miss += (not works)
    tally.add("Remark: at a=2, e=1, s=0, w>=2 the fixed witness 1_1 - 1_{1+p} works iff c in <d mod p>",
              n, bad, f"(it misses {miss} of these {n} cases)")
    # a fixed grid (p <= 31, d in {2,3,5,7,8,10}, m in {p,2p}, c in {1,2,3}, p !| c)
    n = miss = 0
    for p in primes:
        for d in (2, 3, 5, 7, 8, 10):
            if d % p == 0:
                continue
            for m in (p, 2 * p):
                for c in (1, 2, 3):
                    if c % p == 0 or mult_order(d, p, 2) % p == 0:
                        continue
                    n += 1
                    miss += (c % p) not in {pow(d, t, p) for t in range(p)}
    print(f"    fixed grid: {n} Wieferich-type cases (w >= 2), fixed witness misses {miss} "
          f"(by the exact criterion)", flush=True)

    # (R4) positive weights: (P_w - W I)(P_w^L - w0^L I)^K f != 0 for the same witness
    n = bad = 0
    for (p, a, d, m, c) in cases[:300]:
        W0 = witness_core(p, a, d, m, c)
        K, Mp, L = W0['K'], W0['Mp'], W0['L']
        if K == 0 or K * L * Mp > 2e5:
            continue
        s0, s1 = tables(p, W0['ap'], d, m, c)
        for (w0, w1) in [(1, 2), (3, 5), (2, 7)]:
            g = [1 if r == W0['x0'] else 0 for r in range(Mp)]
            for _ in range(K):
                g = D_apply(g, s0, s1, L, w0, w1)
            h = [x - (w0 + w1) * y for x, y in zip(P_apply(g, s0, s1, w0, w1), g)]
            n += 1
            bad += (not any(h))
    tally.add("Remark: same witness works for weights (1,2), (3,5), (2,7)", n, bad)

    # (R5) p = 2: the lower-bound witness still works (the formula is NOT sharp for p = 2)
    n = bad = 0
    exceed = 0
    tot = 0
    for a in range(1, 5 if quick else 6):
        N = 2 ** a
        for d in range(1, N, 2):
            for m in (2, 4, 6, 12):
                for c in (1, 2, 3, 6):
                    if c % N == 0 or vp(c % N, 2, a) >= a:
                        continue
                    W0 = witness_core(2, a, d, m, c)
                    K, Mp, L = W0['K'], W0['Mp'], W0['L']
                    s0, s1 = tables(2, W0['ap'], d, m, c)
                    if K >= 1:
                        g = [1 if r == W0['x0'] else 0 for r in range(Mp)]
                        for _ in range(K):
                            g = D_apply(g, s0, s1, L)
                        h = [x - 2 * y for x, y in zip(P_apply(g, s0, s1), g)]
                        n += 1
                        bad += (not any(h))
                    # true index by brute force on the full matrix (small N)
                    S0, S1 = tables(2, a, d, m, c)
                    X = [[(1 if r == x else 0) for r in range(N)] for x in range(N)]
                    X = [[u - 2 * v for u, v in zip(P_apply(col, S0, S1), col)] for col in X]
                    k = 0
                    while any(any(col) for col in X) and k < 10:
                        X = [D_apply(col, S0, S1, L) for col in X]
                        k += 1
                    tot += 1
                    exceed += (k > W0['kJ'])
    tally.add("Remark: p = 2, the lower-bound witness still works", n, bad,
              f"(but the true index exceeds k_J in {exceed} of {tot} small p=2 cases)")

    # (R6) observation, not proved: the point mass delta_{c[K]_m} on Z/p^a is also a witness
    n = bad = 0
    for r in R:
        if r.get('tag') == 'wieferich' or r['N'] * r['L'] * r['k_exact'] > (2e5 if quick else 1e6):
            continue
        p, a, d, m, c = r['p'], r['a'], r['d'], r['m'], r['c']
        pr = params(p, a, d, m, c)
        if pr['v0'] == 0 or pr['K'] == 0:
            continue                                   # v0 = 0: this is the theorem's witness
        N, K, L = pr['N'], pr['K'], pr['L']
        x0 = c * sum(pow(m, i, N) for i in range(K)) % N
        s0, s1 = tables(p, a, d, m, c)
        g = [1 if t == x0 else 0 for t in range(N)]
        for _ in range(K):
            g = D_apply(g, s0, s1, L)
        n += 1
        bad += (len(set(g)) <= 1)
    tally.add("Observation (unproved): point mass delta_{c[K]_m} on Z/p^a works also when a' < a", n, bad)


# ------------------------------------------------------------------------------ Appendix A
def poly_mod_cyclotomic_pp(coeffs, p, b):
    """Reduce sum_x coeffs[x] X^x (x in Z/p^b, X^{p^b} = 1) modulo Phi_{p^b}(X) = sum_{t<p} X^{t p^{b-1}}
    by exact polynomial division; returns the remainder (list of length phi(p^b))."""
    n = p ** b
    q = p ** (b - 1)
    deg = n - q                                          # deg Phi_{p^b} = phi(p^b)
    r = list(coeffs)
    for top in range(n - 1, deg - 1, -1):
        co = r[top]
        if co:
            # subtract co * X^{top-deg} * Phi(X); Phi has 1's at exponents t*q, t = 0..p-1
            base = top - deg
            for t in range(p):
                r[base + t * q] -= co
    assert not any(r[deg:])
    return r[:deg]


def check_appendixA(cases, tally, quick):
    """(A1) Gauss periods: for b >= 1, u a unit and H_b = <d mod p^b>,
         sum_{h in H_b} zeta_{p^b}^{u h} = 0  iff  b >= 2 and p | |H_b|   (exact division by Phi_{p^b});
       (A2) leading coefficient: for xi = p^{v0} u, D^K chi_xi - Pi(xi) chi_{m^K xi} is constant, with
         Pi(xi) = prod_{i<K} sum_{h in H} zeta^{m^i xi c h}, Pi(xi) != 0 -- checked modulo primes
         q = 1 mod N (a nonzero residue proves Pi(xi) != 0)."""
    n = bad = 0
    primes = [q for q in range(3, 30 if quick else 40) if all(q % t for t in range(2, q))]
    for p in primes:
        for b in range(1, 4 if p > 7 else 5):
            nb = p ** b
            if nb > 3000:
                continue
            for d in range(2, 40):
                if d % p == 0:
                    continue
                Lb = mult_order(d, p, b)
                Hb = [pow(d, t, nb) for t in range(Lb)]
                for u in (1, 2 if p != 2 else 3):
                    if u % p == 0:
                        continue
                    co = [0] * nb
                    for h in Hb:
                        co[u * h % nb] += 1
                    zero = not any(poly_mod_cyclotomic_pp(co, p, b))
                    n += 1
                    bad += (zero != (b >= 2 and Lb % p == 0))
    tally.add("Appendix A1: Gauss period over <d mod p^b> vanishes iff b >= 2 and p | ord_{p^b}(d)", n, bad)

    n = bad = 0
    for (p, a, d, m, c) in cases:
        pr = params(p, a, d, m, c)
        K, N, L, v0, e = pr['K'], pr['N'], pr['L'], pr['v0'], pr['e']
        if K == 0 or K * L * N > 2e5:
            continue
        # prime q = 1 mod N with a primitive N-th root of unity z
        q = N * 1000 + 1
        while not is_prime(q):
            q += N
        g0 = next(g for g in range(2, q) if all(pow(g, (q - 1) // f, q) != 1 for f in prime_factors(q - 1)))
        z = pow(g0, (q - 1) // N, q)
        s0, s1 = tables(p, a, d, m, c)
        H = [pow(d, t, N) for t in range(L)]
        for uu in (1, 2):
            if uu % p == 0:
                continue
            xi = p ** v0 * uu % N
            chi = [pow(z, xi * r % N, q) for r in range(N)]
            g = chi
            for _ in range(K):
                g0v = g
                for _ in range(L):
                    g0v = [(g0v[x] + g0v[y]) % q for x, y in zip(s0, s1)]
                g = [(x - y) % q for x, y in zip(g0v, g)]
            Pi = 1
            for i in range(K):
                Pi = Pi * sum(pow(z, pow(m, i, N) * xi * c * h % N, q) for h in H) % q
            lead = [Pi * pow(z, pow(m, K, N) * xi * r % N, q) % q for r in range(N)]
            diff = [(x - y) % q for x, y in zip(g, lead)]
            ok = len(set(diff)) == 1 and Pi != 0 and (pow(m, K, N) * xi) % N != 0
            n += 1
            bad += (not ok)
    tally.add("Appendix A2: D^K chi_xi = Pi(xi) chi_{m^K xi} + const with Pi(xi) != 0 (mod q = 1 mod N)", n, bad)


def is_prime(n):
    if n < 2:
        return False
    for t in range(2, math.isqrt(n) + 1):
        if n % t == 0:
            return False
    return True


def prime_factors(n):
    out, t = set(), 2
    while t * t <= n:
        while n % t == 0:
            out.add(t)
            n //= t
        t += 1
    if n > 1:
        out.add(n)
    return out


# ------------------------------------------------------------------------------ main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--quick', action='store_true')
    ap.add_argument('--procs', type=int, default=os.cpu_count() or 1)
    ap.add_argument('--budget', type=float, default=3e7,
                    help="max K*L*p^a' for the direct brute-force witness check of one case")
    args = ap.parse_args()
    t0 = time.time()
    R = load_results()
    cases = small_cases(R, maxN=125, maxL=60, limit=250 if args.quick else 900)
    tally = Tally()
    print(f"check_lower.py: {len(R)} certification cases loaded; {len(cases)} small lemma cases", flush=True)
    print("Lemmas:", flush=True)
    check_lemma1(cases, tally)
    check_lemma2(cases, tally)
    check_lemma3(cases, tally)
    check_lemma4(cases, tally)
    check_lemma5(cases, tally)
    check_lemma6(tally, args.quick)
    check_lemma7(cases, tally)
    check_lemma8(cases, tally)
    print("Main theorem (all certification cases):", flush=True)
    check_theorem(R, tally, args.procs, args.budget, args.quick)
    print("Proposition (exact characterization of class-indicator witnesses):", flush=True)
    check_characterization(cases, tally)
    print("Remarks:", flush=True)
    check_remarks(R, cases, tally, args.quick)
    print("Appendix A (second proof via characters):", flush=True)
    check_appendixA(cases, tally, args.quick)
    nbad = sum(1 for row in tally.rows if row[2])
    print(f"\n{'ALL OK' if nbad == 0 else 'FAILURES: ' + str(nbad)}  ({len(tally.rows)} check groups, "
          f"{time.time() - t0:.0f}s wall)")
    sys.exit(1 if nbad else 0)


if __name__ == '__main__':
    main()
