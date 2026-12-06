#!/usr/bin/env python3
# Copyright (c) Isak Paulo de Andrade Ruas. Independent re-derivation checks for the upper bound (Section 3).
"""
Independent checks of the upper-bound argument (Section 3 of the paper).
Written from scratch; shares no code with check_upper.py or certify.py.
Stdlib only; exact Python integers and Fractions; no floats decide anything.

What is checked (labels follow a longer write-up of the proof; see README for the map to the paper):
  A  Theorem 1.1 (upper half) directly: D^{kJ} e_x is constant for every basis vector, and the exact
     index (least k >= 1 with (P - 2I) D^k = 0, computed from (P-2I) without Proposition 2.3)
     is <= kJ.  Also the equality k_const == k_index (Proposition 2.3) and whether index == kJ.
     Edge families: e = a (m = 0 mod N), s = a (c = 0 mod N), d = 1 mod p, d = +-1,
     negative d, integer lifts with large w, p = 3, 5, 7, 11, 13.
  B  Lemma 2.2: T(b) = L1 p^{max(0,b-w)} with T computed by brute force, all units.
  C  Lemma 3.1 sweep (multiset of translates is a full fibre) and its b <= w failure.
  D  Lemma 3.2 and the remark after it via the exact fibre-constancy criterion on path measures,
     with the measure recursion cross-checked against itertools enumeration and P^L.
  E  Theorem 3.3 and its per-height refinement against the direct D matrix (independent of Psi).
  F  Corollary 5.1 restart identity with Fractions, including the e = a counterexample to
     the naive criterion "w + s <= e alone" (remark after Corollary 5.1).
  G  Remark 5.4(ii) weights (including w0 = 0, negative, W = 0).
  H  Proposition 6.1 multi-branch: random maps with (S); the stated counterexamples without (S);
     the d = 10, m = 3 mod 27 cases (Example 6.2).
  I  Remark 5.4(iii) (p = 2).
"""
import sys
import random
import itertools
from fractions import Fraction

random.seed(20261202)
FAIL = []
CNT = {}


def rec(tag, ok, info=""):
    c = CNT.setdefault(tag, [0, 0])
    c[0] += 1
    c[1] += bool(ok)
    if not ok and len(FAIL) < 60:
        FAIL.append((tag, info))


def vp_res(x, p, a):
    """min(v_p(x), a) computed on the residue mod p^a."""
    x %= p ** a
    if x == 0:
        return a
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def vp_int(x, p):
    if x == 0:
        return None  # infinity
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def order(d, M):
    if M == 1:
        return 1
    k, x = 1, d % M
    while x != 1:
        x = x * d % M
        k += 1
    return k


def ceil_div(x, y):
    return -((-x) // y)


INF = 10 ** 9


def params(p, a, d, m, c):
    N = p ** a
    L1 = order(d, p)
    wi = vp_int(d ** L1 - 1, p)
    w = INF if wi is None else wi
    e = vp_res(m, p, a)
    s = vp_res(c, p, a)
    kJ = ceil_div(min(a, w + s), e)
    # second form (only meaningful for w finite); w = INF -> ceil(a/e)
    kd = ceil_div(a, e) if w == INF else min(ceil_div(a, e), 1 + (w - 1 + s) // e)
    return dict(N=N, L=order(d, N), L1=L1, w=w, e=e, s=s, kJ=kJ, kdraft=kd)


def maps(p, a, d, m, c):
    N = p ** a
    lam = pow(d, -1, N)
    return [lam * r % N for r in range(N)], [lam * (m * r + c) % N for r in range(N)]


def P_apply(f, i0, i1):
    return [f[x] + f[y] for x, y in zip(i0, i1)]


def D_columns(N, i0, i1, L):
    cols = []
    for x in range(N):
        f = [0] * N
        f[x] = 1
        for _ in range(L):
            f = [f[u] + f[v] for u, v in zip(i0, i1)]
        f[x] -= 1
        cols.append(f)
    return cols  # cols[x] = D e_x


def matvec_cols(cols, v):
    N = len(v)
    out = [0] * N
    for x, vx in enumerate(v):
        if vx:
            col = cols[x]
            for r in range(N):
                out[r] += vx * col[r]
    return out


def is_const(f):
    return all(y == f[0] for y in f)


def in_V(f, p, j):
    if j <= 0:
        return is_const(f)
    q = p ** j
    return all(f[r] == f[r % q] for r in range(len(f)))


def level(f, p, a):
    for j in range(a + 1):
        if in_V(f, p, j):
            return j
    return a


def basis_F(p, a, h):
    N, q, q1 = p ** a, p ** h, p ** (h - 1)
    out = []
    for x in range(q1):
        for k in range(1, p):
            g = [0] * N
            for r in range(N):
                if r % q == x:
                    g[r] = 1
                elif r % q == x + k * q1:
                    g[r] = -1
            out.append(g)
    return out


def rho(h, e, H):
    return max(0, h - e * (1 + ceil_div(max(h - H, 0), e)))


def nu(h, e, H):
    return max(0, min(h, H) - e)


def kappa(h, e, H):
    return max(1, ceil_div(h, e) - ceil_div(max(h - H, 0), e))


STATS = {"index_eq_kJ": [0, 0], "rho_attained": [0, 0], "kappa_attained": [0, 0]}


# --------------------------------------------------------------------------- A + E
def full_case(p, a, d, m, c, lemma_E=True):
    pr = params(p, a, d, m, c)
    N, L, e, s, w, kJ = pr["N"], pr["L"], pr["e"], pr["s"], pr["w"], pr["kJ"]
    H = w + s
    rec("L7.3 kJ ceil form == second form", pr["kJ"] == pr["kdraft"], (p, a, d, m, c))
    i0, i1 = maps(p, a, d, m, c)
    cols = D_columns(N, i0, i1, L)
    # exact index from (P - 2I) directly: G_k = (P-2I) D^k e_x  (D and P commute)
    G = []
    for x in range(N):
        ex = [0] * N
        ex[x] = 1
        g = P_apply(ex, i0, i1)
        g[x] -= 2
        G.append(g)
    k_idx = None
    cur = G
    for k in range(1, a + 3):
        cur = [matvec_cols(cols, v) for v in cur]
        cur = [v for v in cur if any(v)]
        if not cur:
            k_idx = k
            break
    # least k with all columns of D^k constant
    k_const = None
    curc = [list(col) for col in cols]
    for k in range(1, a + 3):
        curc = [v for v in curc if not is_const(v)]
        if not curc:
            k_const = k
            break
        curc = [matvec_cols(cols, v) for v in curc]
    rec("ThmU index <= kJ", k_idx is not None and k_idx <= kJ, (p, a, d, m, c, k_idx, kJ))
    rec("ThmU D^kJ e_x constant", k_const is not None and k_const <= kJ, (p, a, d, m, c, k_const, kJ))
    rec("C7.5 k_index == k_const", k_idx == k_const, (p, a, d, m, c, k_idx, k_const))
    STATS["index_eq_kJ"][0] += 1
    STATS["index_eq_kJ"][1] += (k_idx == kJ)
    if k_idx != kJ:
        STATS.setdefault("index_ne_kJ", []).append((p, a, d, m, c, k_idx, kJ))
    if not lemma_E:
        return
    # Thm 7.1(a), Cor 7.4 on a basis of F_h, using the direct D matrix
    for h in range(1, a + 1):
        lv = 0
        kmax = 0
        for g in basis_F(p, a, h):
            Dg = matvec_cols(cols, g)
            lv = max(lv, level(Dg, p, a))
            k, v = 1, Dg
            while not is_const(v) and k <= a + 2:
                v = matvec_cols(cols, v)
                k += 1
            kmax = max(kmax, k)
        rh = rho(h, e, H)
        rec("T7.1a D F_h in V_rho(h)", lv <= rh, (p, a, d, m, c, h, lv, rh))
        STATS["rho_attained"][0] += 1
        STATS["rho_attained"][1] += (lv == rh)
        rec("C7.4 D^kappa F_h in V_0", kmax <= kappa(h, e, H), (p, a, d, m, c, h, kmax))
        STATS["kappa_attained"][0] += 1
        STATS["kappa_attained"][1] += (kmax == kappa(h, e, H))
    # Thm 7.1(b): D V_h in V_nu(h): V_h spanned by indicators of classes mod p^h
    for h in range(0, a + 1):
        q = p ** h
        lv = 0
        for x in range(q):
            f = [1 if r % q == x else 0 for r in range(N)]
            lv = max(lv, level(matvec_cols(cols, f), p, a))
        rec("T7.1b D V_h in V_nu(h)", lv <= nu(h, e, H), (p, a, d, m, c, h, lv))
    # Cor 7.4 max == kJ
    rec("C7.4 max kappa == kJ", max(kappa(h, e, H) for h in range(1, a + 1)) == kJ, (p, a, e, s, w))


# --------------------------------------------------------------------------- B
def check_T_formula():
    for p, a in [(3, 7), (5, 5), (7, 4), (11, 3), (13, 3), (3, 4)]:
        N = p ** a
        for d in list(range(1, N)) + [-1, -2, -8, -26, -80, N + 1, 2 * N + 1, 1 - N]:
            if d % p == 0:
                continue
            L1 = order(d, p)
            wi = vp_int(d ** L1 - 1, p)
            w = INF if wi is None else wi
            for b in range(1, a + 1):
                T = order(d, p ** b)
                rec("C4.2(i) T(b)", T == L1 * p ** max(0, b - w), (p, d, b))
    for p, d in [(1093, 2), (3511, 2)]:
        L1 = order(d, p)
        w = vp_int(d ** L1 - 1, p)
        rec("C4.2 Wieferich w>=2", w >= 2 and order(d, p * p) == L1, (p, d))
        rec("C4.2(i) T(3) Wieferich", pow(d, L1 * p ** max(0, 3 - w), p ** 3) == 1, (p, d))


# --------------------------------------------------------------------------- C + D
def path_measures(p, a, d, m, c, lmax, tmax):
    """hist[t][l] = n_{l,t} as a list over Z/N: Psi_l(t) g(r) = sum_b n(b) g(m^l r + b)."""
    N = p ** a
    cur = [[0] * N for _ in range(lmax + 1)]
    cur[0][0] = 1
    hist = [[list(v) for v in cur]]
    for t in range(tmax):
        g = pow(d, t, N) * c % N
        for l in range(lmax, 0, -1):
            src, dst = cur[l - 1], cur[l]
            for b, nb in enumerate(src):
                if nb:
                    dst[(m * b + g) % N] += nb
        hist.append([list(v) for v in cur])
    return hist


def measure_by_enumeration(p, a, d, m, c, l, t):
    N = p ** a
    out = [0] * N
    gam = [pow(d, u, N) * c % N for u in range(t)]
    for tup in itertools.combinations(range(t), l):
        b = 0
        for u in tup:  # word X_{g_{t1}} ... X_{g_{tl}}: beta = sum m^{l-k} gamma_k
            b = (m * b + gam[u]) % N
        out[b] += 1
    return out


def fibre_constant(vec, p, a, h):
    """projection of measure vec on Z/p^h is constant on fibres of Z/p^h -> Z/p^{h-1}."""
    q, q1 = p ** h, p ** (h - 1)
    proj = [0] * q
    for b, x in enumerate(vec):
        proj[b % q] += x
    return all(proj[y] == proj[y % q1] for y in range(q))


def check_sweep_and_periodicity(p, a, d, m, c):
    pr = params(p, a, d, m, c)
    N, L, e, s, w = pr["N"], pr["L"], pr["e"], pr["s"], pr["w"]
    # Lemma 3.1 and control
    for h in range(1, a + 1):
        b = h - s
        if b < 1:
            continue
        tau0 = order(d, p ** (b - 1))
        q, q1 = p ** h, p ** (h - 1)
        for t0 in range(L):
            tr = [pow(d, t0 + i * tau0, N) * c % q for i in range(p)]
            full = (sorted((x - tr[0]) % q for x in tr) == [k * q1 for k in range(p)])
            if b >= w + 1:
                rec("L5.1 sweep full fibre", full, (p, a, d, m, c, h, t0))
            else:
                rec("L5.1 control (b<=w) no sweep", not full, (p, a, d, m, c, h, t0))
    lmax = min(a + 1, 5)
    hist = path_measures(p, a, d, m, c, lmax, 2 * L)
    # cross-check measure recursion with enumeration (small t)
    for l in range(0, min(lmax, 4) + 1):
        for t in range(0, min(2 * L, 9) + 1):
            rec("Psi measure == enumeration", hist[t][l] == measure_by_enumeration(p, a, d, m, c, l, t),
                (p, a, d, m, c, l, t))
    # Sum_j Psi_j(L) = D on indicator basis
    if N <= 81:
        i0, i1 = maps(p, a, d, m, c)
        full_hist = path_measures(p, a, d, m, c, L, L) if L <= 30 else None
        if full_hist is not None:
            for x in random.sample(range(N), min(N, 6)):
                ex = [0] * N
                ex[x] = 1
                f = ex
                for _ in range(L):
                    f = P_apply(f, i0, i1)
                f[x] -= 1
                g = [0] * N
                for j in range(1, L + 1):
                    nj = full_hist[L][j]
                    mj = pow(m, j, N)
                    for r in range(N):
                        g[r] += sum(nb * ex[(mj * r + b) % N] for b, nb in enumerate(nj) if nb)
                rec("L2.3 D == sum_j Psi_j(L)", f == g, (p, a, d, m, c, x))
    # Lemma 3.2 periodicity and vanishing, boundary control
    for h in range(1, a + 1):
        b = h - s
        if b < 1:
            continue
        T = order(d, p ** b)
        for l in range(1, lmax + 1):
            star = h - s - (l - 1) * e
            per = all(fibre_constant([x - y for x, y in zip(hist[t + T][l], hist[t][l])], p, a, h)
                      for t in range(0, 2 * L - T + 1))
            if star >= w + 1:
                rec("L6.1 periodicity under (*)", per, (p, a, d, m, c, h, l))
                rec("P6.2 Psi_l(L) F_h = 0", fibre_constant(hist[L][l], p, a, h), (p, a, d, m, c, h, l))
            elif star == w:
                STATS.setdefault("L6.1 boundary fails", [0, 0])
                STATS["L6.1 boundary fails"][0] += 1
                STATS["L6.1 boundary fails"][1] += (not per)


# --------------------------------------------------------------------------- F
def restart_check(p, a, d, m, c):
    pr = params(p, a, d, m, c)
    N, L = pr["N"], pr["L"]
    i0, i1 = maps(p, a, d, m, c)
    # stationary pi of Q = P/2 on functions: pi^T Q = pi^T, i.e. pi(y) = sum_{r: i0[r]=y} pi(r)/2 + ...
    # power iteration is float-free with Fractions but slow; solve exactly by Gaussian elimination.
    A = [[Fraction(0)] * N for _ in range(N)]
    for r in range(N):
        A[i0[r]][r] += Fraction(1, 2)
        A[i1[r]][r] += Fraction(1, 2)
    for y in range(N):
        A[y][y] -= 1
    A.append([Fraction(1)] * N)
    rhs = [Fraction(0)] * N + [Fraction(1)]
    M = [row + [v] for row, v in zip(A, rhs)]
    rows, col, piv = len(M), 0, []
    rr = 0
    for col in range(N):
        pv = next((i for i in range(rr, rows) if M[i][col] != 0), None)
        if pv is None:
            continue
        M[rr], M[pv] = M[pv], M[rr]
        inv = 1 / M[rr][col]
        M[rr] = [x * inv for x in M[rr]]
        for i in range(rows):
            if i != rr and M[i][col] != 0:
                fct = M[i][col]
                M[i] = [x - fct * y for x, y in zip(M[i], M[rr])]
        piv.append(col)
        rr += 1
    pi = [Fraction(0)] * N
    for i, cc in enumerate(piv):
        pi[cc] = M[i][N]
    ok_all = True
    for x in range(N):
        f = [Fraction(0)] * N
        f[x] = Fraction(1)
        g = f
        for _ in range(L):
            g = [(g[u] + g[v]) / 2 for u, v in zip(i0, i1)]
        two = Fraction(1, 2 ** L)
        rhs_v = [two * f[r] + (1 - two) * pi[x] for r in range(N)]
        ok_all &= (g == rhs_v)
    return ok_all


# --------------------------------------------------------------------------- G
def weights_check(p, a, d, m, c, w0, w1):
    pr = params(p, a, d, m, c)
    N, L, kJ = pr["N"], pr["L"], pr["kJ"]
    i0, i1 = maps(p, a, d, m, c)
    W = w0 + w1
    okc, okz = True, True
    for x in range(N):
        f = [0] * N
        f[x] = 1
        g = (lambda v: [w0 * v[u] + w1 * v[vv] for u, vv in zip(i0, i1)])(f)
        g = [y - W * z for y, z in zip(g, f)]
        v = f
        for _ in range(kJ):
            h = v
            for _ in range(L):
                h = [w0 * h[u] + w1 * h[vv] for u, vv in zip(i0, i1)]
            v = [y - w0 ** L * z for y, z in zip(h, v)]
        okc &= is_const(v)
        for _ in range(kJ):
            h = g
            for _ in range(L):
                h = [w0 * h[u] + w1 * h[vv] for u, vv in zip(i0, i1)]
            g = [y - w0 ** L * z for y, z in zip(h, g)]
        okz &= not any(g)
    return okc and okz


# --------------------------------------------------------------------------- H
def multi_index(p, a, d, branches, kmax=8):
    """branches: (m_i, c_i) contracting; plus identity branch (1, 0); all weights 1."""
    N = p ** a
    lam = pow(d, -1, N)
    L = order(d, N)
    idx = [[lam * r % N for r in range(N)]] + [[lam * (mm * r + cc) % N for r in range(N)] for mm, cc in branches]
    W = len(idx)

    def P(f):
        return [sum(f[ix[r]] for ix in idx) for r in range(N)]
    best_idx, best_const = 0, 0
    for x in range(N):
        f = [0] * N
        f[x] = 1
        g = P(f)
        g[x] -= W
        k = 0
        while any(g):
            h = g
            for _ in range(L):
                h = P(h)
            g = [u - v for u, v in zip(h, g)]
            k += 1
            if k > kmax:
                break
        best_idx = max(best_idx, k)
        v, k = f, 0
        while not is_const(v):
            h = v
            for _ in range(L):
                h = P(h)
            v = [u - z for u, z in zip(h, v)]
            k += 1
            if k > kmax:
                break
        best_const = max(best_const, k)
    return best_idx, best_const


def multi_kstar(p, a, d, branches):
    L1 = order(d, p)
    wi = vp_int(d ** L1 - 1, p)
    w = INF if wi is None else wi
    es = [(vp_res(mm, p, a), vp_res(cc, p, a)) for mm, cc in branches]
    S = all(si < ei + sj for ei, si in es for _, sj in es)
    h, k = a, 0
    while h > 0:
        h = max(0, max(min(h, w + si) - ei for ei, si in es))
        k += 1
    return S, k


# --------------------------------------------------------------------------- driver
def main():
    quick = "--quick" in sys.argv
    check_T_formula()
    cases = []
    # exhaustive small: p=3 a<=3, p=5 a<=2, p=7 a=2
    for p, a in [(3, 1), (3, 2), (3, 3), (5, 2), (7, 2)]:
        N = p ** a
        ms = sorted({p, 2 * p, p * p % N, 0, N, p ** (a + 1)} - set())
        cs = sorted({0, 1, 2, p, 2 * p, p * p % N, N - 1, N, p ** (a - 1)})
        for d in range(1, N):
            if d % p == 0:
                continue
            for m in ms:
                for c in cs:
                    cases.append((p, a, d, m, c))
    # sampled: p=3 a=4, p=5 a=3, p=11, 13 a=2
    for p, a, n in [(3, 4, 260 if not quick else 40), (5, 3, 60 if not quick else 10),
                    (11, 2, 40 if not quick else 8), (13, 2, 30 if not quick else 6)]:
        N = p ** a
        units = [d for d in range(1, N) if d % p]
        for _ in range(n):
            d = random.choice(units)
            m = random.choice([p, 2 * p, p * p, p ** 3, 0, p * random.randrange(1, p ** (a - 1))]) % N
            c = random.choice([0, 1, p, p * p, random.randrange(N)])
            cases.append((p, a, d, m, c))
    # hand-picked hostile integer lifts and signs (w large, d = +-1, negative d, e > a as integer)
    hostile = [(3, 3, 10, 3, 1), (3, 3, 28, 3, 1), (3, 3, -1, 3, 1), (3, 3, 1, 3, 1), (3, 3, -26, 3, 1),
               (3, 3, 26, 3, 1), (3, 3, 26, 9, 3), (3, 4, 28, 3, 1), (3, 4, 82, 3, 1), (3, 4, 80, 3, 1),
               (3, 4, 26, 3, 27), (3, 4, 28, 9, 3), (3, 4, 10, 81 * 5, 1), (3, 4, 2, 3, 81 * 7),
               (3, 4, 8, 3, 9), (5, 3, 7, 5, 1), (5, 3, 57, 5, 1), (5, 3, 26, 5, 5), (5, 3, -1, 25, 1),
               (7, 2, 19, 7, 1), (7, 2, 18, 7, 7), (3, 2, 8, 0, 3), (3, 2, 8, 9, 3), (3, 5, 2, 3, 1),
               (3, 5, 10, 3, 1), (3, 5, 28, 9, 1), (3, 5, 26, 3, 3)]
    cases += hostile
    seen = set()
    for (p, a, d, m, c) in cases:
        key = (p, a, d % p ** a if d > 0 else d, m % p ** a, c % p ** a)
        if key in seen:
            continue
        seen.add(key)
        full_case(p, a, d, m, c, lemma_E=(p ** a <= 125))
        if p ** a <= 81 or (p, a, d, m, c) in hostile:
            check_sweep_and_periodicity(p, a, d, m, c)
    # F: restart identity in every case with min(a, w+s) <= e (N <= 27), incl. the e = a example
    nrest = 0
    for (p, a, d, m, c) in cases:
        pr = params(p, a, d, m, c)
        if p ** a <= 27 and min(a, pr["w"] + pr["s"]) <= pr["e"] and nrest < 120:
            rec("C8.1 restart identity", restart_check(p, a, d, m, c), (p, a, d, m, c))
            nrest += 1
    pr = params(3, 2, 8, 0, 3)
    rec("C8.1 naive criterion counterexample: w+s>e yet restart",
        pr["w"] + pr["s"] > pr["e"] and restart_check(3, 2, 8, 0, 3), pr)
    # G: weights
    for (p, a, d, m, c) in random.sample([x for x in cases if x[0] ** x[1] <= 81], 40):
        for w0, w1 in [(1, 2), (0, 1), (2, -1), (1, -1), (-3, 5), (5, 0)]:
            rec("C8.4 weights", weights_check(p, a, d, m, c, w0, w1), (p, a, d, m, c, w0, w1))
    # H: multi-branch
    for (d, br) in [(4, [(6, 3), (3, 1)]), (5, [(6, 3), (3, 1)]), (7, [(6, 3), (3, 1)]),
                    (4, [(3, 3), (3, 2)]), (5, [(3, 3), (3, 2)]), (7, [(3, 3), (3, 2)])]:
        S, ks = multi_kstar(3, 4, d, br)
        ki, kc = multi_index(3, 4, d, br)
        STATS.setdefault("T8.5 counterexamples (d,br,S,k*,index,k_const)", []).append((d, br, S, ks, ki, kc))
    ct = [7, 4, 1, 8, 5, 2, 19, 16, 13]
    rnd = [19, 7, 2, 11, 11, 13, 4, 16, 11]
    for name, sh in [("collatz-type", ct), ("random", rnd)]:
        br = [(3, x) for x in sh]
        S, ks = multi_kstar(3, 3, 10, br)
        ki, kc = multi_index(3, 3, 10, br)
        STATS.setdefault("T8.5 d=10 mod 27 (name,S,k*,index)", []).append((name, S, ks, ki))
        rec("T8.5 bound d=10", S and ki <= ks, (name, ks, ki))
    nS, nviol = 0, 0
    for _ in range(150 if not quick else 30):
        p, a = random.choice([(3, 2), (3, 3), (3, 4), (5, 2), (5, 3), (7, 2)])
        N = p ** a
        d = random.choice([x for x in range(1, N) if x % p])
        nb = random.randint(1, 3)
        br = [(p ** random.randint(1, a) * random.choice([1, 2, 4]) % N,
               p ** random.randint(0, a) * random.choice([1, 2]) % N) for _ in range(nb)]
        S, ks = multi_kstar(p, a, d, br)
        ki, kc = multi_index(p, a, d, br)
        if S:
            nS += 1
            rec("T8.5 bound under (S)", ki <= ks and kc <= ks, (p, a, d, br, ks, ki, kc))
            rec("T8.5 k_index == k_const (gen. eigenspace)", ki == kc, (p, a, d, br, ki, kc))
        else:
            nviol += (ki > ks)
    STATS["T8.5 random: (S) cases, non-(S) exceeding bound"] = (nS, nviol)
    # I: p = 2
    p2 = []
    for a in (3, 4, 5):
        N = 2 ** a
        for d in range(1, N, 2):
            for m in (2, 4, 6, 8 % N, 0):
                for c in (1, 2, 3, 4, 0):
                    pr = params(2, a, d, m, c)
                    i0, i1 = maps(2, a, d, m, c)
                    k, _ = multi_index(2, a, d, [(m, c)])
                    if d % 4 == 1:
                        rec("R8.6 p=2, d=1 mod 4: index <= kJ", k <= pr["kJ"], (a, d, m, c, k, pr["kJ"]))
                    elif k > pr["kJ"]:
                        p2.append((a, d, m, c, k, pr["kJ"]))
    STATS["R8.6 d=3 mod 4 naive formula exceeded (count, first)"] = (len(p2), p2[:3])
    k, _ = multi_index(2, 4, 3, [(2, 1)])
    STATS["R8.6 stated example a=4,d=3,m=2,c=1 index"] = k
    # report
    width = max(len(t) for t in CNT)
    allok = True
    for t, (n, ok) in CNT.items():
        print(f"  {t:<{width}}  {ok:>7} / {n:<7} {'OK' if ok == n else 'FAIL'}")
        allok &= (ok == n)
    for k, v in STATS.items():
        if k == "index_ne_kJ":
            print(f"  {k}: {len(v)} cases, first {v[:8]}")
        else:
            print(f"  {k}: {v}")
    for f in FAIL:
        print("FAIL", f)
    print("ALL OK" if allok else "SOME CHECKS FAILED")


if __name__ == "__main__":
    main()
