#!/usr/bin/env python3
"""Independent exact check of the paper's claims on a representative sample.

Author: Isak Paulo de Andrade Ruas.

Setting: p odd prime, N = p^a, p does not divide d, p divides m, and
    (P f)(r) = f(d^{-1} r) + f(d^{-1} (m r + c))   on functions Z/N -> Z.
Let L = ord_N(d), e = min(v_p(m), a), s = min(v_p(c), a), L1 = ord_p(d),
w = v_p(d^{L1} - 1). Theorem 1.1 of the paper: for every c, the least k >= 1
with (P - 2I)(P^L - I)^k = 0 is
    k_J = min(ceil(a/e), 1 + floor((w - 1 + s)/e)) = ceil(min(a, w + s)/e).

This script shares no code with certify.py, check_upper.py, check_lower.py or
independent_*.py. Everything is exact integer (or Fraction) arithmetic; no floats.
The index is computed from the full N x N integer matrix of (P - 2I), multiplied on
the left by D = P^L - I until it vanishes (no use of the level filtration, of
Fourier analysis, or of the "constant image" reformulation).

Checks:
  [1] index = k_J on named cases (paper table) and on a seeded random sample;
  [2] the explicit lower-bound witness of Theorem 4.2 (two values, gap C);
  [3] the unconditional characteristic polynomial (Newton identities, exact);
  [4] the Collatz restart identity P^L - I = (2^L - 1) 1 pi^T, exact, a = 1..4;
  [5] branch weights (w0, w1): index of (P_w - W I)(P_w^L - w0^L I)^k;
  [6] the multi-branch shift dependence (d = 10, m = 3 mod 27);
  [7] Wieferich arithmetic for 1093 and 3511 (orders and w; formula level only);
  [8] c = 0 mod N (Proposition 4.3): index = ceil(a/e), also for p = 2;
  [9] p = 2 (Remark 5.4(iii)): index = k_J for d = 1 mod 4, index >= k_J always;
 [10] weighted characteristic polynomial (Remark 5.4(ii));
 [11] Collatz: pi is the law of Syrac(Z/3^a), a = 2, 3; the corrected Tao congruence;
 [12] multi-branch upper bound (Proposition 6.1) on seeded random maps satisfying (S);
 [13] the minimal polynomial of Theorem 4.5, (x - W) prod_i (x^{L_{g_i}} - w0^{L_{g_i}}): it
      annihilates P and, for every n | L, stops doing so when one factor Phi_n is removed
      (also c = 0, m = 0, d = +-1, weights, and p = 2 with d = 1 mod 4 or c = 0).
 [14] the two examples modulo 9 of the Introduction: Collatz (d = 2) and d = 10, m = 3, c = 1
      (invariants, index, minimal and characteristic polynomials, rows of P^6 - I,
      (P - I)^2 f = f(4), Jordan blocks at 1 from ranks).

Run: python3 code/verify.py   (about 15 s)
"""
import random
import sys
import time
from fractions import Fraction


# ---------------------------------------------------------------- arithmetic
def vp_mod(x, p, a):
    """min(v_p(x), a) for x read modulo p^a (v_p(0) := a)."""
    x %= p ** a
    k = 0
    while k < a and x % p == 0:
        x //= p
        k += 1
    return k


def order(d, n):
    d %= n
    x, L = d, 1
    while x != 1:
        x = x * d % n
        L += 1
    return L


def params(p, a, d, m, c, need_L=True):
    N = p ** a
    e = vp_mod(m, p, a)
    s = vp_mod(c, p, a)
    L1 = order(d, p)
    wa = vp_mod(pow(d, L1, N) - 1, p, a)  # min(w, a): all that matters
    L = order(d, N) if need_L else None
    kJ = min(-(-a // e), 1 + (wa - 1 + s) // e)
    assert kJ == -(-min(a, wa + s) // e)  # the two forms agree (Section 1)
    return dict(N=N, e=e, s=s, L1=L1, wa=wa, L=L, kJ=kJ)


# ---------------------------------------------------------------- operators
def maps(p, a, d, branches):
    """branches: list of (weight, mult, shift). Returns list of (weight, table)."""
    N = p ** a
    lam = pow(d, -1, N)
    return [(wt, [lam * (mu * r + c) % N for r in range(N)]) for wt, mu, c in branches]


def left_P(M, mp):
    """Matrix of P o A from the matrix M of A: row r = sum_i w_i * row(phi_i(r))."""
    N = len(M)
    if len(mp) == 2 and mp[0][0] == 1 and mp[1][0] == 1:
        t0, t1 = mp[0][1], mp[1][1]
        return [[x + y for x, y in zip(M[t0[r]], M[t1[r]])] for r in range(N)]
    out = []
    for r in range(N):
        row = [0] * N
        for wt, t in mp:
            src = M[t[r]]
            row = [x + wt * y for x, y in zip(row, src)]
        out.append(row)
    return out


def is_zero(M):
    return all(not any(row) for row in M)


def exact_index(p, a, d, branches, kmax=12):
    """Least k >= 1 with (P - W I)(P^L - w0^L I)^k = 0, from the full integer matrix."""
    N = p ** a
    mp = maps(p, a, d, branches)
    W = sum(wt for wt, _ in mp)
    w0L = mp[0][0] ** order(d, N)
    L = order(d, N)
    I = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
    PI = left_P(I, mp)
    M = [[x - (W if i == j else 0) for j, x in enumerate(row)] for i, row in enumerate(PI)]
    k = 0
    while not is_zero(M):
        if k >= kmax:
            return None
        H = M
        for _ in range(L):
            H = left_P(H, mp)
        M = [[x - w0L * y for x, y in zip(hr, mr)] for hr, mr in zip(H, M)]
        k += 1
    return max(k, 1)


def apply_vec(f, mp):
    N = len(f)
    return [sum(wt * f[t[r]] for wt, t in mp) for r in range(N)]


# ---------------------------------------------------------------- checks
FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("  FAIL:", msg)


NAMED = [
    # (p, a, d, m, c, expected k)   -- expected values from Theorem 1.1
    (3, 1, 2, 3, 1, 1), (3, 2, 2, 3, 1, 1), (3, 3, 2, 3, 1, 1), (3, 4, 2, 3, 1, 1),
    (3, 2, 8, 3, 1, 2),      # LTE defect mod 9 (w = 2)
    (3, 2, 10, 3, 1, 2),     # d = 1 mod 9
    (3, 2, 2, 3, 3, 2),      # 3x+3 mod 9 (s = 1)
    (5, 2, 7, 5, 1, 2),      # d = 7 mod 25: 7^4 = 2401 = 1 mod 25 (w = 2)
    (3, 4, 26, 3, 1, 3),
    (3, 4, 26, 9, 1, 2),
    (3, 4, 80, 9, 1, 2),
    (3, 4, 2, 3, 27, 4),     # defect from the shift valuation alone (w = 1, s = 3)
    (3, 5, 82, 3, 1, 4),     # w = 4
    (3, 5, 2, 3, 81, 5),     # w = 1, s = 4
    (3, 2, 8, 0, 3, 1),      # e = a (m = 0 mod 9): restart although w + s > e
    (3, 3, 4, 27, 1, 1),     # e = a
    (5, 3, 1, 5, 1, 3),      # d = 1 (w = infinity): k = ceil(a/e)
    (5, 3, 26, 5, 1, 2),     # 26 = 1 mod 25: w = 2
    (7, 2, 18, 7, 1, 2),     # 18^3 = 5832 = 1 mod 49: w = 2
    (7, 2, 2, 7, 1, 1),
]


def sample(seed=20261202, count=300):
    R = random.Random(seed)
    out = []
    pool = [(3, 2), (3, 3), (3, 4), (3, 5), (5, 2), (5, 3), (7, 2), (7, 3), (11, 2), (13, 2)]
    while len(out) < count:
        p, a = R.choice(pool)
        N = p ** a
        d = R.choice([x for x in range(1, N) if x % p])
        d = pow(d, p ** R.randint(0, a - 1), N)  # raise w by lifting the exponent
        e = a if R.random() < 0.15 else R.randint(1, a - 1) if a > 1 else 1
        m = (p ** e * R.choice([u for u in range(1, p) if u % p])) % N
        s = R.randint(0, a - 1)
        c = (p ** s * R.choice([u for u in range(1, p * p) if u % p])) % N
        if order(d, N) > 60 or (N > 125 and order(d, N) > 12):
            continue
        out.append((p, a, d, m, c))
    return out


def test_index():
    print("[1] exact index vs k_J")
    n = 0
    for p, a, d, m, c, exp in NAMED:
        P = params(p, a, d, m, c)
        k = exact_index(p, a, d, [(1, 1, 0), (1, m, c)])
        check(P["kJ"] == exp, f"formula {p,a,d,m,c}: k_J={P['kJ']} expected {exp}")
        check(k == P["kJ"], f"index {p,a,d,m,c}: exact={k} k_J={P['kJ']}")
        n += 1
    dist = {}
    naive_wrong = 0
    for p, a, d, m, c in sample():
        P = params(p, a, d, m, c)
        k = exact_index(p, a, d, [(1, 1, 0), (1, m, c)])
        check(k == P["kJ"], f"index {p,a,d,m,c}: exact={k} k_J={P['kJ']}")
        dist[k] = dist.get(k, 0) + 1
        naive_wrong += k != -(-a // P["e"])
        n += 1
    print(f"  {n} cases, random-sample k distribution {dict(sorted(dist.items()))}")
    # negative controls: the test is sensitive to the w, s term and to the prime 2
    print(f"  control: exact index != ceil(a/e) in {naive_wrong} sampled cases")
    check(naive_wrong > 0, "control: ceil(a/e) never wrong (sample too weak)")
    k2 = exact_index(2, 3, 3, [(1, 1, 0), (1, 2, 1)])
    print(f"  control: p = 2, (a,d,m,c) = (3,3,2,1): exact index {k2}, naive formula 1")
    check(k2 == 2, "control: p = 2 example")


def test_witness(cases):
    """Theorem 4.2: f = 1_{x0 + p^{a'} Z}, x0 = c(1 + m + ... + m^{K-1}).
    D^K f takes exactly two values, gap C = L^{K-|I|} (L/L1)^{|I|}, I = {i < K : ie < a''}."""
    print("[2] explicit lower-bound witness")
    n = 0
    for p, a, d, m, c in cases:
        P = params(p, a, d, m, c)
        K = P["kJ"] - 1
        if K == 0:
            continue
        N, e, s, L, L1 = P["N"], P["e"], P["s"], P["L"], P["L1"]
        a1 = min(a, P["wa"] + s)
        a2 = a1 - s
        x0 = c * sum(m ** i for i in range(K)) % p ** a1
        f = [1 if (r - x0) % p ** a1 == 0 else 0 for r in range(N)]
        mp = maps(p, a, d, [(1, 1, 0), (1, m, c)])
        g = f
        for _ in range(K):
            h = g
            for _ in range(L):
                h = apply_vec(h, mp)
            g = [x - y for x, y in zip(h, g)]
        vals = sorted(set(g))
        nI = sum(1 for i in range(K) if i * e < a2)
        C = L ** (K - nI) * (L // L1) ** nI
        check(len(vals) == 2 and vals[1] - vals[0] == C,
              f"witness {p,a,d,m,c}: values {vals[:3]} expected gap {C}")
        pg = apply_vec(g, mp)
        check(any(x - 2 * y for x, y in zip(pg, g)), f"witness {p,a,d,m,c}: (P-2I)D^K f = 0")
        n += 1
    print(f"  {n} witnesses checked")


def polymul(A, B):
    out = [0] * (len(A) + len(B) - 1)
    for i, x in enumerate(A):
        if x:
            for j, y in enumerate(B):
                out[i + j] += x * y
    return out


def test_charpoly():
    """det(xI - P) = (x - 2) prod_{j=1..a} (x^{L_j} - 1)^{phi(p^j)/L_j},  L_j = ord_{p^j}(d)."""
    print("[3] unconditional characteristic polynomial")
    cases = [(3, 2, 2, 3, 1), (3, 2, 8, 3, 1), (3, 3, 26, 3, 1), (3, 3, 2, 9, 3), (3, 3, 4, 0, 1),
             (5, 2, 7, 5, 1), (5, 2, 2, 5, 3), (7, 2, 18, 7, 1), (3, 4, 2, 3, 1), (3, 4, 26, 9, 2)]
    for p, a, d, m, c in cases:
        N = p ** a
        mp = maps(p, a, d, [(1, 1, 0), (1, m, c)])
        M = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
        tr = []
        for _ in range(N):
            M = left_P(M, mp)
            tr.append(sum(M[i][i] for i in range(N)))
        # Newton identities: elementary symmetric e_k of the eigenvalues
        el = [Fraction(1)]
        for k in range(1, N + 1):
            acc = Fraction(0)
            for i in range(1, k + 1):
                acc += (-1) ** (i - 1) * el[k - i] * tr[i - 1]
            el.append(acc / k)
        got = [int((-1) ** k * el[k]) for k in range(N + 1)]  # coeffs, highest degree first
        check(all(x.denominator == 1 for x in el), f"charpoly {p,a,d,m,c}: non-integral")
        pred = [1, -2]  # highest degree first
        for j in range(1, a + 1):
            Lj = order(d, p ** j)
            phi = p ** j - p ** (j - 1)
            fac = [1] + [0] * (Lj - 1) + [-1]
            for _ in range(phi // Lj):
                pred = polymul(pred, fac)
        check(got == pred, f"charpoly {p,a,d,m,c}: mismatch")
    print(f"  {len(cases)} characteristic polynomials (degree up to 81)")


def test_collatz_restart():
    """Collatz (p,d,m,c) = (3,2,3,1): P^L - I = (2^L - 1) 1 pi^T with pi stationary, a = 1..4."""
    print("[4] Collatz restart identity (exact)")
    for a in range(1, 5):
        N = 3 ** a
        L = order(2, N)
        check(L == 2 * 3 ** (a - 1), f"collatz a={a}: L != phi(3^a)")
        mp = maps(3, a, 2, [(1, 1, 0), (1, 3, 1)])
        M = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
        for _ in range(L):
            M = left_P(M, mp)
        D = [[x - (1 if i == j else 0) for j, x in enumerate(row)] for i, row in enumerate(M)]
        ell = D[0]
        check(all(row == ell for row in D), f"collatz a={a}: rows of P^L - I differ")
        check(sum(ell) == 2 ** L - 1, f"collatz a={a}: row sum")
        pi = [Fraction(x, 2 ** L - 1) for x in ell]
        # left 2-eigenvector of P: (pi^T P)(j) = sum_r pi(r) P[r][j] = 2 pi(j)
        Pm = left_P([[1 if i == j else 0 for j in range(N)] for i in range(N)], mp)
        left = [sum(pi[r] * Pm[r][j] for r in range(N)) for j in range(N)]
        check(left == [2 * x for x in pi], f"collatz a={a}: pi not stationary")
        check(all(pi[r] == 0 for r in range(0, N, 3)) and all(x > 0 for i, x in enumerate(pi) if i % 3),
              f"collatz a={a}: support of pi")
        if a == 2:
            print("  a=2: 63 * pi =", [int(x * 63) for x in pi])
    print("  a = 1..4 exact")


def test_weights():
    print("[5] branch weights")
    n = 0
    for p, a, d, m, c, _ in NAMED[:14]:
        if p ** a > 81:
            continue
        P = params(p, a, d, m, c)
        for w0, w1 in [(2, 3), (3, 1)]:
            k = exact_index(p, a, d, [(w0, 1, 0), (w1, m, c)])
            check(k == P["kJ"], f"weights {w0,w1} {p,a,d,m,c}: {k} vs {P['kJ']}")
            n += 1
    print(f"  {n} weighted cases agree with k_J")


def test_multibranch():
    print("[6] multi-branch shift dependence, d = 10, m = 3 mod 27")
    ct = [7, 4, 1, 8, 5, 2, 19, 16, 13]
    rnd = [19, 7, 2, 11, 11, 13, 4, 16, 11]
    # Example 6.2: the first vector is a genuine generalized Collatz map (3i + c_i = 0 mod 10);
    # the second takes the residue 1 three times mod 10, so no assignment makes it a map
    check(all((3 * i + c) % 10 == 0 for i, c in enumerate(ct, 1)), "Ex 6.2: first vector not a map")
    check(sorted(c % 10 for c in rnd) != sorted((-3 * i) % 10 for i in range(1, 10)),
          "Ex 6.2: second vector is a map")
    k1 = exact_index(3, 3, 10, [(1, 1, 0)] + [(1, 3, c) for c in ct])
    k2 = exact_index(3, 3, 10, [(1, 1, 0)] + [(1, 3, c) for c in rnd])
    print(f"  Collatz-type shifts: k = {k1};  other unit shifts: k = {k2}")
    check((k1, k2) == (1, 2), "multi-branch example")
    # hypothesis (S) of the multi-branch upper bound cannot be dropped: k* = 2, exact 3
    for d in (4, 5, 7):
        for br in ([(1, 6, 3), (1, 3, 1)], [(1, 3, 3), (1, 3, 2)]):
            k = exact_index(3, 4, d, [(1, 1, 0)] + br)
            check(k == 3, f"(S)-violating map d={d} {br}: exact {k}, expected 3")
    print("  (S)-violating maps, p=3, a=4, d in {4,5,7}: exact index 3 > k* = 2 (6 maps)")


def test_wieferich():
    print("[7] Wieferich arithmetic (formula level)")
    for p, Lexp in [(1093, 364), (3511, 1755)]:
        L1 = order(2, p)
        L = order(2, p * p)
        x = pow(2, L1) - 1
        w = 0
        while x % p == 0:
            x //= p
            w += 1
        check((L1, L, w) == (Lexp, Lexp, 2), f"{p}: L1={L1} L={L} w={w}")
        for a in (2, 3, 4):
            check(params(p, a, 2, p, 1, need_L=False)["kJ"] == 2, f"{p}: k_J != 2 at a={a}")
        check(pow(2, p - 1, p ** 3) != 1, f"{p}: 2^(p-1) = 1 mod p^3")
        print(f"  p={p}: ord_p 2 = ord_p^2 2 = {L}, w = {w} (2^(p-1) != 1 mod p^3), "
              f"so k_J = min(a, 2) = 2 for a >= 2")
    # a non-Wieferich control: p = 5, d = 2: w = 1, k_J = 1 for every a
    check(all(params(5, a, 2, 5, 1)["kJ"] == 1 for a in range(1, 6)), "p=5 control")


def ceil_div(x, y):
    return -(-x // y)


def test_czero():
    """Proposition 4.3: for c = 0 mod N the index is ceil(a/e), for every prime p."""
    print("[8] c = 0 mod N")
    n = 0
    for p, a in [(3, 2), (3, 3), (5, 2), (7, 2), (2, 3), (2, 4)]:
        N = p ** a
        for d in range(1, N):
            if d % p == 0 or order(d, N) > 24:
                continue
            for e in range(1, a + 1):
                for c in (0, 2 * N):
                    k = exact_index(p, a, d, [(1, 1, 0), (1, p ** e % N, c)])
                    check(k == ceil_div(a, e), f"c=0 {p,a,d,e,c}: index {k} != ceil(a/e)")
                    n += 1
    print(f"  {n} cases, index = ceil(a/e)")


def test_p2():
    """Remark 5.4(iii): p = 2, w = v_2(d - 1). Index = k_J if d = 1 mod 4; index >= k_J always."""
    print("[9] p = 2")
    n = over = 0
    for a in range(2, 5):
        N = 2 ** a
        for d in range(1, N, 2):
            for e in range(1, a + 1):
                for s in range(a):
                    for cu in (1, 3):
                        c = (2 ** s * cu) % N
                        P = params(2, a, d, 2 ** e % N, c)
                        k = exact_index(2, a, d, [(1, 1, 0), (1, 2 ** e % N, c)])
                        if d % 4 == 1:
                            check(k == P["kJ"], f"p=2 {a,d,e,c}: index {k} != k_J {P['kJ']}")
                        check(k >= P["kJ"], f"p=2 {a,d,e,c}: index {k} < k_J {P['kJ']}")
                        over += k > P["kJ"]
                        n += 1
    check(over > 0, "p=2 control: upper bound never fails for d = 3 mod 4")
    print(f"  {n} cases; index > k_J in {over} cases, all with d = 3 mod 4")


def charpoly_frac(M):
    """Characteristic polynomial (highest degree first) by Newton identities, exact."""
    N = len(M)
    B = [row[:] for row in M]
    tr = []
    for _ in range(N):
        tr.append(sum(B[i][i] for i in range(N)))
        B = [[sum(B[i][k] * M[k][j] for k in range(N)) for j in range(N)] for i in range(N)]
    el = [Fraction(1)]
    for k in range(1, N + 1):
        el.append(sum((-1) ** (i - 1) * el[k - i] * tr[i - 1] for i in range(1, k + 1)) / k)
    return [(-1) ** k * el[k] for k in range(N + 1)]


def test_weighted_charpoly():
    """det(xI - P_w) = (x - W) prod_j (x^{L_j} - w0^{L_j})^{phi(p^j)/L_j}, W = w0 + w1."""
    print("[10] weighted characteristic polynomial")
    n = 0
    for p, a, d, m, c in [(3, 2, 2, 3, 1), (3, 2, 8, 3, 1), (3, 2, 8, 0, 3), (5, 2, 7, 5, 1),
                          (2, 3, 3, 2, 1), (3, 2, 2, 3, 0)]:
        N = p ** a
        for w0, w1 in [(Fraction(2), Fraction(3)), (Fraction(-1), Fraction(5, 2)), (Fraction(0), Fraction(4))]:
            M = [[Fraction(0)] * N for _ in range(N)]
            for wt, tab in maps(p, a, d, [(w0, 1, 0), (w1, m, c)]):
                for r in range(N):
                    M[r][tab[r]] += wt
            pred = [Fraction(1), -(w0 + w1)]
            for j in range(1, a + 1):
                Lj = order(d, p ** j)
                fac = [Fraction(1)] + [Fraction(0)] * (Lj - 1) + [-(w0 ** Lj)]
                for _ in range((p ** j - p ** (j - 1)) // Lj):
                    pred = polymul(pred, fac)
            check(charpoly_frac(M) == pred, f"weighted charpoly {p,a,d,m,c} {w0,w1}")
            n += 1
    print(f"  {n} weighted characteristic polynomials")


def test_syracuse():
    """pi (Collatz chain mod 3^a) is the law of Syrac(Z/3^a) = sum_{i<=a} 3^{i-1} 2^{-(g_1+..+g_i)},
    g_i iid with P(g = k) = 2^{-k}; and 2^{2*3^{n-2}} = 1 + 3^{n-1} mod 3^n."""
    print("[11] Syracuse law and Tao congruence")
    for a in (2, 3):
        N, L = 3 ** a, 2 * 3 ** (a - 1)
        geo = [Fraction(0)] * L  # law of g mod L (exact geometric series)
        for k in range(1, L + 1):
            geo[k % L] += Fraction(2 ** L, 2 ** k * (2 ** L - 1))
        inv2 = pow(2, -1, N)
        dist = {(0, 0): Fraction(1)}
        for i in range(1, a + 1):
            nd = {}
            for (S, X), pr in dist.items():
                for g, q in enumerate(geo):
                    S2 = (S + g) % L
                    X2 = (X + 3 ** (i - 1) * pow(inv2, S2, N)) % N
                    nd[(S2, X2)] = nd.get((S2, X2), 0) + pr * q
            dist = nd
        law = [Fraction(0)] * N
        for (_, X), pr in dist.items():
            law[X] += pr
        mp = maps(3, a, 2, [(1, 1, 0), (1, 3, 1)])
        left = [sum(law[r] for r in range(N) for _, tab in mp if tab[r] == j) / 2 for j in range(N)]
        check(sum(law) == 1 and left == law, f"Syrac law a={a} not stationary")
        if a == 2:
            check([x * 63 for x in law] == [0, 8, 16, 0, 11, 4, 0, 2, 22], "63 Syrac(Z/9)")
    for n in range(2, 10):
        check(pow(2, 2 * 3 ** (n - 2), 3 ** n) == (1 + 3 ** (n - 1)) % 3 ** n, f"Tao congruence n={n}")
    print("  Syrac(Z/9), Syrac(Z/27) are the stationary laws; congruence n = 2..9")


def test_multi_upper(seed=20261203, count=40):
    """Proposition 6.1: under (S), index <= k*, k* = number of iterates of nu* from a to 0."""
    print("[12] multi-branch upper bound under (S)")
    R = random.Random(seed)
    n = 0
    while n < count:
        p, a = R.choice([(3, 3), (3, 4), (5, 2), (5, 3), (7, 2)])
        N = p ** a
        d = R.choice([x for x in range(1, N) if x % p])
        if order(d, N) > 30:
            continue
        br = []
        for _ in range(R.randint(1, 3)):
            m = p ** R.randint(1, a) * R.randint(1, p - 1) % N
            c = p ** R.randint(0, a) * R.randint(1, p - 1) % N
            br.append((R.choice([1, 2, -1]), m, c))
        es = [(vp_mod(m, p, a), vp_mod(c, p, a)) for _, m, c in br]
        if not all(s1 < e1 + s2 for e1, s1 in es for _, s2 in es):
            continue
        wa = vp_mod(pow(d, order(d, p), N) - 1, p, a)
        h, ks = a, 0
        while h > 0:
            h = max(0, max(min(h, wa + s) - e for e, s in es))
            ks += 1
        k = exact_index(p, a, d, [(1, 1, 0)] + br)
        check(k is not None and k <= max(ks, 1), f"multi {p,a,d,br}: index {k} > k* {ks}")
        n += 1
    print(f"  {n} random (S)-maps, index <= k*")


# ---------------------------------------------------------------- minimal polynomial
def pdiv(A, B):
    """Exact division of integer polynomials (coefficient lists, low to high; B monic)."""
    A = A[:]
    Q = [0] * (len(A) - len(B) + 1)
    for i in range(len(A) - len(B), -1, -1):
        q = A[i + len(B) - 1]
        Q[i] = q
        for j, y in enumerate(B):
            A[i + j] -= q * y
    assert not any(A)
    return Q


_CYCLO = {}


def cyclo(n):
    if n not in _CYCLO:
        P = [-1] + [0] * (n - 1) + [1]
        for k in range(1, n):
            if n % k == 0:
                P = pdiv(P, cyclo(k))
        _CYCLO[n] = P
    return _CYCLO[n]


def minpoly_defect(p, a, d, m, c, w0=1, w1=1):
    """None if (x - W) prod_{i=0}^{K} (x^{L_{g_i}} - w0^{L_{g_i}}) is the minimal polynomial of
    P_w (g_0 = a, g_i = a' - i e, a' = min(a, w + s)); otherwise a description of the failure.
    Polynomials in P are applied to every basis vector by Horner's rule (exact integers)."""
    N = p ** a
    mp = maps(p, a, d, [(w0, 1, 0), (w1, m, c)])
    Q = params(p, a, d, m, c)
    wa = Q["wa"] if pow(d, Q["L1"], N) != 1 else 2 * a  # d^{L1} = 1 mod N: w >= a, treat as infinite
    ap = min(a, wa + Q["s"])
    Ls = [Q["L"]] + [order(d, p ** (ap - i * Q["e"])) if ap - i * Q["e"] >= 1 else None
                     for i in range(1, Q["kJ"])]
    assert None not in Ls
    basis = [[int(i == j) for j in range(N)] for i in range(N)]

    def horner(poly, f):
        res = [0] * N
        for co in reversed(poly):
            res = apply_vec(res, mp)
            if co:
                res = [x + co * y for x, y in zip(res, f)]
        return res

    def annihilates(polys):
        for f in basis:
            g = f
            for q in polys:
                g = horner(q, g)
            if any(g):
                return False
        return True

    def binom(M):
        return [-(w0 ** M)] + [0] * (M - 1) + [1]

    if not annihilates([[-(w0 + w1), 1]] + [binom(M) for M in Ls]):
        return "the product does not annihilate P"
    for n in range(1, Ls[0] + 1):
        if Ls[0] % n:
            continue
        phi = cyclo(n)
        phi = [co * w0 ** (len(phi) - 1 - i) for i, co in enumerate(phi)]  # w0^deg Phi_n(x / w0)
        idx = next(i for i, M in enumerate(Ls) if M % n == 0)
        red = [[-(w0 + w1), 1]] + [pdiv(binom(M), phi) if i == idx else binom(M) for i, M in enumerate(Ls)]
        if annihilates(red):
            return f"still annihilates after removing one factor Phi_{n}"
    return None


def test_minpoly(seed=20261205):
    """Theorem 4.5 (and its weighted and p = 2 versions in Remark 5.4)."""
    print("[13] minimal polynomial (Theorem 4.5)")
    R = random.Random(seed)
    cases = [(3, 2, 8, 3, 1), (3, 3, 8, 3, 1), (3, 3, 26, 3, 1), (3, 4, 26, 3, 1), (3, 4, 26, 9, 1),
             (3, 4, 2, 3, 27), (3, 3, 2, 3, 9), (3, 3, 10, 3, 3), (3, 3, 2, 3, 1), (3, 3, 1, 3, 1),
             (3, 3, 26, 3, 0), (3, 2, 8, 0, 3), (5, 2, 6, 5, 1), (5, 2, 7, 5, 5), (7, 2, 8, 7, 1),
             (7, 2, 18, 7, 0)]
    for p, a in ((3, 2), (3, 3), (5, 2)):
        N = p ** a
        for _ in range(25):
            d = R.choice([x for x in range(1, N) if x % p])
            m = p ** R.randint(1, a) * R.randint(1, p - 1) % N
            c = R.choice([0, 1, 2, p, p * p % N, R.randrange(N)])
            cases.append((p, a, d, m, c))
    n = 0
    for t in cases:
        r = minpoly_defect(*t)
        check(r is None, f"minimal polynomial {t}: {r}")
        n += 1
    nw = 0
    for t in [(3, 2, 8, 3, 1), (3, 3, 8, 3, 1), (3, 3, 2, 3, 9), (5, 2, 6, 5, 1)]:
        for w0, w1 in ((2, 3), (1, 2), (3, -1)):
            r = minpoly_defect(*t, w0=w0, w1=w1)
            check(r is None, f"weighted minimal polynomial {t} {w0, w1}: {r}")
            nw += 1
    n2 = 0
    for a in (2, 3, 4):
        N = 2 ** a
        for d in range(1, N, 2):
            for m in sorted({0, 2, 4 % N, 6 % N}):
                for c in (0, 1, 2):
                    if d % 4 == 1 or c == 0:
                        r = minpoly_defect(2, a, d, m, c)
                        check(r is None, f"minimal polynomial p=2 {a, d, m, c}: {r}")
                        n2 += 1
    print(f"  {n} cases, {nw} weighted, {n2} with p = 2")


# ---------------------------------------------------------------- the examples modulo 9
def test_intro_examples():
    """Section 1, examples modulo 9: (p,a,d,m,c) = (3,2,2,3,1) and (3,2,10,3,1)."""
    print("[14] the two examples modulo 9 (Introduction)")
    N = 9
    I = [[int(i == j) for j in range(N)] for i in range(N)]

    def mat(d, m, c):
        return left_P(I, maps(3, 2, d, [(1, 1, 0), (1, m, c)]))

    def mul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(N)) for j in range(N)] for i in range(N)]

    def ev(poly, P):  # poly: integer coefficients, highest degree first (Horner)
        R = [[0] * N for _ in range(N)]
        for co in poly:
            R = mul(R, P)
            R = [[x + co * I[i][j] for j, x in enumerate(row)] for i, row in enumerate(R)]
        return R

    def prod(*fs):
        out = [1]
        for f in fs:
            out = polymul(out, f)
        return out

    def rank(A):
        A = [[Fraction(x) for x in row] for row in A]
        r = 0
        for col in range(N):
            piv = next((i for i in range(r, N) if A[i][col]), None)
            if piv is None:
                continue
            A[r], A[piv] = A[piv], A[r]
            for i in range(N):
                if i != r and A[i][col]:
                    q = A[i][col] / A[r][col]
                    A[i] = [x - q * y for x, y in zip(A[i], A[r])]
            r += 1
        return r

    def minpoly_ok(P, factors):
        """prod(factors) annihilates P and no product with one factor removed does."""
        if any(map(any, ev(prod(*factors), P))):
            return False
        return all(any(map(any, ev(prod(*(factors[:i] + factors[i + 1:])), P)))
                   for i in range(len(factors)))

    X2, X1, P1, P2, P3, P6 = [1, -2], [1, -1], [1, 1], [1, 1, 1], [1, -1, 1], [1, 0, 0, 0, 0, 0, -1]
    # (i) Collatz modulo 9
    Q = params(3, 2, 2, 3, 1)
    check(pow(2, -1, N) == 5 and (Q["e"], Q["s"], Q["L1"], Q["wa"], Q["L"], Q["kJ"]) == (1, 0, 2, 1, 6, 1),
          "Collatz mod 9: invariants")
    P = mat(2, 3, 1)
    check(all(P[r] == [int(j == 5 * r % N) + int(j == 5 * (3 * r + 1) % N) for j in range(N)]
              for r in range(N)), "Collatz mod 9: (Pf)(r) = f(5r) + f(5(3r+1))")
    check(exact_index(3, 2, 2, [(1, 1, 0), (1, 3, 1)]) == 1, "Collatz mod 9: index")
    D = ev(P6, P)
    check(all(row == [0, 8, 16, 0, 11, 4, 0, 2, 22] for row in D), "Collatz mod 9: rows of P^6 - I")
    check(not any(map(any, ev(prod(X2, P6), P))), "Collatz mod 9: (P - 2I)(P^6 - I) != 0")
    check(minpoly_ok(P, [X2, X1, P1, P2, P3]), "Collatz mod 9: minimal polynomial")
    check(charpoly_frac(P) == prod(X2, [1, 0, -1], P6), "Collatz mod 9: characteristic polynomial")
    check(rank(D) == 1 and rank(ev(X1, P)) == 9 - 2, "Collatz mod 9: diagonalizable at 1")
    # (ii) d = 10, m = 3, c = 1 modulo 9
    Q = params(3, 2, 10, 3, 1)
    check(pow(10, -1, N) == 1 and (Q["e"], Q["s"], Q["L1"], Q["wa"], Q["L"], Q["kJ"]) == (1, 0, 1, 2, 1, 2),
          "d = 10 mod 9: invariants")
    P = mat(10, 3, 1)
    D = ev(X1, P)
    check(D == [[int(j == (3 * r + 1) % N) for j in range(N)] for r in range(N)], "d = 10: P - I = X_1")
    check(exact_index(3, 2, 10, [(1, 1, 0), (1, 3, 1)]) == 2, "d = 10: index")
    check(all(row == [int(j == 4) for j in range(N)] for row in mul(D, D)), "d = 10: (P - I)^2 f = f(4)")
    check(any(map(any, ev(prod(X2, X1), P))) and not any(map(any, ev(prod(X2, X1, X1), P))),
          "d = 10: (P - 2I)(P - I) != 0 = (P - 2I)(P - I)^2")
    check(minpoly_ok(P, [X2, X1, X1]), "d = 10: minimal polynomial (x - 2)(x - 1)^2")
    check(charpoly_frac(P) == prod(X2, *[X1] * 8), "d = 10: characteristic polynomial")
    check((rank(D), rank(mul(D, D))) == (3, 1), "d = 10: ranks of P - I, (P - I)^2")
    print("  Collatz mod 9: minpoly (x-2)(x^6-1), charpoly (x-2)(x^2-1)(x^6-1), rows of P^6 - I = 63 pi")
    print("  d = 10 mod 9: minpoly (x-2)(x-1)^2, charpoly (x-2)(x-1)^8, (P - I)^2 f = f(4),"
          " blocks at 1: 2 x 2, 4 x 1")


def main():
    t = time.time()
    test_index()
    test_witness([x[:5] for x in NAMED] + sample())
    test_charpoly()
    test_collatz_restart()
    test_weights()
    test_multibranch()
    test_wieferich()
    test_czero()
    test_p2()
    test_weighted_charpoly()
    test_syracuse()
    test_multi_upper()
    test_minpoly()
    test_intro_examples()
    dt = time.time() - t
    if FAIL:
        print(f"FAILED: {len(FAIL)} checks ({dt:.1f} s)")
        sys.exit(1)
    print(f"ALL OK ({dt:.1f} s)")


if __name__ == "__main__":
    main()
