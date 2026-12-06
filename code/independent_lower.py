#!/usr/bin/env python3
# Copyright (c) Isak Paulo de Andrade Ruas. Independent re-derivation checks for the lower bound (Section 4).
# Stdlib only, exact integers. Written independently of check_lower.py: P is applied only through
# its definition Pf(r) = f(d^-1 r) + f(d^-1 (m r + c)); P^L is L literal applications of P; D_1 is
# built from the explicit words with exactly one tau (not from the closed form in eq. (4)).
import random
import sys
import time
from math import gcd

random.seed(20261202)


def vp(x, p):
    if x == 0:
        return 10 ** 9
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def order(d, n):
    if n == 1:
        return 1
    x, k = d % n, 1
    while x != 1:
        x = x * d % n
        k += 1
    return k


def params(p, a, d, m, c):
    N = p ** a
    e = a if m % N == 0 else vp(m, p)
    s = vp(c % N, p)
    assert s < a and d % p and m % p == 0
    L = order(d, N)
    L1 = order(d, p)
    w = vp(d ** L1 - 1, p)          # exact integer, may be "infinite" (10**9) for d = +-1
    kJ = min(-(-a // e), 1 + (min(w, 10 ** 6) - 1 + s) // e)
    ap = min(a, w + s)
    K = kJ - 1
    return dict(N=N, e=e, s=s, L=L, L1=L1, w=w, kJ=kJ, ap=ap, app=ap - s, K=K, v0=a - ap)


def maps(p, b, d, m, c):
    n = p ** b
    lam = pow(d, -1, n)
    sig = [lam * r % n for r in range(n)]
    tau = [lam * (m * r + c) % n for r in range(n)]
    return sig, tau


def P(f, sig, tau):
    return [f[sig[r]] + f[tau[r]] for r in range(len(f))]


def D(f, sig, tau, L):
    g = f
    for _ in range(L):
        g = P(g, sig, tau)
    return [x - y for x, y in zip(g, f)]


def is_const(g):
    return all(x == g[0] for x in g)


def exact_index(p, a, d, m, c, kmax):
    """Least k>=1 with (P-2I)D^k = 0, by exact integer columns (all rows of D^k equal)."""
    N = p ** a
    sig, tau = maps(p, a, d, m, c)
    L = order(d, N)
    F = [[1 if r == x else 0 for x in range(N)] for r in range(N)]   # F[r][x] = (D^k e_x)(r)
    for k in range(1, kmax + 1):
        G = F
        for _ in range(L):
            G = [[u + v for u, v in zip(G[sig[r]], G[tau[r]])] for r in range(N)]
        F = [[u - v for u, v in zip(G[r], F[r])] for r in range(N)]
        if all(F[r] == F[0] for r in range(N)):
            return k
    return None


def D1_words(p, b, d, m, c, L):
    """D_1 as an explicit list of affine maps phi_u (words with exactly one tau), computed by composition."""
    n = p ** b
    lam = pow(d, -1, n)
    res = []
    for t in range(L):
        # word u with u_{t+1} = 1: apply sigma t times, tau, sigma L-1-t times
        def phi(r, t=t):
            for _ in range(t):
                r = lam * r % n
            r = lam * (m * r + c) % n
            for _ in range(L - 1 - t):
                r = lam * r % n
            return r
        res.append([phi(r) for r in range(n)])
    return res


def D1(f, words):
    n = len(f)
    return [sum(f[w[r]] for w in words) for r in range(n)]


def T_level(p, b, d, m, K, e):
    """T^(b) as a set together with the number of index tuples hitting each point (Lemma 4.1)."""
    n = p ** b
    Hb = sorted({pow(d, t, n) for t in range(order(d, n))})
    I = [i for i in range(K) if i * e < b]
    sums = {0: 1}
    for i in I:
        mi = pow(m, i, n)
        new = {}
        for z, cnt in sums.items():
            for h in Hb:
                y = (z + mi * h) % n
                new[y] = new.get(y, 0) + cnt
        sums = new
    return sums, Hb, I


class Tally:
    def __init__(self):
        self.rows = []

    def add(self, name, n, bad, note=''):
        self.rows.append((name, n, bad, note))
        print(f"  [{'OK ' if bad == 0 else 'BAD'}] {name}: {n} checks, {bad} failures {note}", flush=True)


def gen_cases(limitN, count):
    cases = set()
    plist = [(3, 1), (3, 2), (3, 3), (3, 4), (5, 1), (5, 2), (5, 3), (7, 1), (7, 2), (11, 1), (11, 2), (13, 2)]
    plist = [(p, a) for p, a in plist if p ** a <= limitN]
    # exhaustive over d for the smallest moduli, random elsewhere; include edge values deliberately
    for p, a in plist:
        N = p ** a
        units = [x for x in range(1, N) if x % p]
        edge_d = [1, N - 1, 1 + p, 1 + p ** (a - 1) if a >= 2 else 1, -1, -(N + 1)]
        ms = [p, 2 * p, p * p, N, 2 * N, 0, -p, p ** (a - 1) if a >= 2 else p, p ** a * 7]
        cs = [1, -1, p, p ** (a - 1), 2 * p ** (a - 1), N + 1, -p, 3]
        for _ in range(count):
            d = random.choice(units + edge_d)
            if d % p == 0:
                continue
            m = random.choice(ms + [p * random.randrange(1, N)])
            c = random.choice(cs + [random.randrange(-N, N)])
            if vp(c % N, p) >= a:
                continue
            cases.add((p, a, d, m, c))
    return sorted(cases)


def main():
    quick = '--quick' in sys.argv
    t0 = time.time()
    T = Tally()

    # ---------------------------------------------------------------- exact index >= k_J on small moduli
    cases = gen_cases(125 if not quick else 49, 120 if not quick else 30)
    print(f"{len(cases)} random/edge cases", flush=True)
    n = bad = 0
    eq = 0
    hist = {}
    for (p, a, d, m, c) in cases:
        pr = params(p, a, d, m, c)
        if pr['N'] * pr['N'] * pr['L'] * (pr['kJ'] + 1) > 6e6:
            continue
        kex = exact_index(p, a, d, m, c, -(-a // pr['e']))
        n += 1
        if kex is None or kex < pr['kJ']:
            bad += 1
            print("   LOWER BOUND VIOLATION", (p, a, d, m, c), pr, kex)
        eq += (kex == pr['kJ'])
        hist[(pr['kJ'], kex)] = hist.get((pr['kJ'], kex), 0) + 1
    T.add("exact index (P-2I)D^k=0 by full integer matrix, k_* >= k_J", n, bad,
          f"(k_*==k_J in {eq}/{n}; (k_J,k_*) histogram {dict(sorted(hist.items()))})")

    # ---------------------------------------------------------------- lemma-by-lemma, witness, Prop F
    nl7 = bl7 = nl8 = bl8 = nl4 = bl4 = nW = bW = nF = bF = nS = bS = 0
    for (p, a, d, m, c) in cases:
        pr = params(p, a, d, m, c)
        K, ap, app, e, s, L, L1, w = pr['K'], pr['ap'], pr['app'], pr['e'], pr['s'], pr['L'], pr['L1'], pr['w']
        if K < 1:
            continue
        Mp = p ** ap
        if Mp * L * (K + 1) * max(L, 1) > 4e6:
            continue
        # Lemma 4.1 for every b <= min(w, a)
        for b in range(1, min(w, a) + 1):
            sums, Hb, I = T_level(p, b, d, m, K, e)
            nl7 += 1
            ok = len(Hb) == L1 and all(v == 1 for v in sums.values())
            fib = {}
            for z in sums:
                fib[z % p ** (b - 1)] = fib.get(z % p ** (b - 1), 0) + 1
            ok = ok and max(fib.values()) <= L1 < p
            bl7 += (not ok)
        # Theorem 4.2 proof step and eq. (4) at level a', D_1 from explicit words
        sig, tau = maps(p, ap, d, m, c)
        words = D1_words(p, ap, d, m, c, L)
        sums, Hb, I = T_level(p, app, d, m, K, e)
        Tset = set(sums)
        C = L ** (K - len(I)) * (L // L1) ** len(I)
        cT = {c * t % Mp for t in Tset}
        for x0 in range(Mp):
            f = [1 if r == x0 else 0 for r in range(Mp)]
            g1 = f
            g = f
            for _ in range(K):
                g1 = D1(g1, words)
                g = D(g, sig, tau, L)
            Omega = [1 if (x0 - pow(m, K, Mp) * r) % Mp in cT else 0 for r in range(Mp)]
            nl8 += 1
            bl8 += (g1 != [C * o for o in Omega])
            nl4 += 1
            diff = [u - v for u, v in zip(g, g1)]
            bl4 += not (is_const(diff) and is_const(D(g, sig, tau, L)))
            # Prop F.3 iff criterion, class indicator and difference witness
            crit = any((x0 - c * t) % p ** (K * e) == 0 for t in Tset)
            h = [u - 2 * v for u, v in zip(P(g, sig, tau), g)]
            f2 = [0] * Mp
            f2[x0] += 1
            f2[(x0 + p ** (ap - 1)) % Mp] -= 1
            g2 = f2
            for _ in range(K):
                g2 = D(g2, sig, tau, L)
            h2 = [u - 2 * v for u, v in zip(P(g2, sig, tau), g2)]
            nF += 1
            bF += (any(h) != crit) or (any(h2) != crit)
        # Theorem 4.2: witness (a), (b) and random pairs satisfying (*)
        lamb = []
        mK = pow(m, K, Mp)
        um = (m // p ** e)
        xa = c * sum(m ** i for i in range(K)) % Mp
        pairs = [(xa, 0)]
        Hfull = sorted({pow(d, t, p ** a) for t in range(L)})
        for h in Hfull[:3]:
            y = c * h * pow(1 - m, -1, Mp) % Mp
            pairs.append((y, y))
        for _ in range(3):
            t = sum(m ** i * random.choice(Hfull) for i in range(K))
            r0 = random.randrange(Mp)
            pairs.append(((mK * r0 + c * t) % Mp, r0))
        delta = p ** (ap - K * e - 1)
        for (x0, r0) in pairs:
            f = [1 if r == x0 else 0 for r in range(Mp)]
            g = f
            for _ in range(K):
                g = D(g, sig, tau, L)
            vals = sorted(set(g))
            rj = [(r0 + j * delta) % Mp for j in range(p)]
            nlow = sum(1 for r in rj if g[r] == vals[0])
            h = [u - 2 * v for u, v in zip(P(g, sig, tau), g)]
            nW += 1
            ok = (len(vals) == 2 and vals[1] - vals[0] == C and g[r0] == vals[1]
                  and nlow >= p - L1 and any(h))
            bW += not ok
            if not ok:
                print("   WITNESS FAIL", (p, a, d, m, c), x0, r0, vals, C)
            # the same witness on Z/p^a itself, small only
            N = p ** a
            if N * L * K <= 3e5:
                S0, S1 = maps(p, a, d, m, c)
                F = [1 if r % Mp == x0 else 0 for r in range(N)]
                G = F
                for _ in range(K):
                    G = D(G, S0, S1, L)
                nS += 1
                bS += not any(u - 2 * v for u, v in zip(P(G, S0, S1), G))
    T.add("Lemma 4.1 (|H_b| = L1, Sigma injective, fiber bound <= L1 < p) for all b <= min(w,a)", nl7, bl7)
    T.add("Theorem 4.2 step (D_1^K 1_{x0+p^a'Z} = C 1_Omega, D_1 from explicit one-tau words)", nl8, bl8)
    T.add("Eq. (4) (D^K f - D_1^K f and D^{K+1} f constant on F_v0)", nl4, bl4)
    T.add("Prop F.3 iff criterion, class indicator and difference witness, every x0", nF, bF)
    T.add("Theorem 4.2 items 1-3 for witnesses (a), (b) [3 h's], 3 random (*)-pairs", nW, bW)
    T.add("Theorem 4.2 witness lifted to Z/p^a: (P-2I)D^K f != 0", nS, bS)

    # ---------------------------------------------------------------- hostile hidden cases, targeted
    print("targeted hidden cases", flush=True)
    hidden = [
        (3, 2, 8, 3, 1), (3, 3, 8, 3, 1), (3, 4, 80, 3, 1), (3, 4, 80, 9, 1), (3, 4, 80, 9, 3),
        (3, 4, -1, 3, 1), (3, 4, 1, 3, 1), (3, 4, 1, 3, 27), (3, 4, 1, 9, 1), (3, 3, 1, 3, 9),
        (3, 4, 4, 3, 1), (3, 4, 10, 3, 1), (3, 4, 28, 3, 1), (3, 4, 28, 3, 9), (3, 4, 2, 81, 1),
        (3, 4, 2, 0, 1), (3, 4, 2, 162, 5), (3, 4, 2, 27, 1), (3, 4, 26, 27, 1), (3, 4, 2, 3, 27),
        (3, 4, 2, 3, -27), (5, 3, 7, 5, 1), (5, 3, 7, 25, 1), (5, 3, 57, 5, 1), (5, 3, 1, 5, 25),
        (5, 3, 124, 5, 1), (5, 3, 126, 5, 5), (7, 2, 18, 7, 1), (7, 2, 19, 7, 1), (7, 2, 30, 7, 3),
        (11, 2, 3, 11, 1), (11, 2, 3, 11, 2), (11, 2, 3, 11, 11), (13, 2, 19, 13, 1),
        (3, 5, 80, 3, 1), (3, 5, 82, 3, 1), (3, 5, 2, 3, 81),
    ]
    nh = bh = 0
    for (p, a, d, m, c) in hidden:
        pr = params(p, a, d, m, c)
        if pr['N'] ** 2 * pr['L'] * (pr['kJ'] + 1) > 3e7:
            continue
        kex = exact_index(p, a, d, m, c, -(-a // pr['e']))
        nh += 1
        bh += (kex < pr['kJ'])
        print(f"    {(p, a, d, m, c)}: e={pr['e']} s={pr['s']} L={pr['L']} L1={pr['L1']} "
              f"w={'inf' if pr['w'] > 10**6 else pr['w']} k_J={pr['kJ']} k_*={kex}", flush=True)
    T.add("hidden cases (p=3, d=+-1, d=1 mod p, m=0 mod N, e>=a, large s, negative c): k_* >= k_J", nh, bh)

    # ---------------------------------------------------------------- p = 2 (Remark 5.4(iii))
    n2 = b2 = 0
    up = 0
    for a in range(1, 6):
        N = 2 ** a
        for d in range(1, N, 2):
            for m in [2, 4, 6, N]:
                for c in [1, 3, 2, 6]:
                    if vp(c % N, 2) >= a:
                        continue
                    pr = params(2, a, d, m, c)
                    kex = exact_index(2, a, d, m, c, -(-a // pr['e']))
                    n2 += 1
                    b2 += (kex < pr['kJ'])
                    up += (kex > pr['kJ'])
    T.add("p = 2: k_* >= k_J (Remark 5.4(iii))", n2, b2, f"(k_* > k_J in {up} of {n2})")
    pr = params(2, 3, 3, 2, 1)
    k23 = exact_index(2, 3, 3, 2, 1, 3)
    T.add("Remark 5.4(iii) example (2,3,3,2,1): k_J = 1, k_* = 2", 1, int(not (pr['kJ'] == 1 and k23 == 2)))

    # ---------------------------------------------------------------- C3 / Wieferich arithmetic
    bad = 0
    for p, L in [(1093, 364), (3511, 1755)]:
        bad += order(2, p) != L
        bad += pow(2, L, p * p) != 1
        bad += order(2, p * p) != L
        pr = params(p, 2, 2, p, 1)
        bad += not (pr['kJ'] == 2 and pr['L1'] == L and pr['w'] >= 2)
    pr = params(1093, 2, 3, 1093, 1093)
    bad += not (pr['L1'] == 7 and pr['w'] == 1 and pr['L'] == 7651 and pr['kJ'] == 2 and pr['app'] == 1)
    T.add("C3 / table arithmetic: ord_p(2), ord_p^2(2), w, k_J for 1093, 3511; (1093,2,3,1093,1093)", 1, bad)

    # ---------------------------------------------------------------- Appendix A exactly in Z[x]/Phi_{p^a}
    def red(poly, p, a):
        # reduce mod Phi_{p^a}(x) = sum_{t<p} x^{t p^{a-1}}: monic, degree phi; exact ints
        q = p ** (a - 1)
        deg = q * (p - 1)
        poly = poly[:]
        for i in range(len(poly) - 1, deg - 1, -1):
            co = poly[i]
            if co:
                poly[i] = 0
                for t in range(p - 1):            # x^deg = -sum_{t<p-1} x^{t q}
                    poly[i - deg + t * q] -= co
        return poly[:deg]

    def mul(A, B, p, a):
        N = p ** a
        out = [0] * (2 * len(A))
        for i, x in enumerate(A):
            if x:
                for j, y in enumerate(B):
                    if y:
                        out[i + j] += x * y
        return red(out, p, a)

    nA = bA = 0
    for (p, a, d, m, c) in cases[::3]:
        pr = params(p, a, d, m, c)
        K = pr['K']
        if K < 1 or p == 2:
            continue
        N = p ** a
        H = sorted({pow(d, t, N) for t in range(pr['L'])})
        for u in [1, 2 if 2 % p else 1]:
            xi = p ** pr['v0'] * u % N
            prod = None
            for i in range(K):
                z = pow(m, i, N) * xi * c % N
                G = [0] * N
                for h in H:
                    G[z * h % N] += 1
                G = red(G, p, a)
                prod = G if prod is None else mul(prod, G, p, a)
            nA += 1
            bA += not any(prod)
    T.add("Appendix A2: Pi(xi) != 0 exactly in Z[x]/Phi_{p^a}", nA, bA)

    print(f"done in {time.time() - t0:.0f}s; failures: {sum(r[2] for r in T.rows)}")


if __name__ == '__main__':
    main()
