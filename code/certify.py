#!/usr/bin/env python3
# Copyright (c) Isak Paulo de Andrade Ruas. Certification sweep for Theorem 1.1 (exact arithmetic, stdlib only).
"""
Certification sweep for Theorem 1.1 (the index theorem).

Setting.  p odd prime, N = p^a, d a unit mod N, m with e = v_p(m) >= 1 (capped at a),
c with s = v_p(c) < a.  Branch weights (w0, w1), positive integers (default (1, 1)):

    P f(r) = w0 f(d^{-1} r) + w1 f(d^{-1}(m r + c)),   W = w0 + w1,
    L = ord_N(d),  w = v_p(d^{ord_p d} - 1),  D = P^L - w0^L I.

Claim (weights (1,1)): the least k >= 1 with (P - W I) D^k = 0 is
    k_J = min(ceil(a/e), 1 + floor((w - 1 + s)/e)).

METHOD A (all cases, exact): Fourier-chain reduction.
  With chi_xi(r) = zeta^{xi r} (zeta a primitive N-th root of unity) and
  P^L f(r) = sum_{j,beta} n_j(beta) w0^{L-j} w1^j f(m^j r + beta)   (since d^L = 1 mod N),
  where n_j(beta) counts the words of length L with j letters "branch 1" whose composite
  affine map has translation part beta, one gets
      D chi_xi = sum_{j>=1} w0^{L-j} w1^j nhat_j(xi) chi_{m^j xi},  nhat_j(xi) = sum_beta n_j(beta) zeta^{xi beta}.
  So D maps the m-chain  xi, m xi, m^2 xi, ..., 0  into itself, strictly lower-triangularly
  on the nonzero frequencies.  Because W is a simple eigenvalue with eigenvector the constants
  (W > w0 = |every other eigenvalue|), (P - W I) D^k = 0  iff  for every xi != 0 the
  nonzero-frequency part of D^k chi_xi vanishes  iff  A_xi^k e_0 = 0 for the J x J strictly
  lower-triangular chain matrix A_xi.  Galois conjugation zeta -> zeta^u maps A_xi to A_{u xi},
  so xi = p^v (v = 0..a-1) suffice.  Entries are computed exactly in the integral group ring
  Z[Z/N] (n_j by an exact big-integer DP); an element g of Z[Z/N] vanishes at zeta iff for every
  residue r mod p^{a-1} the p coefficients g_{r + t p^{a-1}} (t = 0..p-1) are equal (Phi_N(x) =
  Phi_p(x^{p^{a-1}})).  Nothing is probabilistic and no floats are used.

METHOD B (small N, exact, independent): brute force on the full N x N integer matrix,
  X = P - W I, then X <- (P^L - w0^L I) X until X == 0.  Run with several weight pairs.

METHOD C (small N): certified minimal polynomial over Q.
  Candidate mu = (x - W) prod_{n | L} Phi_n^{(w0)}(x)^{e_n}  (Phi_n^{(w0)}(x) = w0^{phi(n)} Phi_n(x/w0))
  found by Krylov on random integer vectors mod q = 2^61 - 1, then certified:
    (1) mu(P) = 0 EXACTLY (integer Horner on the full basis);
    (2) for each irreducible factor g of mu, (mu/g)(P) v != 0 mod q for an explicit integer v,
        hence (mu/g)(P) != 0 over Z.
  So mu is the exact minimal polynomial of P over Q.

Usage:  python3 certify.py [--quick] [--procs K] [--out results.json]
"""
import sys, os, json, time, math, random, argparse
from multiprocessing import Pool

Q = (1 << 61) - 1


# ----------------------------------------------------------------- arithmetic helpers
def vp(x, p, cap):
    """p-adic valuation of the integer x, capped at cap (x = 0 gives cap)."""
    if x == 0:
        return cap
    v = 0
    while x % p == 0 and v < cap:
        x //= p
        v += 1
    return v


def divisors(n):
    ds = [i for i in range(1, int(math.isqrt(n)) + 1) if n % i == 0]
    return sorted(set(ds + [n // i for i in ds]))


def mult_order(d, p, a):
    N = p ** a
    phi = p ** (a - 1) * (p - 1)
    for t in divisors(phi):
        if pow(d, t, N) == 1:
            return t
    raise ValueError("not a unit")


def invariants(p, a, d, m, c):
    """(L, L1, w_cap, e, s) with w capped at a, e capped at a, s capped at a."""
    N = p ** a
    L = mult_order(d, p, a)
    L1 = mult_order(d, p, 1)
    w = vp((pow(d, L1, p ** (a + 1)) - 1) % p ** (a + 1), p, a)   # min(w, a); exact for the formula
    e = vp(m % N, p, a)
    s = vp(c % N, p, a)
    return L, L1, w, e, s


def k_formula(a, e, w, s):
    return min(-(-a // e), 1 + (w - 1 + s) // e)


# ----------------------------------------------------------------- METHOD A
def count_vectors_packed(p, a, d, m, c, Jmax, L):
    """n_j(beta) for j = 0..Jmax-1, exact, via a packed big-integer DP.
    State after t letters: composite affine map r -> d^{-t} m^j r + beta.  Precomposing with
    branch 0 keeps beta; with branch 1 it adds d^{-(t+1)} m^j c and raises j."""
    N = p ** a
    dinv = pow(d, -1, N)
    top = max(math.comb(L, j) for j in range(Jmax))
    B = ((top.bit_length() + 1 + 7) // 8) * 8          # slot width (bits), no overflow possible
    NB = N * B
    MASK = (1 << NB) - 1
    cur = [0] * Jmax
    cur[0] = 1                                          # n_0 = delta_0
    mp = [pow(m, j, N) for j in range(Jmax)]
    f = c % N
    for _ in range(L):
        f = f * dinv % N                                # d^{-(t+1)} c
        for j in range(Jmax - 2, -1, -1):
            X = cur[j]
            if X:
                sh = f * mp[j] % N
                if sh:
                    X = ((X << (sh * B)) | (X >> ((N - sh) * B))) & MASK
                cur[j + 1] += X
    bb = B // 8
    out = []
    for X in cur:
        by = X.to_bytes(N * bb, 'little')
        out.append([int.from_bytes(by[i * bb:(i + 1) * bb], 'little') for i in range(N)])
    return out


def reduce_phi(g, N, p):
    """Canonical representative of g in Z[Z/N] modulo the kernel of x -> zeta_N
    (subtract the fiber minimum).  g(zeta) = 0 iff the result is all zero."""
    R = N // p
    for r in range(R):
        fib = g[r::R]
        mn = min(fib)
        if mn:
            g[r::R] = [x - mn for x in fib]
    return g


def gr_mul(f, g, N):
    """Product in Z[Z/N] of nonnegative dense coefficient lists (Kronecker substitution)."""
    nf = [i for i, x in enumerate(f) if x]
    ng = [i for i, x in enumerate(g) if x]
    if not nf or not ng:
        return [0] * N
    if len(nf) > len(ng):
        f, g, nf, ng = g, f, ng, nf
    if len(nf) <= 24:                                   # sparse shortcut: rotations
        out = [0] * N
        for i in nf:
            fi = f[i]
            for k in ng:
                out[(i + k) % N] += fi * g[k]
        return out
    bound = max(f) * max(g) * N
    bb = (bound.bit_length() + 8) // 8
    F = int.from_bytes(b''.join(x.to_bytes(bb, 'little') for x in f), 'little')
    G = int.from_bytes(b''.join(x.to_bytes(bb, 'little') for x in g), 'little')
    H = F * G
    by = H.to_bytes(2 * N * bb, 'little')
    res = [int.from_bytes(by[i * bb:(i + 1) * bb], 'little') for i in range(2 * N)]
    return [res[i] + res[i + N] for i in range(N)]


def chain_index(p, a, d, m, c, weights=(1, 1), nvec=None):
    """Exact least k >= 1 with (P - W I)(P^L - w0^L I)^k = 0, by the Fourier-chain reduction.
    Returns (k, [k_v for v = 0..a-1])."""
    N = p ** a
    L = mult_order(d, p, a)
    w0, w1 = weights
    # chain length from xi = 1
    Jmax, eta = 0, 1
    while eta % N:
        Jmax += 1
        eta = eta * m % N
    if Jmax <= 1:
        return 1, [0] * a
    if nvec is None:
        nvec = count_vectors_packed(p, a, d, m, c, Jmax, L)
    # integer rescaling of D by w0^{Jmax-1-L} (nonzero constant, index unchanged)
    scal = [w1 ** j * w0 ** (Jmax - 1 - j) for j in range(Jmax)]
    kv = []
    for v in range(a):
        etas, eta = [], p ** v % N
        while eta % N:
            etas.append(eta)
            eta = eta * m % N
        J = len(etas)
        if J <= 1:
            kv.append(0)
            continue
        cache = {}

        def A(ip, i):
            key = (ip, i)
            if key not in cache:
                j = ip - i
                g = [0] * N
                et = etas[i]
                sc = scal[j]
                for beta, val in enumerate(nvec[j]):
                    if val:
                        g[et * beta % N] += val * sc
                cache[key] = reduce_phi(g, N, p)
            return cache[key]

        one = [0] * N
        one[0] = 1
        x = {0: one}
        t = 0
        while True:
            t += 1
            new = {}
            for i, xi in x.items():
                for ip in range(i + 1, J):
                    Aij = A(ip, i)
                    if not any(Aij):
                        continue
                    pr = gr_mul(Aij, xi, N)
                    if ip in new:
                        new[ip] = [u + w for u, w in zip(new[ip], pr)]
                    else:
                        new[ip] = pr
            x = {}
            for ip, g in new.items():
                g = reduce_phi(g, N, p)
                if any(g):
                    x[ip] = g
            if not x:
                kv.append(t)
                break
    return max(1, max(kv)), kv


def chain_index_sparse(p, a, d, m, c):
    """Exact index for huge N when every chain has length <= 2 (needs only n_1, which is the
    multiset {c d^{-(t+1)} : t = 0..L-1}).  Weights (1,1)."""
    N = p ** a
    L = mult_order(d, p, a)
    dinv = pow(d, -1, N)
    if (m % N) and (m * m) % N:
        raise ValueError("sparse mode needs chains of length <= 2")
    n1 = {}
    f = c % N
    for _ in range(L):
        f = f * dinv % N
        n1[f] = n1.get(f, 0) + 1
    R = N // p
    kv = []
    for v in range(a):
        eta = p ** v % N
        if eta == 0 or (eta * m) % N == 0:
            kv.append(0)
            continue
        g = {}
        for beta, val in n1.items():
            k = eta * beta % N
            g[k] = g.get(k, 0) + val
        # g(zeta) = 0 iff on every fiber {r + t R : t < p} the coefficients are all equal
        fibers = {}
        for k, val in g.items():
            fibers.setdefault(k % R, []).append(val)
        zero = all(len(vals) == p and min(vals) == max(vals) for vals in fibers.values())
        kv.append(1 if zero else 2)
    return max(1, max(kv)), kv


# ----------------------------------------------------------------- METHOD B
def brute_index(p, a, d, m, c, weights=(1, 1), kmax=12):
    N = p ** a
    L = mult_order(d, p, a)
    dinv = pow(d, -1, N)
    w0, w1 = weights
    W = w0 + w1
    wL = w0 ** L
    s0 = [dinv * r % N for r in range(N)]
    s1 = [dinv * (m * r + c) % N for r in range(N)]
    X = [[0] * N for _ in range(N)]
    for r in range(N):
        X[r][s0[r]] += w0
        X[r][s1[r]] += w1
        X[r][r] -= W
    if (w0, w1) == (1, 1):
        def Pm(X):
            return [[u + v for u, v in zip(X[s0[r]], X[s1[r]])] for r in range(N)]
    else:
        def Pm(X):
            return [[w0 * u + w1 * v for u, v in zip(X[s0[r]], X[s1[r]])] for r in range(N)]
    for k in range(1, kmax + 1):
        Y = X
        for _ in range(L):
            Y = Pm(Y)
        X = [[y - wL * xx for y, xx in zip(Yr, Xr)] for Yr, Xr in zip(Y, X)]
        if not any(any(row) for row in X):
            return k
    return None


# ----------------------------------------------------------------- METHOD C
def pmul(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(g):
                out[i + j] += x * y
    return out


_cyc = {}


def cyclotomic(n):
    if n in _cyc:
        return _cyc[n]
    num = [-1] + [0] * (n - 1) + [1]
    for dd in divisors(n):
        if dd < n:
            den = cyclotomic(dd)
            # exact division num / den (den monic)
            num = num[:]
            qd = len(num) - len(den)
            quo = [0] * (qd + 1)
            for i in range(qd, -1, -1):
                co = num[i + len(den) - 1]
                quo[i] = co
                if co:
                    for j, y in enumerate(den):
                        num[i + j] -= co * y
            assert not any(num), "cyclotomic division"
            num = quo
    _cyc[n] = num
    return num


def scaled_cyc(n, w0):
    f = cyclotomic(n)
    deg = len(f) - 1
    return [co * w0 ** (deg - i) for i, co in enumerate(f)]


def poly_from(exps, W, w0):
    f = [-W, 1]
    for n, e in exps.items():
        g = scaled_cyc(n, w0)
        for _ in range(e):
            f = pmul(f, g)
    return f


def apply_poly_mod(poly, v, s0, s1, w0, w1, q):
    N = len(v)
    y = [poly[-1] * x % q for x in v]
    for co in reversed(poly[:-1]):
        y = [(w0 * y[s0[r]] + w1 * y[s1[r]] + co * v[r]) % q for r in range(N)]
    return y


def minpoly_certified(p, a, d, m, c, weights, K, nrand=3, seed=1):
    """Certified minimal polynomial of P over Q.  Returns dict with exponents e_n (n | L),
    or None-valued certification flags if the candidate fails (should not happen)."""
    N = p ** a
    L = mult_order(d, p, a)
    dinv = pow(d, -1, N)
    w0, w1 = weights
    W = w0 + w1
    s0 = [dinv * r % N for r in range(N)]
    s1 = [dinv * (m * r + c) % N for r in range(N)]
    R = random.Random(seed)
    vecs = [[R.randrange(Q) for _ in range(N)] for _ in range(nrand)]
    divs = divisors(L)
    exps = {}
    for n in divs:
        others = {nn: K for nn in divs if nn != n}
        base = poly_from(others, W, w0)
        g = scaled_cyc(n, w0)
        en = 0
        cur = [apply_poly_mod(base, v, s0, s1, w0, w1, Q) for v in vecs]
        while any(any(y) for y in cur):
            en += 1
            if en > K + 2:
                break
            cur = [apply_poly_mod(g, y, s0, s1, w0, w1, Q) for y in cur]
        exps[n] = en
    exps = {n: e for n, e in exps.items() if e}
    mu = poly_from(exps, W, w0)
    # (1) exact annihilation on the full basis (integer Horner)
    X = [[0] * N for _ in range(N)]
    for r in range(N):
        X[r][r] = mu[-1]
    for co in reversed(mu[:-1]):
        if (w0, w1) == (1, 1):
            X = [[u + v for u, v in zip(X[s0[r]], X[s1[r]])] for r in range(N)]
        else:
            X = [[w0 * u + w1 * v for u, v in zip(X[s0[r]], X[s1[r]])] for r in range(N)]
        if co:
            for r in range(N):
                X[r][r] += co
    annihilates = not any(any(row) for row in X)
    # (2) minimality witnesses mod q
    minimal = True
    factors = [('x-W', None)] + [(n, n) for n in exps]
    for name, n in factors:
        ex2 = dict(exps)
        if n is None:
            # mu/(x-W)
            f = [1]
            for nn, e in ex2.items():
                for _ in range(e):
                    f = pmul(f, scaled_cyc(nn, w0))
        else:
            ex2[n] -= 1
            if not ex2[n]:
                del ex2[n]
            f = poly_from(ex2, W, w0)
        if not any(any(apply_poly_mod(f, v, s0, s1, w0, w1, Q)) for v in vecs):
            minimal = False
    return {'exps': {str(n): e for n, e in sorted(exps.items())}, 'deg': len(mu) - 1,
            'annihilates_exact': annihilates, 'minimal_certified': minimal}


# ----------------------------------------------------------------- driver
WEIGHTS_ALT = [(1, 2), (2, 1), (3, 5), (5, 3), (2, 7)]


def run_case(task):
    p, a, d, m, c = task['p'], task['a'], task['d'], task['m'], task['c']
    t0 = time.process_time()
    N = p ** a
    L, L1, w, e, s = invariants(p, a, d, m, c)
    kf = k_formula(a, e, w, s)
    out = dict(task, N=N, L=L, L1=L1, w=w, e=e, s=s, k_formula=kf)
    try:
        if task.get('sparse'):
            k, kv = chain_index_sparse(p, a, d, m, c)
        else:
            Jmax, eta = 0, 1
            while eta % N:
                Jmax += 1
                eta = eta * m % N
            nvec = count_vectors_packed(p, a, d, m, c, Jmax, L) if Jmax > 1 else None
            k, kv = chain_index(p, a, d, m, c, (1, 1), nvec)
            if task.get('weightsA'):
                out['k_weightsA'] = {f"{w0},{w1}": chain_index(p, a, d, m, c, (w0, w1), nvec)[0]
                                     for (w0, w1) in WEIGHTS_ALT}
        out['k_exact'] = k
        out['k_v'] = kv
        if task.get('brute'):
            out['k_brute'] = {f"{w0},{w1}": brute_index(p, a, d, m, c, (w0, w1), kmax=a + 2)
                              for (w0, w1) in task['brute']}
        if task.get('minpoly'):
            out['minpoly'] = {f"{w0},{w1}": minpoly_certified(p, a, d, m, c, (w0, w1), k)
                              for (w0, w1) in task['minpoly']}
    except Exception as ex:  # report, never hide
        out['error'] = repr(ex)
    out['cpu'] = round(time.process_time() - t0, 3)
    return out


def units_by_class(p, a, R, per_class=2):
    """Representatives d of every class (ord_p d, min(w, a)), plus requested Wieferich-type d."""
    N = p ** a
    classes = {}
    for d in range(1, N):
        if d % p:
            L1 = mult_order(d, p, 1)
            w = vp((pow(d, L1, p ** (a + 1)) - 1) % p ** (a + 1), p, a)
            classes.setdefault((L1, w), []).append(d)
    reps = set()
    for key, ds in classes.items():
        reps.add(ds[0])
        if per_class > 1 and len(ds) > 1:
            reps.add(R.choice(ds[1:]))
    return reps, classes


def build_tasks(quick=False):
    tasks = []
    plan = {3: 7, 5: 5, 7: 4, 11: 4, 13: 4}
    bonus = {3: 8, 5: 6, 7: 5}                 # beyond the requested range, Method A only
    extra_d = [2, 8, 10, 26, 28, 80]
    for p in sorted(set(plan) | set(bonus)):
        for a in range(1, max(plan.get(p, 0), bonus.get(p, 0)) + 1):
            N = p ** a
            R = random.Random(1000 * p + a)
            heavy = N > 3000
            reps, classes = units_by_class(p, a, R, per_class=1 if heavy else 2)
            for x in extra_d:
                if x % p and x % N not in (0,):
                    reps.add(x % N if x % N else 1)
            ds = sorted(reps)
            u_m = R.choice([u for u in range(2, 2 * p + 1) if u % p])
            u_c = R.choice([u for u in range(2, 2 * p + 1) if u % p])
            ms = []
            for ee in (1, 2, 3):
                for u in ((1,) if heavy else (1, u_m)):
                    mm = p ** ee * u % N
                    if mm not in ms:
                        ms.append(mm)
            if a <= 3 and 0 not in ms:
                ms.append(0)                       # e = a boundary (m = 0 mod p^a)
            cs = []
            for ss in (0, 1, 2):
                if ss < a:
                    for u in ((1,) if heavy else (1, u_c)):
                        cc = p ** ss * u % N
                        if cc not in cs:
                            cs.append(cc)
            for d in ds:
                L = mult_order(d, p, a)
                for mm in ms:
                    for cc in cs:
                        t = dict(p=p, a=a, d=d, m=mm, c=cc)
                        # independent brute force (Method B) with several weights
                        if N * N * L * (a + 2) <= 2.5e7:
                            t['brute'] = [(1, 1), (1, 2), (3, 5)] if N <= 81 else [(1, 1), (2, 3)]
                        # certified minimal polynomial (Method C)
                        if N <= 125 and N * N * L * a <= 3e7:
                            t['minpoly'] = [(1, 1)] if N > 27 else [(1, 1), (2, 3)]
                        if N <= 729:
                            t['weightsA'] = True
                        tasks.append(t)
    # explicit named cases at the largest feasible a
    for (p, a, d, m, c) in [(3, 2, 8, 3, 1), (3, 3, 26, 3, 1), (3, 4, 26, 3, 1), (3, 4, 28, 3, 1),
                            (3, 4, 80, 3, 1), (3, 5, 80, 3, 1), (3, 6, 80, 3, 1), (3, 7, 80, 3, 1),
                            (3, 4, 2, 3, 27), (3, 5, 2, 3, 27), (3, 4, 26, 9, 1), (3, 7, 2, 3, 1),
                            (3, 7, 2, 3, 9), (3, 7, 2, 3, 81), (3, 7, 82, 3, 1), (3, 7, 244, 3, 1),
                            (3, 7, 730, 3, 1), (3, 7, 730, 3, 9), (5, 5, 7, 5, 1), (5, 5, 26, 5, 1),
                            (5, 5, 126, 5, 5), (11, 3, 3, 11, 1), (11, 4, 3, 11, 1), (11, 4, 3, 11, 11)]:
        tasks.append(dict(p=p, a=a, d=d % p ** a, m=m, c=c, tag='named'))
    # Wieferich primes, sparse mode, index only
    for (p, d, m, c) in [(1093, 2, 1093, 1), (1093, 2, 1093, 1093), (1093, 3, 1093, 1),
                         (1093, 3, 1093, 1093), (1093, 2, 2 * 1093, 5), (3511, 2, 3511, 1),
                         (3511, 3, 3511, 1)]:
        tasks.append(dict(p=p, a=2, d=d, m=m, c=c, sparse=True, tag='wieferich'))
    if quick:
        tasks = [t for t in tasks if t['p'] ** t['a'] <= 243 or t.get('sparse')]
    return tasks


def cost_key(t):
    p, a = t['p'], t['a']
    if t.get('sparse'):
        return 1
    L = mult_order(t['d'], p, a)
    return (p ** a) * L * a + (p ** a) ** 2 * L * (a + 2) * bool(t.get('brute'))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--quick', action='store_true')
    ap.add_argument('--procs', type=int, default=os.cpu_count() or 1)
    ap.add_argument('--out', default=os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                  os.pardir, 'data', 'certify_results.json'))
    args = ap.parse_args()
    tasks = build_tasks(args.quick)
    tasks.sort(key=cost_key, reverse=True)
    print(f"{len(tasks)} cases, {args.procs} processes", flush=True)
    t0 = time.time()
    results = []
    with Pool(args.procs) as pool:
        for i, r in enumerate(pool.imap_unordered(run_case, tasks, chunksize=1)):
            results.append(r)
            if (i + 1) % 1000 == 0:
                print(f"  {i + 1}/{len(tasks)} done, {time.time() - t0:.0f}s", flush=True)
    results.sort(key=lambda r: (r['p'], r['a'], r['d'], r['m'], r['c']))
    summarize(results, time.time() - t0)
    with open(args.out, 'w') as fh:
        json.dump(results, fh, indent=0)
    print("wrote", args.out)


def summarize(results, wall):
    from collections import Counter
    errs = [r for r in results if 'error' in r]
    dis_formula = [r for r in results if 'k_exact' in r and r['k_exact'] != r['k_formula']]
    dis_brute = [r for r in results if 'k_brute' in r and any(v != r['k_exact'] for v in r['k_brute'].values())]
    dis_wA = [r for r in results if 'k_weightsA' in r and any(v != r['k_exact'] for v in r['k_weightsA'].values())]
    mp = [r for r in results if 'minpoly' in r]
    mp_bad = [r for r in mp if any((not x['annihilates_exact']) or (not x['minimal_certified'])
                                   or max(x['exps'].values(), default=0) != r['k_exact']
                                   for x in mp_items(r))]
    mp_wdep = [r for r in mp if len({json.dumps(x['exps']) for x in mp_items(r)}) > 1]
    cpu = sum(r['cpu'] for r in results)
    print(f"\n=== SUMMARY (wall {wall:.0f}s, cpu {cpu:.0f}s) ===")
    print("cases:", len(results), " errors:", len(errs))
    byp = Counter((r['p'], r['a']) for r in results)
    print("cases per (p,a):", dict(sorted(byp.items())))
    print("k distribution:", dict(sorted(Counter(r.get('k_exact') for r in results if 'k_exact' in r).items())))
    print("Method A vs formula: agree", sum(1 for r in results if 'k_exact' in r) - len(dis_formula),
          "disagree", len(dis_formula))
    nb = sum(len(r['k_brute']) for r in results if 'k_brute' in r)
    print("Method B (brute, full matrix) runs:", nb, " disagreements with A:", len(dis_brute))
    nw = sum(len(r['k_weightsA']) for r in results if 'k_weightsA' in r)
    print("Method A weighted runs:", nw, " disagreements:", len(dis_wA))
    print("Method C (certified minpoly) cases:", len(mp), " failures:", len(mp_bad),
          " weight-dependent exponent pattern:", len(mp_wdep))
    for r in errs[:20]:
        print("ERROR", {k: r[k] for k in ('p', 'a', 'd', 'm', 'c')}, r['error'])
    for r in dis_formula:
        print("DISAGREE-FORMULA p=%d a=%d d=%d m=%d c=%d | L=%d L1=%d w=%d e=%d s=%d | exact k=%d (k_v=%s) formula=%d"
              % (r['p'], r['a'], r['d'], r['m'], r['c'], r['L'], r['L1'], r['w'], r['e'], r['s'],
                 r['k_exact'], r['k_v'], r['k_formula']))
    for r in dis_brute:
        print("DISAGREE-BRUTE", {k: r[k] for k in ('p', 'a', 'd', 'm', 'c', 'k_exact', 'k_brute')})
    for r in dis_wA:
        print("DISAGREE-WEIGHT", {k: r[k] for k in ('p', 'a', 'd', 'm', 'c', 'k_exact', 'k_weightsA')})
    for r in mp_bad:
        print("MINPOLY-FAIL", {k: r[k] for k in ('p', 'a', 'd', 'm', 'c', 'k_exact', 'minpoly')})


def mp_items(r):
    return list(r['minpoly'].values())


if __name__ == '__main__':
    main()
