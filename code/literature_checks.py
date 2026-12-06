#!/usr/bin/env python3
# Copyright (c) Isak Paulo de Andrade Ruas. Exact checks of the comparisons with the literature (Section 7).
"""
Exact checks (stdlib only, Fractions) of the statements in Sections 1 and 7 that compare
the paper with earlier work.

  [1] For the Collatz map T(x) = x/2 (x even), (3x+1)/2 (x odd), the Markov matrix Q_T(m) of
      Matthews (row i -> column j, q_ij = #{x mod 2m : x = i mod m, T(x) = j mod m} / 2)
      equals P/2 with P f(r) = f(2^{-1} r) + f(2^{-1}(3r + 1)), for m = 3^a, a <= 3.
  [2] Matthews' closed form for Q_T(3)^k (survey, Example 4.1), k = 1..12.
  [3] The restart identity Q^L = 2^{-L} I + (1 - 2^{-L}) 1 pi^T for the Collatz chain modulo 3^a,
      a = 1..4, L = ord_{3^a}(2); for a = 1 this is implied by [2].
  [4] Our reconstruction M_k of the Feix-Muriel-Rouet chain (Collatz map modulo 2^k, with n mod
      2^{k+1} uniform given n mod 2^k): M_k^k = J (all entries 2^{-k}), and x^k (x - 1) is the
      minimal polynomial of M_k, for k = 1..6.

Run: python3 code/literature_checks.py   (a few seconds)
"""
from fractions import Fraction as F


def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n) if A[i][k]) for j in range(n)]
            for i in range(n)]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def mpow(A, e):
    R = eye(len(A))
    while e:
        if e & 1:
            R = mul(R, A)
        A = mul(A, A)
        e >>= 1
    return R


def sub(A, B):
    return [[x - y for x, y in zip(ra, rb)] for ra, rb in zip(A, B)]


def is_zero(A):
    return all(x == 0 for row in A for x in row)


def order(d, n):
    k, x = 1, d % n
    while x != 1:
        x = x * d % n
        k += 1
    return k


def matthews_Q(m):
    Q = [[F(0)] * m for _ in range(m)]
    for x in range(2 * m):
        Q[x % m][T(x) % m] += F(1, 2)
    return Q


def half_P(a):
    n = 3 ** a
    inv2 = pow(2, -1, n)
    Q = [[F(0)] * n for _ in range(n)]
    for r in range(n):
        Q[r][inv2 * r % n] += F(1, 2)
        Q[r][inv2 * (3 * r + 1) % n] += F(1, 2)
    return Q


ok = True


def check(cond, msg):
    global ok
    if not cond:
        ok = False
        print("  FAIL:", msg)


print("[1] Matthews' Q_T(3^a) equals P/2")
for a in (1, 2, 3):
    check(matthews_Q(3 ** a) == half_P(a), f"a={a}")
print("  a = 1, 2, 3")

print("[2] Matthews' closed form for Q_T(3)^k")
Q3 = matthews_Q(3)
for k in range(1, 13):
    s, t = F((-1) ** k), F(2)
    formula = [
        [1 / t ** k,
         F(1, 3) * (1 + s / t ** (k + 1)) - 1 / t ** (k + 1),
         F(1, 3) * (2 - s / t ** (k + 1)) - 1 / t ** (k + 1)],
        [F(0), F(1, 3) * (1 + s / t ** (k - 1)), F(1, 3) * (2 - s / t ** (k - 1))],
        [F(0), F(1, 3) * (1 - s / t ** k), F(1, 3) * (2 + s / t ** k)],
    ]
    check(mpow(Q3, k) == formula, f"k={k}")
print("  k = 1..12")

print("[3] restart identity for the Collatz chain modulo 3^a")
for a in (1, 2, 3, 4):
    n = 3 ** a
    L = order(2, n)
    QL = mpow(half_P(a), L)
    lam = F(1, 2 ** L)
    pi = [(QL[0][j] - (lam if j == 0 else 0)) / (1 - lam) for j in range(n)]
    good = all(QL[i][j] == (lam if i == j else 0) + (1 - lam) * pi[j]
               for i in range(n) for j in range(n))
    check(good and sum(pi) == 1 and min(pi) >= 0, f"a={a}")
    if a == 2:
        check([x * 63 for x in pi] == [0, 8, 16, 0, 11, 4, 0, 2, 22], "63 pi for a = 2")
print("  a = 1..4 (and 63 pi = (0,8,16,0,11,4,0,2,22) for a = 2)")

print("[4] Feix-Muriel-Rouet chain modulo 2^k: M^k = J, minimal polynomial x^k (x - 1)")
for k in range(1, 7):
    N = 2 ** k
    M = [[F(0)] * N for _ in range(N)]
    for r in range(N):
        for lift in (r, r + N):
            M[r][T(lift) % N] += F(1, 2)
    Mk = mpow(M, k)
    check(all(x == F(1, N) for row in Mk for x in row), f"M^k = J, k={k}")
    MmI = sub(M, eye(N))
    # The minimal polynomial divides x^k (x - 1); its proper divisors of the form x^i (x-1)^j
    # are all divisors of x^{k-1}(x - 1) or of x^k, so it suffices that neither annihilates M.
    check(is_zero(mul(Mk, MmI)), f"x^k(x-1) annihilates, k={k}")
    check(not is_zero(mul(mpow(M, k - 1), MmI)), f"x^(k-1)(x-1) does not annihilate, k={k}")
    check(not is_zero(Mk), f"x^k does not annihilate, k={k}")
print("  k = 1..6")

print("ALL OK" if ok else "FAILURE")
raise SystemExit(0 if ok else 1)
