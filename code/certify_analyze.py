#!/usr/bin/env python3
# Copyright (c) Isak Paulo de Andrade Ruas. Post-processing of certify_results.json (stdlib only, exact ints).
"""Checks on the certification sweep output:
  1. The naive restart criterion: k = 1 iff w + s <= e.
  2. Exponent of Phi_n in the certified minimal polynomial (Corollary 5.5, in the form in which
     it was first found by fitting the data):
       e_n = min(ceil((v_n+1)/e), 1 + floor(max(0, w-1+s-(a-1-v_n))/e)),
     v_n = max{v < a : n | ord_{p^{a-v}}(d)}.  For n = 1 (v_n = a-1) this is the index kappa of Theorem 1.1.
  3. The certified minimal polynomial equals the product of Theorem 4.5,
       (x - W) prod_{i=0}^{kappa-1} (x^{L_{g_i}} - w0^{L_{g_i}}),  g_0 = a,  g_i = min(a, w+s) - i e.
Usage: python3 certify_analyze.py [certify_results.json]"""
import json, os, sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certify import mult_order

path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir, 'data', 'certify_results.json')
R = json.load(open(path))

bad_i = [r for r in R if (r['k_exact'] == 1) != (r['w'] + r['s'] <= r['e'])]
print("corollary (i) 'k=1 iff w+s<=e': cases", len(R), "violations", len(bad_i),
      "| all with e == a:", all(r['e'] == r['a'] for r in bad_i))
bad_i2 = [r for r in R if (r['k_exact'] == 1) != (r['e'] >= r['a'] or r['w'] + r['s'] <= r['e'])]
print("corrected 'k=1 iff e>=a or w+s<=e': violations", len(bad_i2))
for r in bad_i[:5]:
    print("  e.g. p=%d a=%d d=%d m=%d c=%d e=%d w=%d s=%d k=%d" % (r['p'], r['a'], r['d'], r['m'], r['c'], r['e'], r['w'], r['s'], r['k_exact']))


def e_n_conj(a, e, w, s, vn):
    return min(-(-(vn + 1) // e), 1 + max(0, w - 1 + s - (a - 1 - vn)) // e)


tot = bad = 0
shape_ok = 0
mp_cases = 0
for r in R:
    if 'minpoly' not in r:
        continue
    mp_cases += 1
    p, a, d, e, w, s, k = r['p'], r['a'], r['d'], r['e'], r['w'], r['s'], r['k_exact']
    ell = [mult_order(d, p, a - v) for v in range(a)]
    ok_shape = True
    for wt, x in r['minpoly'].items():
        ex = {int(n): v for n, v in x['exps'].items()}
        if not (x['annihilates_exact'] and x['minimal_certified'] and max(ex.values()) == k and ex.get(1) == k
                and set(ex) == {n for n in range(1, r['L'] + 1) if r['L'] % n == 0}):
            ok_shape = False
        for n, en in ex.items():
            vn = max(v for v in range(a) if ell[v] % n == 0)
            tot += 1
            if e_n_conj(a, e, w, s, vn) != en:
                bad += 1
    shape_ok += ok_shape
print("certified minpolys: cases", mp_cases, "| shape (x-W) prod_{n|L} Phi_n^{e_n}, every n|L present, e_1 = max e_n = k:",
      shape_ok, "of", mp_cases)
print("e_n formula (Corollary 5.5): tested", tot, "exponents, mismatches", bad)

npoly = bad5 = 0
for r in R:
    if 'minpoly' not in r:
        continue
    p, a, d, e, s, L = r['p'], r['a'], r['d'], r['e'], r['s'], r['L']
    ap = min(a, r['w'] + s)                      # r['w'] is min(w, a), which gives the same a'
    kappa = -(-ap // e)
    Ls = [L] + [mult_order(d, p, ap - i * e) for i in range(1, kappa)]
    pred = {n: sum(1 for M in Ls if M % n == 0) for n in range(1, L + 1) if L % n == 0}
    for wt, x in r['minpoly'].items():
        npoly += 1
        if {int(n): v for n, v in x['exps'].items()} != pred:
            bad5 += 1
print("Theorem 4.5 product formula:", npoly, "certified minimal polynomials, mismatches", bad5)
if bad or bad5 or bad_i2:
    sys.exit(1)
