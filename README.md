# Largest Jordan blocks of affine random walks modulo prime powers

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24885312.svg)](https://doi.org/10.5281/zenodo.24885312)

Paper and exact-arithmetic verification code for

> Isak Paulo de Andrade Ruas, *Largest Jordan blocks of affine random walks modulo prime powers*, 2026.

## The result in one paragraph

Let $p$ be an odd prime, $p \nmid d$, $p \mid m$, and let $Q$ be the random walk on
$\mathbb Z/p^a$ that moves $r$ to $d^{-1}r$ or to $d^{-1}(mr+c)$, each with probability 1/2.
Put $P = 2Q$ and $L = \mathrm{ord}_{p^a}(d)$. The least $k$ with $(P-2I)(P^L-I)^k = 0$ is

$$\kappa = \left\lceil \frac{\min(a,\ w+s)}{e} \right\rceil,$$

where $e = \min(v_p(m), a)$, $s = \min(v_p(c), a)$ and $w = v_p(d^{\mathrm{ord}_p d} - 1)$ is the
lifting-the-exponent defect of $d$. The minimal polynomial of $P$ is

$$(x-2)\,(x^{L}-1)\prod_{i=1}^{\kappa-1}\bigl(x^{L_{a'-ie}}-1\bigr),\qquad a'=\min(a,\,w+s),\quad L_b=\mathrm{ord}_{p^b}(d).$$

So the largest Jordan block of $P$ has size $\kappa$, it occurs at every eigenvalue that is a
root of unity of order prime to $p$, and $P$ is diagonalizable iff $e = a$ or $w + s \le e$. For $d = 2$ these walks are the residue chains
of generalized Collatz maps; the Collatz chain modulo $3^a$ is diagonalizable for every $a$, and
satisfies the exact restart identity $Q^L = 2^{-L}I + (1-2^{-L})\mathbf 1\pi^{\mathsf T}$. For
$x \mapsto x/2,\ (px+1)/2$ the obstruction to diagonalizability is that $p$ is a base-2
Wieferich prime.

## Contents

| Path | What it is |
|---|---|
| `paper/main.tex`, `paper/main.pdf` | The paper (amsart, bibliography inline; builds with `pdflatex` alone) |
| `code/verify.py` | Independent check of the paper's claims on a representative sample (about 15 s) |
| `code/literature_checks.py` | Checks of the comparisons with Matthews and Feix–Muriel–Rouet (Section 7) |
| `code/certify.py` | Certification sweep: 10,413 parameter sets, three independent methods |
| `code/certify_analyze.py` | Post-processing of the sweep (restart criterion, minimal polynomial of Theorem 4.5, Jordan exponents) |
| `code/check_upper.py` | Step-by-step checks of the upper-bound proof (Section 3), with negative controls |
| `code/check_lower.py` | Step-by-step checks of the lower-bound proof (Section 4) |
| `code/independent_upper.py`, `code/independent_lower.py` | Independent re-derivations; share no code with the scripts above |
| `data/certify_results.json`, `data/certify_log.txt` | Output of `certify.py` |
| `lean/` | Lean 4 + Mathlib formalization of all the results of the paper, in general form; `lean/README.md` has the table matching each statement to its formal counterpart |

All Python code is Python 3.8+ with the standard library only. Every decision is made with exact
integers or `fractions.Fraction`; no floating-point value decides anything.

## Reproducing

```sh
make pdf         # build paper/main.pdf
make check       # verify.py + literature_checks.py (about 20 s)
make check-all   # every check, including the step-by-step proof checks (several minutes)
make certify     # re-run the full certification sweep (multiprocessing; overwrites data/)
make lean        # build the Lean formalization (needs elan; fetches the Mathlib cache first)
make arxiv       # build/arxiv-source.tar.gz for arXiv submission
```

Each script prints `ALL OK` (or a summary with zero failures) and exits with status 0 on success.

## Labels in the step-by-step checkers

`check_upper.py` labels its checks after a longer write-up of the proof. Map to the paper:

| Label | Paper |
|---|---|
| L1.1 | splitting (1) of the level spaces |
| L2.1, L2.3 | product formula (2) for $P^L$ |
| L3.1, P3.2 | Lemma 2.1 |
| L4.1, C4.2 | Lemma 2.2 (lifting the exponent) |
| L5.1 | Lemma 3.1 (fibre sweep) |
| L6.1, P6.2 | Lemma 3.2 and the remark after it |
| T7.1a, T7.1b, T7.2 | Theorem 3.3 (level drop) and the upper half of Theorem 1.1 |
| L7.3 | the two expressions for $\kappa$ (Section 1) |
| C7.4 | per-height refinement (observational; not used in the paper) |
| C7.5 | Proposition 2.3 ($\ker(P-2I)$ = constants) |
| C8.1 | Corollary 5.1 (exact restart) |
| C8.2 | Corollary 5.2 (Collatz) |
| C8.4 | Remark 5.4(ii) (weights) |
| T8.5 | Proposition 6.1 and Example 6.2 (several branches) |
| R8.6 | Remark 5.4(iii) ($p = 2$) |

`check_lower.py` (and, where they occur, `independent_lower.py`):

| Label | Paper |
|---|---|
| Lemma 1 | Proposition 2.3 ($\ker(P-2I)$ = constants) |
| Lemma 2, Lemma 5 | expansion of $P^L$ over words and the closed form of $D_1^K$ (Section 4, eq. (4)) |
| Lemma 3 | Lemma 2.1 (levels) |
| Lemma 4 | eq. (4): $D^Kf - D_1^Kf$ is constant |
| Lemma 6 | Lemma 2.2, last clause ($b \le w$) |
| Lemma 7 | Lemma 4.1 (digits) |
| Lemma 8 | the step $D_1^Kf = \Gamma\,\mathbf 1_\Omega$ in the proof of Theorem 4.2 |
| Theorem | Theorem 4.2 (explicit witness) |
| Appendix A1, A2 | Lemma 4.4 and Remark 4.6 (Gauss periods) |
| Proposition, Remark, Prop F.3 | supplementary observations on other witnesses (not used in the paper) |

In the code, `kJ` (or `k_J`) denotes the index $\kappa$ of the paper, `C` the gap $\Gamma$, and
`H` the group $\Delta = \langle d\rangle$.

## License

Code: MIT (see `LICENSE`). The paper (`paper/`) is © 2026 Isak Paulo de Andrade Ruas and is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Citation

See `CITATION.cff`. An archived copy of this repository is available on Zenodo:
[doi:10.5281/zenodo.24885312](https://doi.org/10.5281/zenodo.24885312) (this DOI always resolves to
the latest archived version). An arXiv identifier will be added here once available.
