# Lean 4 formalization

This folder is a Lean 4 / Mathlib project that machine-checks the paper *Largest Jordan blocks
of affine random walks modulo prime powers* (`../paper/main.tex`).

## What is formalized

Every theorem, proposition, lemma, corollary and example of the paper, the mathematical claims
made in its remarks and in Section 1, and its numerical examples. The results are proved in
general form: for an arbitrary walk `W : Walk` (a prime `p`, `a ≥ 1`, `d`, `m`, `c` with
`p ∤ d`, `p ∣ m`), with the operator `P` on functions `ℤ/p^a → R`, and, where the paper allows
it, with weights `(P_ω f)(r) = ω₀ f(λr) + ω₁ f(λ(mr + c))`. The spectral results (Theorems
1.1, 1.2, 4.5) are proved over `ℂ` with weights and transferred to `ℚ` (the space of the
paper), `ℤ`, `ℝ`, any ring of characteristic zero, or every commutative ring, as the paper
states (Remark 5.4). Section 6 (several contracting branches) is formalized for any number of
branches, over `ℂ` and over every commutative ring.

The numerical claims (the two examples modulo `9` of the Introduction, `63 π`, the example
after Corollary 5.1, the `𝔽₇` example, the `p = 2` example, the Wieferich primes `1093` and
`3511`, the stationary laws for `a = 2, 3` as laws of Tao's Syracuse random variable, Example
6.2 and the (S)-counterexamples) are checked by kernel computation (`decide`), and the explicit
claims of Section 7 about the literature (Matthews' closed form, the Feix–Muriel–Rouet chain,
Tao's congruence) are proved for all parameters.

## Building

Requirements: [elan](https://github.com/leanprover/elan). The toolchain
`leanprover/lean4:v4.36.0` is pinned in `lean-toolchain`, and Mathlib is pinned to tag
`v4.36.0` in `lakefile.toml` / `lake-manifest.json`.

```sh
cd lean
lake exe cache get   # download the compiled Mathlib
lake build
```

`lake build` builds every module of the library (`AffineWalk.lean` and `AffineWalk/*.lean`).
Once the Mathlib cache is in place, a from-scratch build of the library took about 1.5 minutes
of wall time on a 6-core desktop CPU (Intel i5-11400, 12 threads; about 2.5 minutes summed over
the 21 modules). Most of it is `Multi.lean` (about one minute) and `Literature.lean` (about
10 seconds); every other module takes under 10 seconds. Expect a few minutes on a slower
machine.

## Trust

* No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `Lean.ofReduceBool`
  anywhere. Numerical checks use `decide` (kernel reduction only).
* The library is built with `warningAsError = true` (`lakefile.toml`).
* `AffineWalk.lean` runs `#print axioms` on every headline result, wrapped in `#guard_msgs`:
  the build fails unless each of them depends on exactly `propext`, `Classical.choice` and
  `Quot.sound`.

## Modules

All declarations live in `namespace AffineWalk`; results about a walk are in `AffineWalk.Walk`,
the multi-branch results in `AffineWalk.Branches`, the concrete computations in
`AffineWalk.Examples`, and the two examples modulo `9` of the Introduction in
`AffineWalk.Intro`.

| File | Content |
|---|---|
| `AffineWalk.lean` | root module: imports everything, axiom checks of the headline results |
| `AffineWalk/Defs.lean` | the parameters `(p, a, d, m, c)`, `e`, `s`, `w`, `L_b`, `a'`, `κ`, the operators `P_ω`, `P` |
| `AffineWalk/Val.lean` | the `p`-adic valuation on `ℤ/p^a`, capped at `a` |
| `AffineWalk/Order.lean` | multiplicative orders modulo prime powers, lifting the exponent |
| `AffineWalk/Fourier.lean` | the characters of `ℤ/p^a` and the action of powers of `P_ω` on them |
| `AffineWalk/Levels.lean` | upper bound on the Fourier side: level spaces, sweep, periodicity, level drop on characters |
| `AffineWalk/Upper.lean` | the annihilation `(P_ω - W) ∏ (P_ω^{M_i} - ω₀^{M_i}) = 0` (upper bounds of Theorems 1.1 and 4.5) |
| `AffineWalk/Gauss.lean` | non-vanishing of the Gauss periods (Lemma 4.4) |
| `AffineWalk/Lower.lean` | lower bound on the Fourier side: leading term on a character, divisibility lemma |
| `AffineWalk/MinPoly.lean` | Theorems 1.1 and 4.5 over `ℂ` with weights |
| `AffineWalk/CharPoly.lean` | the characteristic polynomial with weights (Proposition 2.3, Theorem 1.2(1)) |
| `AffineWalk/Jordan.lean` | largest Jordan block (`jordanIndex`) and diagonalizability via the minimal polynomial |
| `AffineWalk/Lifting.lean` | Lemma 2.2 for a walk, the two expressions for `κ`, the criterion `κ = 1`, arithmetic of the examples |
| `AffineWalk/Rings.lean` | transfer to other rings and weights: Theorem 1.1 over `ℚ`, `ℤ`, `ℂ`, the kernel in Proposition 2.3, Remark 5.4(i),(ii) |
| `AffineWalk/Spaces.lean` | Sections 2 and 3 on the function side: `V_h`, `F_h`, `X_γ`, `Ψ_j`, eqs. (1)–(3), Lemmas 2.1, 3.1, 3.2, Theorem 3.3 |
| `AffineWalk/Spectrum.lean` | Theorem 1.2, the Motivation paragraph, Corollaries 5.1, 5.2, 5.3, 5.5, Remark 5.4 |
| `AffineWalk/Witness.lean` | Section 4: eq. (4), Lemma 4.1, Theorem 4.2, Proposition 4.3, Remark 4.6 |
| `AffineWalk/Examples.lean` | kernel computations: residue chain (Section 1), `63 π`, the `𝔽₇` example, the `p = 2` example |
| `AffineWalk/Intro.lean` | Section 1, "Two examples modulo 9": the Collatz walk (`d = 2`, `κ = 1`) and `(3, 2, 10, 3, 1)` (`κ = 2`), with minimal and characteristic polynomials, witnesses and Jordan blocks |
| `AffineWalk/Literature.lean` | the Wieferich primes `1093`, `3511` (after Corollary 5.3); the stationary law as the law of `Syrac(ℤ/3^a)`, `a = 2, 3` (after Corollary 5.2); Section 7: Matthews' closed form, the Feix–Muriel–Rouet chain, Tao's congruence |
| `AffineWalk/Multi.lean` | Section 6: Proposition 6.1, the weak bound without (S), Example 6.2, the (S)-counterexamples |

## Correspondence with the paper

Names are relative to `AffineWalk`; `Walk.` results take the walk `W` as an explicit argument
(`W.index_tfae ...`). The hypothesis `hL : W.LTE ∨ W.s = W.a` is explained below.

| Paper | Lean | File |
|---|---|---|
| §1, the two expressions for `κ` | `Walk.kappa_eq_min` | `Lifting` |
| §1, `Q = P/2` is the residue chain of `x ↦ x/2, (mx + c)/2` modulo `p^a` | `Examples.P_single_eq_card`, `Examples.halfMap_cast` | `Examples` |
| §1, Collatz: `Q` is Matthews' matrix `Q_T(3^a)`, every `a` | `Examples.collatz_P_single_eq_card` | `Examples` |
| §1, Two examples modulo 9: the Collatz walk (`λ = 5`, `L = 6`, `κ = 1`, minimal polynomial `(x - 2)(x^6 - 1)`, diagonalizable, every row of `P^6 - 1` is `63 π`) | `Intro.collatzNine_invariants`, `Intro.collatzNine_P_apply`, `Intro.collatzNine_minpoly`, `Intro.collatzNine_charpoly`, `Intro.collatzNine_diag`, `Intro.collatzNine_restart`, `Intro.collatzNine_restart_ring`, `Intro.collatzNine_rank_one` | `Intro` |
| §1, Two examples modulo 9: `(3, 2, 10, 3, 1)` (`L = 1`, `w = 2`, `κ = 2`, `D² f = f(4)`, witness `1_{1}`, minimal polynomial `(x - 2)(x - 1)²`, two blocks of size `2`) | `Intro.tenWalk_invariants`, `Intro.tenWalk_P_apply`, `Intro.tenWalk_D_apply`, `Intro.tenWalk_D_sq_apply`, `Intro.tenWalk_witness`, `Intro.tenWalk_index`, `Intro.tenWalk_minpoly`, `Intro.tenWalk_charpoly`, `Intro.tenWalk_jordan`, `Intro.tenWalk_finrank` | `Intro` |
| §1 Motivation, eigenvalues of `Q` other than `1` have modulus `1/2` | `Walk.norm_eq_half_of_hasEigenvalue_Q`, `Walk.norm_eq_one_of_hasEigenvalue_P` | `Spectrum` |
| Theorem 1.1 (index), (1) ⇔ (2) ⇔ (3) over `ℚ`, odd `p` | `Walk.index_tfae_of_odd`; general form `Walk.index_tfae` (also `Walk.index_tfae_int`, `Walk.index_tfae_complex`, `Walk.index_tfae_of_injective`) | `Spectrum`, `Rings` |
| Theorem 1.1, the least `k ≥ 1` is `κ` | `Walk.isLeast_index_P_of_odd`, `Walk.isLeast_index_P`, `Walk.index_P` | `Spectrum`, `Rings` |
| Theorem 1.1, upper bound over every commutative ring | `Walk.index_upper_of_odd`, `Walk.index_upper`, `Walk.index_P_upper` | `Spectrum`, `Rings` |
| Theorem 1.1, lower bound (every prime) | `Walk.index_P_lower`, `Walk.index_Pw_lower` | `Rings`, `MinPoly` |
| Theorem 1.1 over `ℂ` with weights | `Walk.index_Pw` | `MinPoly` |
| Theorem 1.2(1), characteristic polynomial | `Walk.jordan_charpoly` | `Spectrum` |
| Theorem 1.2(2), eigenvalues | `Walk.hasEigenvalue_P_iff`, `Walk.hasEigenvector_P_two`, `Walk.jordan_two_simple`, `Walk.eigenspace_P_two` | `Spectrum` |
| Theorem 1.2(3), minimal polynomial (both forms) | `Walk.minpoly_P`, `Walk.minpoly_P_cyclotomic` | `Spectrum` |
| Theorem 1.2(3), Jordan blocks: `μ_n`, `μ_n = κ` for `n ∣ L_1`, largest block `κ` | `Walk.jordanIndex_P_primitive`, `Walk.mu_eq_kappa`, `Walk.jordanIndex_P_of_pow_L_one`, `Walk.isGreatest_jordanIndex_P` | `Spectrum` |
| Theorem 1.2(4), diagonalizability | `Walk.isDiagonalizable_P_iff`, `Walk.isDiagonalizable_P_iff'`, `Walk.kappa_eq_one_iff` | `Spectrum`, `Lifting` |
| Theorem 1.2(3),(4) together | `Walk.jordan_structure`, `Walk.jordan_structure_of_odd` | `Spectrum` |
| Eq. (1), `V_h = V_{h-1} ⊕ F_h = V_0 ⊕ F_1 ⊕ ⋯ ⊕ F_h` | `Walk.V_eq_V_pred_oplus_F`, `Walk.iSup_levelPiece`, `Walk.iSupIndep_levelPiece` | `Spaces` |
| Eq. (2), `P^L = ∏ (I + X_{d^t c})`, `D = ∑_{j≥1} Ψ_j(L)` | `Walk.P_pow_ord`, `Walk.D_eq_sum_Psi` | `Spaces` |
| Eq. (3), telescoping | `Walk.Psi_telescope` | `Spaces` |
| Lemma 2.1 | `Walk.Xg_mem_V`, `Walk.Xg_mem_F`, `Walk.Psi_mem_V`, `Walk.D_mem_V` | `Spaces` |
| Lemma 2.2 (lifting the exponent) | `Walk.L_eq_of_odd`, `Walk.L_eq_of_LTE`, `Walk.L_dvd_L`, `Walk.L_eq_mul_iff`, `Walk.residues_eq`, `Walk.L_eq_L_one`, `Walk.injOn_castHom`, `Walk.L_one_dvd`, `ordPow_eq_of_odd` | `Lifting`, `Levels`, `Order` |
| Proposition 2.3 | `Walk.charpoly_Pw`, `Walk.charpoly_P`, `Walk.rootMultiplicity_two_charpoly_P`, `Walk.P_eq_two_smul_iff_rat`, `Walk.P_sub_two_mul_D_pow_eq_zero_iff` | `CharPoly`, `Rings` |
| Lemma 3.1 (fibre sweep) | `Walk.fibre_sweep` (Fourier side: `Walk.sweep`) | `Spaces`, `Levels` |
| Lemma 3.2 (periodicity) and the remark after it | `Walk.periodicity`, `Walk.Psi_ord_eq_zero` (Fourier side: `Walk.Cu_periodic`) | `Spaces`, `Levels` |
| Theorem 3.3 (level drop) | `Walk.level_drop`, `Walk.D_pow_kappa_mem_V_zero`, `Walk.P_sub_two_mul_D_pow_kappa` | `Spaces` |
| Eq. (4) (leading term) | `Walk.eq_leading`, `Walk.D_pow_sub_D1_pow_mem_V`, `Walk.D1_pow_apply` | `Witness` |
| Lemma 4.1 (digits) | `Walk.digits`, `Walk.digitSum_injective`, `Walk.digitSum_fibre` | `Witness` |
| Theorem 4.2 (explicit witness) | `Walk.explicit_witness`, `Walk.explicit_witness_index`, `Walk.explicit_witness_P_sub_two_rat` | `Witness` |
| Proposition 4.3 (`c ≡ 0`) | `Walk.prop_czero` | `Witness` |
| Lemma 4.4 (Gauss periods) | `Walk.gauss_sum_ne_zero` | `Gauss` |
| Theorem 4.5 (minimal polynomial) | `Walk.minpoly_P`, `Walk.minpoly_Pw`, `Walk.minpoly_P_of_odd` | `Spectrum`, `MinPoly` |
| Remark 4.6 (character and real witnesses) | `Walk.rem_gauss`, `Walk.rem_gauss_real_witness`, `Walk.rem_gauss_cos_witness` | `Witness` |
| Corollary 5.1 (exact restart) | `Walk.restart_tfae`, `Walk.restart_tfae_of_odd`, `Walk.existsUnique_stationary` | `Spectrum` |
| Example after Corollary 5.1, `(3, 2, 8, 0, 3)` | `Walk.restartExample_invariants`, `Examples.restartExample_restart` | `Lifting`, `Examples` |
| Corollary 5.2 (Collatz) | `Walk.collatz_invariants`, `Walk.collatz_minpoly`, `Walk.collatz_isDiagonalizable`, `Walk.collatz_restart` | `Lifting`, `Spectrum` |
| `63 π = (0, 8, 16, 0, 11, 4, 0, 2, 22)` is every row of `P^6 - I` (`a = 2`) | `Examples.collatz_two_restart`, `Examples.pi63_sum`, `Examples.pi63_stationary`, `Examples.collatz_two_upper` | `Examples` |
| Paragraph after Corollary 5.2: for `a = 2, 3` the stationary law is the law of Tao's Syracuse random variable `Syrac(ℤ/3^a)` | `syracLaw_two`, `syracLaw_three`, `collatz_two_stationary_eq_syracLaw`, `collatz_three_stationary_eq_syracLaw` | `Literature` |
| Corollary 5.3 (lifting-the-exponent defect) | `Walk.wief_kappa`, `Walk.wief_two_le_w_iff`, `Walk.wiefWalk_isDiagonalizable_iff`, `Walk.forall_wiefWalk_isDiagonalizable_iff`, `Walk.not_isDiagonalizable_iff_of_a_two` | `Lifting`, `Spectrum` |
| Paragraph after Corollary 5.3: the base-2 Wieferich primes `1093`, `3511` (`w = 2`, `ord_p 2 = ord_{p²} 2`, largest block exactly `2`) | `wieferich_1093`, `wieferich_3511`, `Walk.wiefWalk_1093_L_one`, `Walk.wiefWalk_3511_L_one`, `Walk.wiefWalk_1093`, `Walk.wiefWalk_3511` | `Literature` |
| Remark 5.4(i), rings | `Walk.index_upper`, `Walk.index_P_upper`; over `𝔽₇`: `Examples.collatz_two_upper_F7`, `Examples.collatz_two_finrank_maxGenEigenspace_F7`, `Examples.collatz_two_finrank_eigenspace_F7` | `Rings`, `Examples` |
| Remark 5.4(ii), weights | `Walk.index_upper`, `Walk.charpoly_Pw`, `Walk.eigenspace_Pw`, `Walk.isLeast_index_Pw`, `Walk.isLeast_index_Pw_pos`, `Walk.minpoly_Pw`, `Walk.jordan_structure_Pw_pos` | `Rings`, `CharPoly`, `MinPoly`, `Spectrum` |
| Remark 5.4(iii), `p = 2` | `Walk.index_P_lower` (every prime), `Walk.LTE_of_two`, `Walk.index_tfae_of_two`, `Walk.jordan_structure_of_two`, `Walk.minpoly_Pw_of_two`; `c ≡ 0`: `Walk.index_tfae_of_dvd_c`, `Walk.jordan_structure_of_dvd_c`, `Walk.minpoly_Pw_of_dvd_c`; `(2, 3, 3, 2, 1)`: `Walk.twoExample_invariants`, `Examples.twoExample_index` | `Rings`, `Lifting`, `Spectrum`, `Examples` |
| Corollary 5.5 (Jordan exponents) | `Walk.jordanIndex_P_exponents`, `Walk.jordanIndex_P_exponents_of_odd`, `Walk.jordanIndex_P_one_eq_max`, `Walk.jordanIndex_P_eq_one_of_s_le` | `Spectrum` |
| Paragraph after Corollary 5.5 (`v_n`, second form of `μ_n`) | `Walk.isGreatest_a_sub_hn`, `Walk.mu_eq_min` | `Spectrum` |
| Proposition 6.1 | `Branches.level_drop`, `Branches.annihilate_kStar`, `Branches.level_drop_ring`, `Branches.annihilate_ring`, `Branches.annihilate_kStar_odd`; one branch: `Branches.annihilate_ofWalk` | `Multi` |
| §6, the weaker bound without (S) | `Branches.Dm_mem_V_weak`, `Branches.level_drop_weak_ring`, `Branches.annihilate_weak_ring`; odd `p`: `Branches.level_drop_weak_odd`, `Branches.annihilate_weak_odd` | `Multi` |
| §6, generalized Collatz maps have residue chain `P / d` | `Branches.Pm_single_eq_card` | `Multi` |
| (S) cannot be dropped: `p = 3`, `a = 4`, `d ∈ {4, 5, 7}` | `Branches.counterexamples`, `Branches.index_three_cex` | `Multi` |
| Example 6.2 (shift dependence) | `Branches.example_genuine`, `Branches.example_other`, `Branches.example_other_prop`; `3i + c_i ≡ 0 (mod 10)`: `Branches.exGenuine_dvd`; no assignment for the other shifts: `Branches.exOther_three_ones`, `Branches.exOther_no_assignment` | `Multi` |
| §7, Matthews' matrix `Q_T(3)` is `Q = P/2` for the Collatz walk modulo `3`, and his closed form for `Q_T(3)^k`, `k ≥ 1` | `matthewsQ_eq_card`, `matthewsQ_pow`, `collatz_one_halfP`, `collatz_one_halfP_pow`; the case `a = 1` of Corollary 5.2: `matthewsPow_two` | `Literature` |
| §7, the Feix–Muriel–Rouet chain modulo `2^k`: `M_k^t = J` for `t ≥ k`, minimal polynomial `x^k (x - 1)` | `fmrMatrix_pow_self`, `fmrMatrix_pow_of_le`, `fmrMatrix_annihilate`, `minpoly_fmrMatrix` | `Literature` |
| §7, the congruence `2^{2·3^{n-2}} ≡ 1 + 3^{n-1} (mod 3^n)`, `n ≥ 2` (Tao's integrality argument) | `tao_congruence` | `Literature` |

## Conventions and differences from the paper

* **The defect `w`.** `W.w` is the valuation capped at `a`, i.e. `min(w, a)`, with `w = ∞`
  allowed. The paper notes that only `min(w, a)` enters its statements; where the uncapped
  value matters, separate statements are given (`Walk.kappa_eq_one_iff_of_val`,
  `Walk.kappa_eq_one_iff_of_pow_eq_one`, `Walk.wief_kappa_of_val`).
* **The prime.** The paper fixes an odd prime. The general theorems are stated for every prime
  under the hypothesis `hL : W.LTE ∨ W.s = W.a`, where `W.LTE` says `L_b = p L_{b-1}` for
  `w < b ≤ a` (the part of Lemma 2.2 used by the upper bound). It holds for odd `p`
  (`Walk.LTE_or_of_odd`), for `p = 2` and `d ≡ 1 (mod 4)` (`Walk.LTE_or_of_two`), and when
  `c ≡ 0` (`Walk.LTE_or_of_dvd_c`); `_of_odd`, `_of_two` and `_of_dvd_c` variants are given
  for the main theorems. Results the paper states for every prime (Proposition 2.3, the lower
  bound, Proposition 4.3, Lemma 4.4) carry no such hypothesis.
* **Proof route of the upper bound.** The upper bound is proved on the Fourier side, on spans
  of characters (`Levels.lean`, `Upper.lean`). The paper's function-side statements (eqs.
  (1)–(3), Lemmas 2.1, 3.1, 3.2 and Theorem 3.3, with `V_h`, `F_h`, `X_γ`, `Ψ_j(t)`) are
  proved separately in `Spaces.lean`, as stated in the paper, and linked to the Fourier side
  by `Walk.V_eq_Wv`.
* **Jordan blocks and diagonalizability.** "The largest Jordan block of `T` at `μ`" is
  `jordanIndex T μ`, the index at which the kernels of `(T - μ)^k` stabilize; it equals the
  multiplicity of `μ` as a root of the minimal polynomial (`jordanIndex_eq_rootMultiplicity`).
  "Diagonalizable" is `IsDiagonalizable T`: the eigenspaces span the whole space.
* **Rings.** `P` acts on `ZMod W.N → R`. Statements are over `ℂ`, `ℚ`, `ℤ` or a general ring
  as indicated by the paper; the transfer goes through ring homomorphisms (`Rings.lean`).
* **The weak bound without (S).** `Branches.nuWeak` is exactly the paper's level map
  `ν°(h) = max(ν*(h), max_{i,i'} (h - e_i - e_{i'}))` (truncated subtraction, pairs with
  `i = i'` included, `0` for `q = 0`).

Not formalized:

* the asymptotic `‖Q^t − 𝟙π^T‖ ≍ t^{κ−1} 2^{−t}` of the Motivation paragraph (only its
  spectral input, that the eigenvalues of `Q` other than `1` have modulus `1/2`, is formalized);
* the certification sweep of the appendix (exact computation in Python, `../code`);
* the prose and attributions of Section 7, and the general statement of the Matthews school for
  arbitrary generalized Collatz maps (only its explicit instances above are formalized);
* the open Question of Section 6.
