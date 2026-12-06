/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  Section 1, "Two examples modulo 9": the objects of Theorems 1.1 and 1.2 in the two smallest
  cases `(p, a, m, c) = (3, 2, 3, 1)`, with `d = 2` (the Collatz walk, `κ = 1`) and `d = 10`
  (`d ≡ 1 mod 9`, `w = 2`, `κ = 2`). Integer identities are checked by kernel computation
  (`decide +kernel`) through `affineOp`; the statements over `ℂ` are specializations of the
  general theorems of `AffineWalk.Spectrum`.
-/
import AffineWalk.Examples
import AffineWalk.Spectrum

namespace AffineWalk

namespace Intro

open Polynomial Finset Examples

open Walk (collatz)

/-! ### The Collatz walk modulo `9` (`d = 2`) -/

/-- Section 1, first example: for the Collatz walk modulo `9`, `λ = 5`, `e = 1`, `s = 0`,
`L_1 = 2`, `w = 1`, `L = 6` and `κ = 1`. -/
theorem collatzNine_invariants :
    (2 : ZMod collatzNine.N) * 5 = 1 ∧ collatzNine.e = 1 ∧ collatzNine.s = 0 ∧
      collatzNine.L 1 = 2 ∧ collatzNine.w = 1 ∧ collatzNine.ord = 6 ∧ collatzNine.kappa = 1 :=
  ⟨by decide, Walk.collatz_e 2 _, Walk.collatz_s 2 _, Walk.collatz_L_one 2 _,
    Walk.collatz_w 2 _, collatz_two_ord, Walk.collatz_kappa 2 _⟩

/-- Section 1, first example: `(P f)(r) = f(5 r) + f(5 (3 r + 1))`. -/
theorem collatzNine_P_apply (R : Type*) [CommRing R] (f : ZMod collatzNine.N → R)
    (r : ZMod collatzNine.N) : collatzNine.P R f r = f (5 * r) + f (5 * (3 * r + 1)) := by
  rw [collatz_two_P_eq]
  rfl

/-- Section 1, first example: the minimal polynomial of `P` is `(x - 2)(x ^ 6 - 1)`. -/
theorem collatzNine_minpoly : minpoly ℂ (collatzNine.P ℂ) = (X - C 2) * (X ^ 6 - 1) :=
  Walk.collatz_minpoly 2 _

/-- Section 1, first example: the characteristic polynomial of `P` is
`(x - 2)(x ^ 2 - 1)(x ^ 6 - 1)`. -/
theorem collatzNine_charpoly :
    (collatzNine.P ℂ).charpoly = (X - C 2) * (X ^ 2 - 1) * (X ^ 6 - 1) := by
  have h2 : collatzNine.L 2 = 6 := collatz_two_ord
  rw [collatzNine.jordan_charpoly, show Icc 1 collatzNine.a = {1, 2} by decide,
    prod_pair (by decide), Walk.collatz_L_one 2 _, h2]
  have t1 : Nat.totient (collatzNine.p ^ 1) = 2 := by decide
  have t2 : Nat.totient (collatzNine.p ^ 2) = 6 := by decide
  rw [t1, t2]
  norm_num
  ring

/-- Section 1, first example: `P` is diagonalizable, all Jordan blocks at `1` are trivial. -/
theorem collatzNine_diag :
    IsDiagonalizable (collatzNine.P ℂ) ∧ jordanIndex (collatzNine.P ℂ) 1 = 1 :=
  ⟨Walk.collatz_isDiagonalizable 2 _, by
    rw [collatzNine.jordanIndex_P_one (Walk.collatz_hL 2 _), Walk.collatz_kappa]⟩

/-- Section 1, first example: `(P - 2)(P ^ 6 - 1) = 0`, and every row of `P ^ 6 - 1` is
`63 π = (0, 8, 16, 0, 11, 4, 0, 2, 22)` (restating `collatz_two_upper`, `collatz_two_restart`). -/
theorem collatzNine_restart :
    (collatzNine.P ℤ - 2) * (collatzNine.P ℤ ^ 6 - 1) = 0 ∧
      ∀ (f : ZMod collatzNine.N → ℤ) r,
        ((collatzNine.P ℤ ^ 6 - 1 : Module.End ℤ _) f) r = ∑ x, pi63 x * f x := by
  rw [← collatz_two_ord]
  exact ⟨collatz_two_upper, collatz_two_restart⟩

/-! ### The walk `(p, a, d, m, c) = (3, 2, 10, 3, 1)` -/

/-- Section 1, second example: `(p, a, d, m, c) = (3, 2, 10, 3, 1)`. -/
def tenWalk : Walk where
  p := 3
  a := 2
  d := 10
  m := 3
  c := 1
  prime := Nat.prime_three
  one_le_a := by norm_num
  not_dvd_d := by decide
  dvd_m := dvd_rfl

theorem tenWalk_L_one : tenWalk.L 1 = 1 := by
  change orderOf ((10 : ℕ) : ZMod (3 ^ 1)) = 1
  rw [orderOf_eq_one_iff]
  decide

theorem tenWalk_ord : tenWalk.ord = 1 := by
  change orderOf ((10 : ℕ) : ZMod (3 ^ 2)) = 1
  rw [orderOf_eq_one_iff]
  decide

theorem tenWalk_e : tenWalk.e = 1 := by
  change capVal 3 2 3 = 1
  decide

theorem tenWalk_s : tenWalk.s = 0 := by
  change capVal 3 2 1 = 0
  decide

theorem tenWalk_w : tenWalk.w = 2 := by
  change capVal 3 2 (10 ^ tenWalk.L 1 - 1) = 2
  rw [tenWalk_L_one]
  decide

theorem tenWalk_a' : tenWalk.a' = 2 := by
  unfold Walk.a'
  rw [tenWalk_w, tenWalk_s]
  rfl

theorem tenWalk_kappa : tenWalk.kappa = 2 := by
  unfold Walk.kappa
  rw [tenWalk_a', tenWalk_e]

theorem tenWalk_LTE : tenWalk.LTE := tenWalk.LTE_of_odd (by decide)

theorem tenWalk_hL : tenWalk.LTE ∨ tenWalk.s = tenWalk.a := Or.inl tenWalk_LTE

/-- Section 1, second example: `λ = 1`, `e = 1`, `s = 0`, `L = L_1 = 1`, `w = 2`, `a' = 2` and
`κ = 2`; compared with the Collatz walk modulo `9`, of `e`, `s`, `w` only `w` changes. -/
theorem tenWalk_invariants :
    (10 : ZMod tenWalk.N) * 1 = 1 ∧ tenWalk.e = 1 ∧ tenWalk.s = 0 ∧ tenWalk.L 1 = 1 ∧
      tenWalk.ord = 1 ∧ tenWalk.w = 2 ∧ tenWalk.a' = 2 ∧ tenWalk.kappa = 2 ∧ tenWalk.LTE :=
  ⟨by decide, tenWalk_e, tenWalk_s, tenWalk_L_one, tenWalk_ord, tenWalk_w, tenWalk_a',
    tenWalk_kappa, tenWalk_LTE⟩

theorem tenWalk_P_eq (R : Type*) [CommRing R] :
    tenWalk.P R = affineOp R tenWalk.N 1 3 1 :=
  tenWalk.P_eq_affineOp R 1 (by decide)

/-- Section 1, second example: `(P f)(r) = f(r) + f(3 r + 1)`. -/
theorem tenWalk_P_apply (R : Type*) [CommRing R] (f : ZMod tenWalk.N → R) (r : ZMod tenWalk.N) :
    tenWalk.P R f r = f r + f (3 * r + 1) := by
  rw [tenWalk_P_eq]
  change f (1 * r) + f (1 * (3 * r + 1)) = _
  rw [one_mul, one_mul]

/-- Section 1, second example: `D = P ^ L - 1 = P - 1` is `(D f)(r) = f(3 r + 1)`. -/
theorem tenWalk_D_apply (R : Type*) [CommRing R] (f : ZMod tenWalk.N → R)
    (r : ZMod tenWalk.N) : ((tenWalk.P R ^ tenWalk.ord - 1) f) r = f (3 * r + 1) := by
  rw [tenWalk_ord, pow_one, LinearMap.sub_apply, Pi.sub_apply, tenWalk_P_apply,
    one_apply_eq_self, add_sub_cancel_left]

/-- Section 1, second example: `(D ^ 2 f)(r) = f(4)` for every `f` and `r`. -/
theorem tenWalk_D_sq_apply (R : Type*) [CommRing R] (f : ZMod tenWalk.N → R)
    (r : ZMod tenWalk.N) :
    (((tenWalk.P R ^ tenWalk.ord - 1) ^ 2 : Module.End R _) f) r = f 4 := by
  rw [sq, mul_apply_eq_comp, tenWalk_D_apply, tenWalk_D_apply]
  congr 1
  have h : (9 : ZMod tenWalk.N) = 0 := by decide
  linear_combination r * h

/-- Section 1, second example: for `f = 1_{1}`, `D f` is the indicator of `3 ℤ / 9 ℤ`, and
`((P - 2) D f)(0) = -1`. -/
theorem tenWalk_witness :
    (∀ r : ZMod tenWalk.N, ((tenWalk.P ℤ - 1) (Pi.single 1 1)) r =
      if 3 ∣ r.val then 1 else 0) ∧
    ((tenWalk.P ℤ - 2) * (tenWalk.P ℤ - 1)) (Pi.single 1 1) 0 = -1 := by
  rw [tenWalk_P_eq]
  decide +kernel

/-- Section 1, second example (Theorem 1.1 with `κ = 2`): over `ℤ`,
`(P - 2)(P - 1) ≠ 0 = (P - 2)(P - 1) ^ 2`, where `P - 1 = P ^ L - 1`. -/
theorem tenWalk_index :
    (tenWalk.P ℤ - 2) * (tenWalk.P ℤ ^ tenWalk.ord - 1) ≠ 0 ∧
      (tenWalk.P ℤ - 2) * (tenWalk.P ℤ ^ tenWalk.ord - 1) ^ 2 = 0 := by
  rw [tenWalk_ord, pow_one]
  refine ⟨fun h => ?_, ?_⟩
  · have h0 := congrArg (fun T : Module.End ℤ _ => T (Pi.single 1 1) 0) h
    simp only [tenWalk_witness.2, LinearMap.zero_apply, Pi.zero_apply] at h0
    exact absurd h0 (by decide)
  · rw [tenWalk_P_eq]
    exact end_ext_single (by decide +kernel)

/-- Section 1, second example: the minimal polynomial of `P` is `(x - 2)(x - 1) ^ 2`, as given
by Theorem 1.2(3) with `a' = 2`, `g_0 = 2`, `g_1 = 1` and `L_2 = L_1 = 1`. -/
theorem tenWalk_minpoly : minpoly ℂ (tenWalk.P ℂ) = (X - C 2) * (X - 1) ^ 2 := by
  have hg0 : tenWalk.g 0 = 2 := rfl
  have hg1 : tenWalk.g 1 = 1 := by
    simp only [Walk.g, one_ne_zero, ite_false, one_mul, tenWalk_a', tenWalk_e]
  have hL2 : tenWalk.L 2 = 1 := tenWalk_ord
  rw [tenWalk.minpoly_P tenWalk_hL, tenWalk_kappa, prod_range_succ, prod_range_one, hg0, hg1,
    hL2, tenWalk_L_one, pow_one, sq]

/-- Section 1, second example: the characteristic polynomial of `P` is `(x - 2)(x - 1) ^ 8`. -/
theorem tenWalk_charpoly : (tenWalk.P ℂ).charpoly = (X - C 2) * (X - 1) ^ 8 := by
  have hL2 : tenWalk.L 2 = 1 := tenWalk_ord
  rw [tenWalk.jordan_charpoly, show Icc 1 tenWalk.a = {1, 2} by decide, prod_pair (by decide),
    tenWalk_L_one, hL2]
  have t1 : Nat.totient (tenWalk.p ^ 1) = 2 := by decide
  have t2 : Nat.totient (tenWalk.p ^ 2) = 6 := by decide
  rw [t1, t2]
  simp only [pow_one, Nat.div_one]
  ring

/-- Section 1, second example: the largest Jordan block of `P` (at the eigenvalue `1`) has size
`2`, and `P` is not diagonalizable. -/
theorem tenWalk_jordan :
    jordanIndex (tenWalk.P ℂ) 1 = 2 ∧ (∀ μ, jordanIndex (tenWalk.P ℂ) μ ≤ 2) ∧
      ¬ IsDiagonalizable (tenWalk.P ℂ) := by
  refine ⟨by rw [tenWalk.jordanIndex_P_one tenWalk_hL, tenWalk_kappa], fun μ => ?_, ?_⟩
  · rw [← tenWalk_kappa]
    exact tenWalk.jordanIndex_P_le tenWalk_hL μ
  · rw [tenWalk.isDiagonalizable_P_iff tenWalk_hL, tenWalk_kappa]
    decide

/-! ### Ranks and Jordan blocks at `1` -/

section Ranks

variable (K : Type*) [Field K]

private theorem tenWalk_D_apply' (f : ZMod tenWalk.N → K) (r : ZMod tenWalk.N) :
    ((tenWalk.P K - 1) f) r = f (3 * r + 1) := by
  have h := tenWalk_D_apply K f r
  rwa [tenWalk_ord, pow_one] at h

private theorem tenWalk_D_sq_apply' (f : ZMod tenWalk.N → K) (r : ZMod tenWalk.N) :
    (((tenWalk.P K - 1) ^ 2 : Module.End K _) f) r = f 4 := by
  have h := tenWalk_D_sq_apply K f r
  rwa [tenWalk_ord, pow_one] at h

/-- The points `1, 4, 7` (the image of `r ↦ 3 r + 1`). -/
private def idx3 : Fin 3 → ZMod tenWalk.N := ![1, 4, 7]

/-- The point `4`. -/
private def idx1 : Fin 1 → ZMod tenWalk.N := ![4]

/-- If `ker T = ker (f ↦ f ∘ idx)` for an injective `idx : Fin n → ZMod 9`, then
`dim ker T = 9 - n` and `dim range T = n`. -/
private theorem finrank_of_ker_eq {n : ℕ} (T : Module.End K (ZMod tenWalk.N → K))
    (idx : Fin n → ZMod tenWalk.N) (hidx : Function.Injective idx)
    (h : LinearMap.ker T = LinearMap.ker (LinearMap.funLeft K K idx)) :
    Module.finrank K (LinearMap.ker T) + n = 9 ∧ Module.finrank K (LinearMap.range T) = n := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.funLeft K K idx)
  have h2 := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective K K idx hidx),
    finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, ZMod.card] at h1
  rw [Module.finrank_fintype_fun_eq_card, ZMod.card, h] at h2
  change n + _ = 9 at h1
  change _ + _ = 9 at h2
  exact ⟨by rw [h]; omega, by omega⟩

private theorem tenWalk_ker_D :
    LinearMap.ker (tenWalk.P K - 1) = LinearMap.ker (LinearMap.funLeft K K idx3) := by
  have hcov : ∀ i : Fin 3, ∃ r : ZMod tenWalk.N, 3 * r + 1 = idx3 i := by decide
  have hin : ∀ r : ZMod tenWalk.N, ∃ i : Fin 3, 3 * r + 1 = idx3 i := by decide
  ext f
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    funext i
    obtain ⟨r, hr⟩ := hcov i
    have h' := congrFun h r
    rw [tenWalk_D_apply', hr] at h'
    exact h'
  · intro h
    funext r
    obtain ⟨i, hi⟩ := hin r
    rw [tenWalk_D_apply', hi]
    exact congrFun h i

private theorem tenWalk_ker_D_sq :
    LinearMap.ker ((tenWalk.P K - 1) ^ 2) = LinearMap.ker (LinearMap.funLeft K K idx1) := by
  ext f
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    funext i
    have h' := congrFun h 0
    rw [tenWalk_D_sq_apply'] at h'
    rw [Subsingleton.elim i 0]
    exact h'
  · intro h
    funext r
    rw [tenWalk_D_sq_apply']
    exact congrFun h 0

/-- Section 1, second example, last sentence: over any field `K` (e.g. `ℚ` or `ℂ`),
`dim ker (P - 1) = 6` and `dim ker (P - 1) ^ 2 = 8`; equivalently `D = P - 1` has rank `3` and
`D ^ 2` has rank `1`. Indeed `ker D = {f | f 1 = f 4 = f 7 = 0}` and `ker D ^ 2 = {f | f 4 = 0}`.
Hence the eigenvalue `1` (of algebraic multiplicity `8`, `tenWalk_charpoly`) carries
`dim ker (P - 1) = 6` Jordan blocks, of which `dim ker (P - 1) ^ 2 - dim ker (P - 1) = 2` have
size `≥ 2`; as all blocks have size `≤ 2` (`tenWalk_jordan`), these are two blocks of size `2`
and four of size `1`. -/
theorem tenWalk_finrank :
    Module.finrank K (LinearMap.ker (tenWalk.P K - 1)) = 6 ∧
      Module.finrank K (LinearMap.ker ((tenWalk.P K - 1) ^ 2)) = 8 ∧
      Module.finrank K (LinearMap.range (tenWalk.P K - 1)) = 3 ∧
      Module.finrank K (LinearMap.range ((tenWalk.P K - 1) ^ 2)) = 1 := by
  obtain ⟨h1, h2⟩ := finrank_of_ker_eq K _ idx3 (by decide) (tenWalk_ker_D K)
  obtain ⟨h3, h4⟩ := finrank_of_ker_eq K _ idx1 (by decide) (tenWalk_ker_D_sq K)
  exact ⟨by omega, by omega, h2, h4⟩

/-- Section 1, first example, over any commutative ring `R`: every row of `P ^ 6 - 1` is
`63 π = (0, 8, 16, 0, 11, 4, 0, 2, 22)` (transported from `ℤ` along `ℤ → R`). -/
theorem collatzNine_restart_ring (R : Type*) [CommRing R] (f : ZMod collatzNine.N → R)
    (r : ZMod collatzNine.N) :
    ((collatzNine.P R ^ 6 - 1 : Module.End R _) f) r = ∑ x, (pi63 x : R) * f x := by
  have hP := collatzNine.intertwines_Pw (Int.castRingHom R) 1 1
  rw [map_one] at hP
  have hI := (hP.pow 6).sub Intertwines.one
  have key : ∀ x,
      ((collatzNine.P R ^ 6 - 1 : Module.End R _) (Pi.single x 1)) r = (pi63 x : R) := by
    intro x
    have h1 := congrFun (hI (Pi.single x 1)) r
    rw [ringHom_comp_single] at h1
    have h := collatz_two_restart (Pi.single x 1) r
    rw [collatz_two_ord, Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)] at h
    simp only [Function.comp_apply, Pi.single_eq_same, mul_one] at h h1
    change (collatzNine.P R ^ 6 - 1 : Module.End R _) (Pi.single x 1) r =
      (Int.castRingHom R) ((collatzNine.P ℤ ^ 6 - 1 : Module.End ℤ _) (Pi.single x 1) r) at h1
    rw [h1, h, eq_intCast]
  rw [end_apply_eq_sum_single]
  exact Finset.sum_congr rfl fun x _ => by rw [key, mul_comm]

/-- Section 1, first example: over a field `K` of characteristic `0`, `P ^ 6 - 1` has rank one:
its range is spanned by the constant function `1`. -/
theorem collatzNine_rank_one [CharZero K] :
    LinearMap.range (collatzNine.P K ^ 6 - 1) = K ∙ (1 : ZMod collatzNine.N → K) ∧
      Module.finrank K (LinearMap.range (collatzNine.P K ^ 6 - 1)) = 1 := by
  have hr : LinearMap.range (collatzNine.P K ^ 6 - 1) = K ∙ (1 : ZMod collatzNine.N → K) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨∑ x, (pi63 x : K) * f x, funext fun r => ?_⟩
      rw [collatzNine_restart_ring]
      simp
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      refine ⟨(8 : K)⁻¹ • Pi.single 1 1, funext fun r => ?_⟩
      rw [map_smul, Pi.smul_apply, collatzNine_restart_ring,
        Finset.sum_eq_single 1 (fun y _ hy => by simp [hy]) (by simp)]
      have h8 : (pi63 1 : K) = 8 := by
        have : pi63 1 = 8 := by decide
        rw [this]
        norm_num
      simp [h8]
  refine ⟨hr, ?_⟩
  rw [hr, finrank_span_singleton]
  exact fun h => one_ne_zero (congrFun h 0)

end Ranks

end Intro

end AffineWalk
