/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  Change of rings. The results over `ℂ` are transferred to the rings of the paper: the upper bound
  `(P_ω - W)(P_ω^L - ω₀^L)^κ = 0` over every commutative ring with arbitrary weights
  (Remark 5.4(i),(ii)), Theorem 1.1 over every ring of characteristic zero, and the kernel
  `ker(P - 2) = V_0` of Proposition 2.3 over `ℂ`, `ℚ` and `ℤ`.
-/
import AffineWalk.MinPoly
import AffineWalk.CharPoly

namespace AffineWalk

open Polynomial

/-! ### Naturality under ring homomorphisms -/

section Naturality

variable {ι R S : Type*} [CommRing R] [CommRing S]

/-- `φ : R →+* S` intertwines the `R`-linear endomorphism `T` of `ι → R` with the `S`-linear
endomorphism `T'` of `ι → S`: `T' (φ ∘ f) = φ ∘ T f` for every `f`. -/
def Intertwines (φ : R →+* S) (T : Module.End R (ι → R)) (T' : Module.End S (ι → S)) : Prop :=
  ∀ f : ι → R, T' (φ ∘ f) = φ ∘ T f

namespace Intertwines

variable {φ : R →+* S} {T U : Module.End R (ι → R)} {T' U' : Module.End S (ι → S)}

theorem one : Intertwines φ (1 : Module.End R (ι → R)) 1 := fun _ => rfl

theorem mul (hT : Intertwines φ T T') (hU : Intertwines φ U U') :
    Intertwines φ (T * U) (T' * U') := fun f => by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hU, hT]

theorem pow (hT : Intertwines φ T T') (n : ℕ) : Intertwines φ (T ^ n) (T' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hT

theorem sub (hT : Intertwines φ T T') (hU : Intertwines φ U U') :
    Intertwines φ (T - U) (T' - U') := fun f => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, hT, hU]
  funext r
  simp

theorem smul (hT : Intertwines φ T T') (z : R) : Intertwines φ (z • T) (φ z • T') := fun f => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hT]
  funext r
  simp

end Intertwines

/-- The indicator functions `Pi.single x 1` are fixed by every ring homomorphism. -/
theorem ringHom_comp_single [DecidableEq ι] (φ : R →+* S) (x : ι) :
    φ ∘ (Pi.single x 1 : ι → R) = Pi.single x 1 := by
  funext y
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Every function `ι → R` is the `R`-combination `∑ x, f x • 1_x` of indicator functions. -/
theorem eq_sum_smul_single [Fintype ι] [DecidableEq ι] (f : ι → R) :
    f = ∑ x, f x • (Pi.single x 1 : ι → R) := by
  conv_lhs => rw [← Finset.univ_sum_single f]
  refine Finset.sum_congr rfl fun x _ => ?_
  funext y
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- An `R`-linear endomorphism of `ι → R` is zero iff it kills the indicator functions. -/
theorem end_eq_zero_iff_single [Finite ι] [DecidableEq ι] (T : Module.End R (ι → R)) :
    T = 0 ↔ ∀ x : ι, T (Pi.single x 1) = 0 := by
  refine ⟨fun h x => by rw [h, LinearMap.zero_apply], fun h => ?_⟩
  refine (Pi.basisFun R ι).ext fun x => ?_
  rw [Pi.basisFun_apply, h x, LinearMap.zero_apply]

namespace Intertwines

variable {φ : R →+* S} {T : Module.End R (ι → R)} {T' : Module.End S (ι → S)}

/-- An identity `T = 0` over `R` is carried to `S`. -/
theorem eq_zero [Finite ι] [DecidableEq ι] (h : Intertwines φ T T') (hT : T = 0) : T' = 0 := by
  refine (end_eq_zero_iff_single T').mpr fun x => ?_
  rw [← ringHom_comp_single φ x, h, hT, LinearMap.zero_apply]
  funext r
  simp

/-- An identity `T' = 0` over `S` descends to `R` along an injective `φ`. -/
theorem eq_zero_of_injective (h : Intertwines φ T T') (hφ : Function.Injective φ) (hT' : T' = 0) :
    T = 0 := by
  refine LinearMap.ext fun f => funext fun r => ?_
  have h1 := congrFun (h f) r
  rw [hT', LinearMap.zero_apply] at h1
  rw [LinearMap.zero_apply, Pi.zero_apply, ← map_eq_zero_iff φ hφ]
  exact h1.symm

end Intertwines

end Naturality

namespace Walk

variable (W : Walk)

/-- Naturality of `P_ω`: `P_{φ ω} (φ ∘ f) = φ ∘ P_ω f` for a ring homomorphism `φ`. -/
theorem Pw_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ω₀ ω₁ : R)
    (f : ZMod W.N → R) : W.Pw S (φ ω₀) (φ ω₁) (φ ∘ f) = φ ∘ W.Pw R ω₀ ω₁ f := by
  funext r
  simp

theorem intertwines_Pw {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ω₀ ω₁ : R) :
    Intertwines φ (W.Pw R ω₀ ω₁) (W.Pw S (φ ω₀) (φ ω₁)) :=
  W.Pw_map φ ω₀ ω₁

/-- The operator `(P_ω - (ω₀ + ω₁)) (P_ω^L - ω₀^L)^k` of Theorem 1.1 and Remark 5.4(ii). -/
noncomputable def indexOp (R : Type*) [CommRing R] (ω₀ ω₁ : R) (k : ℕ) :
    Module.End R (ZMod W.N → R) :=
  (W.Pw R ω₀ ω₁ - (ω₀ + ω₁) • 1) * (W.Pw R ω₀ ω₁ ^ W.ord - ω₀ ^ W.ord • 1) ^ k

theorem intertwines_indexOp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (ω₀ ω₁ : R) (k : ℕ) :
    Intertwines φ (W.indexOp R ω₀ ω₁ k) (W.indexOp S (φ ω₀) (φ ω₁) k) := by
  have hP := W.intertwines_Pw φ ω₀ ω₁
  have h1 := (Intertwines.one (φ := φ) (ι := ZMod W.N)).smul (ω₀ + ω₁)
  have h2 := (Intertwines.one (φ := φ) (ι := ZMod W.N)).smul (ω₀ ^ W.ord)
  rw [map_add] at h1
  rw [map_pow] at h2
  exact (hP.sub h1).mul (((hP.pow W.ord).sub h2).pow k)

theorem indexOp_one_one (R : Type*) [CommRing R] (k : ℕ) :
    W.indexOp R 1 1 k = (W.P R - 2) * (W.P R ^ W.ord - 1) ^ k := by
  rw [indexOp, P, one_pow, one_smul, add_smul, one_smul, one_add_one_eq_two]

/-- An identity `indexOp = 0` valid over `ℂ` for all weights holds over every commutative ring
for all weights: its entries are integer polynomials in `ω₀, ω₁` vanishing on `ℂ²`. -/
theorem indexOp_eq_zero_of_complex {k : ℕ} (hC : ∀ ω₀ ω₁ : ℂ, W.indexOp ℂ ω₀ ω₁ k = 0)
    (R : Type*) [CommRing R] (ω₀ ω₁ : R) : W.indexOp R ω₀ ω₁ k = 0 := by
  have hA : W.indexOp (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 0) (MvPolynomial.X 1) k = 0 := by
    refine (end_eq_zero_iff_single _).mpr fun x => funext fun r => ?_
    apply MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [Pi.zero_apply, map_zero]
    refine MvPolynomial.funext fun v => ?_
    rw [MvPolynomial.eval_map, map_zero]
    have h := congrFun (W.intertwines_indexOp (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) v)
      (MvPolynomial.X 0) (MvPolynomial.X 1) k (Pi.single x 1)) r
    rw [ringHom_comp_single, hC, LinearMap.zero_apply] at h
    exact h.symm
  have h := (W.intertwines_indexOp (MvPolynomial.eval₂Hom (Int.castRingHom R) ![ω₀, ω₁])
    (MvPolynomial.X 0) (MvPolynomial.X 1) k).eq_zero hA
  simpa using h

/-- Remark 5.4(i),(ii) (scope: rings and weights). The upper bound of Theorem 1.1 holds over
every commutative ring and for arbitrary weights:
`(P_ω - (ω₀ + ω₁)) (P_ω^L - ω₀^L)^k = 0` for `k ≥ κ`. -/
theorem index_upper (R : Type*) [CommRing R] (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : R) {k : ℕ}
    (hk : W.kappa ≤ k) :
    (W.Pw R ω₀ ω₁ - (ω₀ + ω₁) • 1) * (W.Pw R ω₀ ω₁ ^ W.ord - ω₀ ^ W.ord • 1) ^ k = 0 :=
  W.indexOp_eq_zero_of_complex (fun ω₀ ω₁ => W.index_Pw_upper hL ω₀ ω₁ hk) R ω₀ ω₁

/-- Remark 5.4(i), unweighted: `(P - 2)(P^L - 1)^k = 0` over every commutative ring, `k ≥ κ`. -/
theorem index_P_upper (R : Type*) [CommRing R] (hL : W.LTE ∨ W.s = W.a) {k : ℕ}
    (hk : W.kappa ≤ k) : (W.P R - 2) * (W.P R ^ W.ord - 1) ^ k = 0 := by
  rw [← W.indexOp_one_one]
  exact W.index_upper R hL 1 1 hk

/-- Remark 5.4(iii): the lower bound of Theorem 1.1 over any ring of characteristic zero, for
every prime `p` (no lifting-the-exponent hypothesis): `(P - 2)(P^L - 1)^k = 0` forces `k ≥ κ`. -/
theorem index_P_lower (R : Type*) [CommRing R] [CharZero R] {k : ℕ}
    (h : (W.P R - 2) * (W.P R ^ W.ord - 1) ^ k = 0) : W.kappa ≤ k := by
  rw [← W.indexOp_one_one] at h
  have hR := W.intertwines_indexOp (Int.castRingHom R) 1 1 k
  rw [map_one] at hR
  have hZ := hR.eq_zero_of_injective Int.cast_injective h
  have hC := (W.intertwines_indexOp (Int.castRingHom ℂ) 1 1 k).eq_zero hZ
  rw [map_one] at hC
  exact W.index_Pw_lower 1 1 one_ne_zero one_ne_zero hC

/-- Theorem 1.1 (index), (1) ⟺ (3), over every commutative ring of characteristic zero:
`(P - 2)(P^L - 1)^k = 0 ↔ k ≥ κ`. -/
theorem index_P (R : Type*) [CommRing R] [CharZero R] (hL : W.LTE ∨ W.s = W.a) (k : ℕ) :
    (W.P R - 2) * (W.P R ^ W.ord - 1) ^ k = 0 ↔ W.kappa ≤ k :=
  ⟨W.index_P_lower R, W.index_P_upper R hL⟩

/-- Theorem 1.1, last sentence: the least `k ≥ 1` with `(P - 2)(P^L - 1)^k = 0` is `κ`. -/
theorem isLeast_index_P (R : Type*) [CommRing R] [CharZero R] (hL : W.LTE ∨ W.s = W.a) :
    IsLeast {k | 1 ≤ k ∧ (W.P R - 2) * (W.P R ^ W.ord - 1) ^ k = 0} W.kappa :=
  ⟨⟨W.one_le_kappa, (W.index_P R hL _).mpr le_rfl⟩, fun _ hk => (W.index_P R hL _).mp hk.2⟩

/-! ### The kernel of `P - 2` (Proposition 2.3) -/

/-- If `W^L ≠ ω₀^L`, where `W = ω₀ + ω₁`, then `W` is a simple root of `det(x - P_ω)`. -/
theorem rootMultiplicity_charpoly_Pw (ω₀ ω₁ : ℂ) (hW : (ω₀ + ω₁) ^ W.ord ≠ ω₀ ^ W.ord) :
    (W.Pw ℂ ω₀ ω₁).charpoly.rootMultiplicity (ω₀ + ω₁) = 1 := by
  set Q : ℂ[X] := ∏ j ∈ Finset.Icc 1 W.a,
    (X ^ W.L j - C (ω₀ ^ W.L j)) ^ (Nat.totient (W.p ^ j) / W.L j) with hQdef
  have hQ : Q.eval (ω₀ + ω₁) ≠ 0 := by
    rw [hQdef, eval_prod, Finset.prod_ne_zero_iff]
    intro j hj
    rw [eval_pow]
    refine pow_ne_zero _ ?_
    simp only [eval_sub, eval_pow, eval_X, eval_C, ne_eq, sub_eq_zero]
    intro hi
    obtain ⟨q, hq⟩ := W.L_dvd_L (Finset.mem_Icc.mp hj).2
    exact hW (by rw [ord, hq, pow_mul, pow_mul, hi])
  have hQ0 : Q ≠ 0 := fun h => hQ (by rw [h, eval_zero])
  rw [W.charpoly_Pw, ← hQdef, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hQ0),
    rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero hQ]

/-- Remark 5.4(ii): if `W^L ≠ ω₀^L`, where `W = ω₀ + ω₁`, the `W`-eigenspace of `P_ω` over `ℂ` is
the line of constants. -/
theorem eigenspace_Pw (ω₀ ω₁ : ℂ) (hW : (ω₀ + ω₁) ^ W.ord ≠ ω₀ ^ W.ord) :
    (W.Pw ℂ ω₀ ω₁).eigenspace (ω₀ + ω₁) = Submodule.span ℂ {fun _ : ZMod W.N => (1 : ℂ)} := by
  have h1 : (fun _ : ZMod W.N => (1 : ℂ)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hle : Submodule.span ℂ {fun _ : ZMod W.N => (1 : ℂ)} ≤
      (W.Pw ℂ ω₀ ω₁).eigenspace (ω₀ + ω₁) := by
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Module.End.mem_eigenspace_iff]
    exact W.Pw_const ω₀ ω₁ 1
  refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  rw [finrank_span_singleton h1, ← W.rootMultiplicity_charpoly_Pw ω₀ ω₁ hW]
  exact LinearMap.finrank_eigenspace_le _ _

/-- Remark 5.4(ii), kernel: if `W^L ≠ ω₀^L`, where `W = ω₀ + ω₁`, then
`P_ω f = W f` iff `f` is constant. -/
theorem Pw_eq_smul_iff (ω₀ ω₁ : ℂ) (hW : (ω₀ + ω₁) ^ W.ord ≠ ω₀ ^ W.ord)
    (f : ZMod W.N → ℂ) : W.Pw ℂ ω₀ ω₁ f = (ω₀ + ω₁) • f ↔ ∃ z : ℂ, f = fun _ => z := by
  rw [← Module.End.mem_eigenspace_iff, W.eigenspace_Pw ω₀ ω₁ hW, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, funext fun _ => by simp⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, funext fun _ => by simp⟩

theorem two_pow_ord_ne : ((1 : ℂ) + 1) ^ W.ord ≠ 1 ^ W.ord := by
  rw [one_add_one_eq_two, one_pow]
  have h : 1 < 2 ^ W.ord := Nat.one_lt_two_pow (W.L_pos _).ne'
  exact_mod_cast h.ne'

/-- Proposition 2.3: `2` is a simple eigenvalue of `P` (over `ℂ`). -/
theorem rootMultiplicity_two_charpoly_P : (W.P ℂ).charpoly.rootMultiplicity 2 = 1 := by
  rw [P, ← one_add_one_eq_two]
  exact W.rootMultiplicity_charpoly_Pw 1 1 W.two_pow_ord_ne

/-- Proposition 2.3, kernel: over any ring `R` embedded in `ℂ` (e.g. `ℂ`, `ℝ`, `ℚ`, `ℤ`),
`P f = 2 f` iff `f` is constant, i.e. `ker(P - 2) = V_0`. -/
theorem P_eq_two_smul_iff_of_injective {R : Type*} [CommRing R] (φ : R →+* ℂ)
    (hφ : Function.Injective φ) (f : ZMod W.N → R) :
    W.P R f = (2 : R) • f ↔ ∃ z : R, f = fun _ => z := by
  constructor
  · intro h
    have hC : W.Pw ℂ 1 1 (φ ∘ f) = (1 + 1 : ℂ) • (φ ∘ f) := by
      have h2 := W.Pw_map φ 1 1 f
      rw [map_one] at h2
      rw [h2, ← P, h]
      funext r
      simp [one_add_one_eq_two, map_ofNat]
    obtain ⟨z, hz⟩ := (W.Pw_eq_smul_iff 1 1 W.two_pow_ord_ne (φ ∘ f)).mp hC
    refine ⟨f 0, funext fun r => hφ ?_⟩
    have h0 := congrFun hz 0
    have hr := congrFun hz r
    simp only [Function.comp_apply] at h0 hr
    rw [hr, h0]
  · rintro ⟨z, rfl⟩
    funext r
    simp [P, two_mul]

/-- Proposition 2.3, kernel over `ℂ`: `P f = 2 f` iff `f` is constant. -/
theorem P_eq_two_smul_iff_complex (f : ZMod W.N → ℂ) :
    W.P ℂ f = (2 : ℂ) • f ↔ ∃ z : ℂ, f = fun _ => z :=
  W.P_eq_two_smul_iff_of_injective (RingHom.id ℂ) Function.injective_id f

/-- Proposition 2.3, kernel over `ℚ` (the space of the paper): `ker(P - 2) = V_0`. -/
theorem P_eq_two_smul_iff_rat (f : ZMod W.N → ℚ) :
    W.P ℚ f = (2 : ℚ) • f ↔ ∃ z : ℚ, f = fun _ => z :=
  W.P_eq_two_smul_iff_of_injective (Rat.castHom ℂ) Rat.cast_injective f

/-- Proposition 2.3, kernel over `ℤ`. -/
theorem P_eq_two_smul_iff_int (f : ZMod W.N → ℤ) :
    W.P ℤ f = (2 : ℤ) • f ↔ ∃ z : ℤ, f = fun _ => z :=
  W.P_eq_two_smul_iff_of_injective (Int.castRingHom ℂ) Int.cast_injective f

/-- Proposition 2.3, last clause, for an arbitrary endomorphism `T` in place of `D^k`:
`(P - 2) T = 0` iff `T f` is constant for every `f` (over a ring embedded in `ℂ`). -/
theorem P_sub_two_mul_eq_zero_iff {R : Type*} [CommRing R] (φ : R →+* ℂ)
    (hφ : Function.Injective φ) (T : Module.End R (ZMod W.N → R)) :
    (W.P R - 2) * T = 0 ↔ ∀ f, ∃ z : R, T f = fun _ => z := by
  rw [LinearMap.ext_iff]
  refine forall_congr' fun f => ?_
  rw [← W.P_eq_two_smul_iff_of_injective φ hφ, mul_apply_eq_comp, LinearMap.sub_apply,
    LinearMap.zero_apply, sub_eq_zero,
    show (2 : Module.End R (ZMod W.N → R)) = (2 : R) • 1 by rw [two_smul, one_add_one_eq_two],
    LinearMap.smul_apply, one_apply_eq_self]

/-- Proposition 2.3, last clause: for every `k`, `(P - 2) D^k = 0` iff `D^k f ∈ V_0` for every
`f`, where `D = P^L - 1` (over a ring embedded in `ℂ`). -/
theorem P_sub_two_mul_D_pow_eq_zero_iff {R : Type*} [CommRing R] (φ : R →+* ℂ)
    (hφ : Function.Injective φ) (k : ℕ) :
    (W.P R - 2) * (W.P R ^ W.ord - 1) ^ k = 0 ↔
      ∀ f, ∃ z : R, ((W.P R ^ W.ord - 1) ^ k) f = fun _ => z :=
  W.P_sub_two_mul_eq_zero_iff φ hφ _

/-! ### Theorem 1.1 in full -/

/-- Theorem 1.1 (index), over a ring `R` embedded in `ℂ`: for every `k ≥ 0` the following are
equivalent: (1) `(P - 2)(P^L - 1)^k = 0`; (2) `(P^L - 1)^k f` is constant for every `f`;
(3) `k ≥ κ`. -/
theorem index_tfae_of_injective (hL : W.LTE ∨ W.s = W.a) {R : Type*} [CommRing R]
    (φ : R →+* ℂ) (hφ : Function.Injective φ) (k : ℕ) :
    List.TFAE [(W.P R - 2) * (W.P R ^ W.ord - 1) ^ k = 0,
      ∀ f, ∃ z : R, ((W.P R ^ W.ord - 1) ^ k) f = fun _ => z,
      W.kappa ≤ k] := by
  have : CharZero R := φ.charZero
  tfae_have 1 ↔ 2 := W.P_sub_two_mul_D_pow_eq_zero_iff φ hφ k
  tfae_have 1 ↔ 3 := W.index_P R hL k
  tfae_finish

/-- Theorem 1.1 (index) over `ℚ`, the setting of the paper. -/
theorem index_tfae (hL : W.LTE ∨ W.s = W.a) (k : ℕ) :
    List.TFAE [(W.P ℚ - 2) * (W.P ℚ ^ W.ord - 1) ^ k = 0,
      ∀ f, ∃ z : ℚ, ((W.P ℚ ^ W.ord - 1) ^ k) f = fun _ => z,
      W.kappa ≤ k] :=
  W.index_tfae_of_injective hL (Rat.castHom ℂ) Rat.cast_injective k

/-- Theorem 1.1 (index) over `ℂ`. -/
theorem index_tfae_complex (hL : W.LTE ∨ W.s = W.a) (k : ℕ) :
    List.TFAE [(W.P ℂ - 2) * (W.P ℂ ^ W.ord - 1) ^ k = 0,
      ∀ f, ∃ z : ℂ, ((W.P ℂ ^ W.ord - 1) ^ k) f = fun _ => z,
      W.kappa ≤ k] :=
  W.index_tfae_of_injective hL (RingHom.id ℂ) Function.injective_id k

/-- Theorem 1.1 (index) over `ℤ`. -/
theorem index_tfae_int (hL : W.LTE ∨ W.s = W.a) (k : ℕ) :
    List.TFAE [(W.P ℤ - 2) * (W.P ℤ ^ W.ord - 1) ^ k = 0,
      ∀ f, ∃ z : ℤ, ((W.P ℤ ^ W.ord - 1) ^ k) f = fun _ => z,
      W.kappa ≤ k] :=
  W.index_tfae_of_injective hL (Int.castRingHom ℂ) Int.cast_injective k

/-! ### Weights (Remark 5.4(ii)) -/

/-- Remark 5.4(ii), lower bound, over a ring embedded in `ℂ`, for every prime `p`: if
`ω₀ ω₁ ≠ 0` and `(P_ω - (ω₀ + ω₁))(P_ω^L - ω₀^L)^k = 0`, then `k ≥ κ`. -/
theorem index_Pw_lower_of_injective {R : Type*} [CommRing R] (φ : R →+* ℂ)
    (hφ : Function.Injective φ) (ω₀ ω₁ : R) (h0 : ω₀ ≠ 0) (h1 : ω₁ ≠ 0) {k : ℕ}
    (h : (W.Pw R ω₀ ω₁ - (ω₀ + ω₁) • 1) * (W.Pw R ω₀ ω₁ ^ W.ord - ω₀ ^ W.ord • 1) ^ k = 0) :
    W.kappa ≤ k :=
  W.index_Pw_lower (φ ω₀) (φ ω₁) ((map_ne_zero_iff φ hφ).mpr h0)
    ((map_ne_zero_iff φ hφ).mpr h1) ((W.intertwines_indexOp φ ω₀ ω₁ k).eq_zero h)

/-- Remark 5.4(ii), the weighted index over a ring embedded in `ℂ`: for `ω₀ ω₁ ≠ 0`, the least
`k` with `(P_ω - (ω₀ + ω₁))(P_ω^L - ω₀^L)^k = 0` is `κ`. -/
theorem isLeast_index_Pw_of_injective (hL : W.LTE ∨ W.s = W.a) {R : Type*} [CommRing R]
    (φ : R →+* ℂ) (hφ : Function.Injective φ) (ω₀ ω₁ : R) (h0 : ω₀ ≠ 0) (h1 : ω₁ ≠ 0) :
    IsLeast {k | (W.Pw R ω₀ ω₁ - (ω₀ + ω₁) • 1) *
      (W.Pw R ω₀ ω₁ ^ W.ord - ω₀ ^ W.ord • 1) ^ k = 0} W.kappa :=
  ⟨W.index_upper R hL ω₀ ω₁ le_rfl, fun _ hk => W.index_Pw_lower_of_injective φ hφ ω₀ ω₁ h0 h1 hk⟩

/-- Remark 5.4(ii) over `ℂ`: for `ω₀ ω₁ ≠ 0`, the least `k` with
`(P_ω - (ω₀ + ω₁))(P_ω^L - ω₀^L)^k = 0` is `κ`. -/
theorem isLeast_index_Pw (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℂ) (h0 : ω₀ ≠ 0) (h1 : ω₁ ≠ 0) :
    IsLeast {k | (W.Pw ℂ ω₀ ω₁ - (ω₀ + ω₁) • 1) *
      (W.Pw ℂ ω₀ ω₁ ^ W.ord - ω₀ ^ W.ord • 1) ^ k = 0} W.kappa :=
  W.isLeast_index_Pw_of_injective hL (RingHom.id ℂ) Function.injective_id ω₀ ω₁ h0 h1

/-- Remark 5.4(ii), positive real weights: for `ω₀, ω₁ > 0` the least `k` with
`(P_ω - (ω₀ + ω₁))(P_ω^L - ω₀^L)^k = 0` (over `ℝ`) is `κ`. -/
theorem isLeast_index_Pw_pos (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℝ) (h0 : 0 < ω₀) (h1 : 0 < ω₁) :
    IsLeast {k | (W.Pw ℝ ω₀ ω₁ - (ω₀ + ω₁) • 1) *
      (W.Pw ℝ ω₀ ω₁ ^ W.ord - ω₀ ^ W.ord • 1) ^ k = 0} W.kappa :=
  W.isLeast_index_Pw_of_injective hL Complex.ofRealHom Complex.ofReal_injective ω₀ ω₁ h0.ne'
    h1.ne'

/-- Remark 5.4(ii), positive real weights: `W^L ≠ ω₀^L`, so `W = ω₀ + ω₁` is a simple eigenvalue
of `P_ω` and its eigenvectors are the constants. -/
theorem Pw_eq_smul_iff_pos (ω₀ ω₁ : ℝ) (h0 : 0 < ω₀) (h1 : 0 < ω₁) (f : ZMod W.N → ℂ) :
    W.Pw ℂ ω₀ ω₁ f = ((ω₀ : ℂ) + ω₁) • f ↔ ∃ z : ℂ, f = fun _ => z := by
  refine W.Pw_eq_smul_iff (ω₀ : ℂ) ω₁ ?_ f
  have h : ω₀ ^ W.ord < (ω₀ + ω₁) ^ W.ord :=
    pow_lt_pow_left₀ (by linarith) h0.le (W.L_pos _).ne'
  exact_mod_cast h.ne'

end Walk

end AffineWalk
