/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  The spectrum and the Jordan structure of `P` (Theorem 1.2), the motivation paragraph, and the
  consequences of Section 5: the exact restart (Corollary 5.1), the Collatz case
  (Corollary 5.2), the lifting-the-exponent defect (Corollary 5.3), weights and `p = 2`
  (Remark 5.4) and the Jordan exponents (Corollary 5.5).
-/
import AffineWalk.Rings
import AffineWalk.Lifting
import AffineWalk.Jordan

namespace AffineWalk

open Finset Polynomial

/-! ### Root multiplicities of products -/

private theorem rootMultiplicity_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℂ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) (x : ℂ) :
    (∏ i ∈ s, f i).rootMultiplicity x = ∑ i ∈ s, (f i).rootMultiplicity x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have h1 : f j ≠ 0 := hf j (mem_insert_self j s)
    have h2 : ∏ i ∈ s, f i ≠ 0 :=
      prod_ne_zero_iff.mpr fun i hi => hf i (mem_insert_of_mem hi)
    rw [prod_insert hj, sum_insert hj, rootMultiplicity_mul (mul_ne_zero h1 h2),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

theorem fac_ne_zero (ω₀ : ℂ) {M : ℕ} (hM : 0 < M) : fac ω₀ M ≠ 0 :=
  (monic_X_pow_sub_C _ hM.ne').ne_zero

/-- The root multiplicity of `x` in `x^M - ω₀^M` is `1` if `x^M = ω₀^M` and `0` otherwise. -/
theorem rootMultiplicity_fac {ω₀ : ℂ} (h0 : ω₀ ≠ 0) {M : ℕ} (hM : 0 < M) (x : ℂ) :
    (fac ω₀ M).rootMultiplicity x = if x ^ M = ω₀ ^ M then 1 else 0 := by
  have hroot : (fac ω₀ M).IsRoot x ↔ x ^ M = ω₀ ^ M := by
    simp [fac, sub_eq_zero]
  split_ifs with h
  · have hsep : (fac ω₀ M).Separable :=
      separable_X_pow_sub_C _ (by exact_mod_cast hM.ne') (pow_ne_zero _ h0)
    have h1 := rootMultiplicity_le_one_of_separable hsep x
    have h2 := (rootMultiplicity_pos (fac_ne_zero ω₀ hM)).mpr (hroot.mpr h)
    omega
  · exact rootMultiplicity_eq_zero (fun h' => h (hroot.mp h'))

namespace Walk

variable (W : Walk)

/-! ### The exponents `h_n` and `μ_n` -/

/-- `h_n = min {h ≥ 1 | n ∣ L_h}` (Theorem 1.2(3)); for `n ∣ L` it satisfies `1 ≤ h_n ≤ a`. -/
noncomputable def hn (n : ℕ) : ℕ := sInf {h : ℕ | 1 ≤ h ∧ n ∣ W.L h}

/-- `μ_n = 1 + ⌊max(0, a' - h_n) / e⌋` (Theorem 1.2(3); natural subtraction is `max(0, ·)`). -/
noncomputable def mu (n : ℕ) : ℕ := 1 + (W.a' - W.hn n) / W.e

theorem hn_mem {n : ℕ} (hn : n ∣ W.ord) : 1 ≤ W.hn n ∧ n ∣ W.L (W.hn n) :=
  Nat.sInf_mem (s := {h : ℕ | 1 ≤ h ∧ n ∣ W.L h}) ⟨W.a, W.one_le_a, hn⟩

theorem one_le_hn {n : ℕ} (hn : n ∣ W.ord) : 1 ≤ W.hn n := (W.hn_mem hn).1

theorem hn_le_a {n : ℕ} (hn : n ∣ W.ord) : W.hn n ≤ W.a :=
  Nat.sInf_le ⟨W.one_le_a, hn⟩

/-- For `n ∣ L` and `g ≥ 1`: `n ∣ L_g` iff `h_n ≤ g`. -/
theorem dvd_L_iff_hn_le {n : ℕ} (hn : n ∣ W.ord) {g : ℕ} (hg : 1 ≤ g) :
    n ∣ W.L g ↔ W.hn n ≤ g :=
  ⟨fun h => Nat.sInf_le ⟨hg, h⟩, fun h => (W.hn_mem hn).2.trans (W.L_dvd_L h)⟩

theorem hn_eq_one {n : ℕ} (hn : n ∣ W.L 1) : W.hn n = 1 :=
  le_antisymm (Nat.sInf_le ⟨le_rfl, hn⟩) (W.one_le_hn (hn.trans (W.L_dvd_L W.one_le_a)))

private theorem kappa_eq_succ : W.kappa = 1 + (W.a' - 1) / W.e := by
  have h1 := W.a'_pos
  have he := W.one_le_e
  have h : W.a' + W.e - 1 = (W.a' - 1) + W.e * 1 := by omega
  rw [kappa, h, Nat.add_mul_div_left _ _ (by omega)]
  ring

/-- `μ_n ≤ κ` for every `n ∣ L`. -/
theorem mu_le_kappa {n : ℕ} (hn : n ∣ W.ord) : W.mu n ≤ W.kappa := by
  have h1 := W.one_le_hn hn
  rw [mu, kappa_eq_succ]
  exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) 1

/-- Theorem 1.2(3): `μ_n = κ` for every `n ∣ L_1`. -/
theorem mu_eq_kappa {n : ℕ} (hn : n ∣ W.L 1) : W.mu n = W.kappa := by
  rw [mu, W.hn_eq_one hn, kappa_eq_succ]

/-- The number of `i < κ` with `n ∣ L_{g_i}` is `μ_n` (proof of Theorem 1.2(3)). -/
theorem filter_dvd_L_g {n : ℕ} (hn : n ∣ W.ord) :
    (range W.kappa).filter (fun i => n ∣ W.L (W.g i)) = range (W.mu n) := by
  have hle := W.mu_le_kappa hn
  have he := W.one_le_e
  ext i
  simp only [mem_filter, mem_range]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hg0 : W.g 0 = W.a := by simp [g]
    rw [hg0]
    have hm : 1 ≤ W.mu n := Nat.le_add_right 1 _
    exact ⟨fun _ => by omega, fun _ => ⟨by omega, hn⟩⟩
  · have hg : W.g i = W.a' - i * W.e := by simp [g, show i ≠ 0 by omega]
    rw [hg]
    constructor
    · rintro ⟨hik, hd⟩
      have hie := (W.lt_kappa_iff i).mp hik
      rw [W.dvd_L_iff_hn_le hn (by omega)] at hd
      have : i ≤ (W.a' - W.hn n) / W.e := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      unfold mu; omega
    · intro him
      have hik : i < W.kappa := by omega
      have hie := (W.lt_kappa_iff i).mp hik
      refine ⟨hik, (W.dvd_L_iff_hn_le hn (by omega)).mpr ?_⟩
      have h1 : i ≤ (W.a' - W.hn n) / W.e := by unfold mu at him; omega
      have h2 : i * W.e ≤ W.a' - W.hn n := (Nat.le_div_iff_mul_le (by omega)).mp h1
      have h3 := W.one_le_hn hn
      have h4 : 0 < i * W.e := Nat.mul_pos hi (by omega)
      omega

/-! ### Jordan blocks of the weighted operator -/

private theorem minpoly_Pw_ne_zero (ω₀ ω₁ : ℂ) : minpoly ℂ (W.Pw ℂ ω₀ ω₁) ≠ 0 :=
  minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)

theorem pow_ord_eq_of_primitive {n : ℕ} (hn : n ∣ W.ord) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (ω₀ : ℂ) : (ω₀ * ζ) ^ W.ord = ω₀ ^ W.ord := by
  rw [mul_pow, (hζ.pow_eq_one_iff_dvd _).mpr hn, mul_one]

/-- Theorem 1.2(3) with weights (Remark 5.4(ii)): for `n ∣ L` and a primitive `n`-th root of
unity `ζ`, the root multiplicity of `ω₀ ζ` in the minimal polynomial of `P_ω` is `μ_n`. -/
theorem rootMultiplicity_minpoly_Pw (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℂ) (h0 : ω₀ ≠ 0)
    (h1 : ω₁ ≠ 0) (hW : (ω₀ + ω₁) ^ W.ord ≠ ω₀ ^ W.ord) {n : ℕ} (hn : n ∣ W.ord) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (minpoly ℂ (W.Pw ℂ ω₀ ω₁)).rootMultiplicity (ω₀ * ζ) = W.mu n := by
  classical
  have hne := W.minpoly_Pw_ne_zero ω₀ ω₁
  rw [W.minpoly_Pw hL ω₀ ω₁ h0 h1 hW] at hne ⊢
  rw [rootMultiplicity_mul hne, rootMultiplicity_X_sub_C,
    rootMultiplicity_prod_eq _ _ (fun i _ => fac_ne_zero ω₀ (W.L_pos _))]
  have hne2 : ω₀ * ζ ≠ ω₀ + ω₁ := fun h => hW (by rw [← h, W.pow_ord_eq_of_primitive hn hζ])
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne2), zero_add]
  have key : ∀ i, (fac ω₀ (W.L (W.g i))).rootMultiplicity (ω₀ * ζ) =
      if n ∣ W.L (W.g i) then 1 else 0 := by
    intro i
    rw [rootMultiplicity_fac h0 (W.L_pos _), mul_pow]
    have hiff : ω₀ ^ W.L (W.g i) * ζ ^ W.L (W.g i) = ω₀ ^ W.L (W.g i) ↔ n ∣ W.L (W.g i) := by
      rw [← hζ.pow_eq_one_iff_dvd]
      refine ⟨fun h => ?_, fun h => by rw [h, mul_one]⟩
      exact mul_left_cancel₀ (pow_ne_zero _ h0) (h.trans (mul_one _).symm)
    simp only [hiff]
  simp only [key]
  rw [sum_boole, W.filter_dvd_L_g hn, card_range, Nat.cast_id]

/-- With weights (Remark 5.4(ii)): the largest Jordan block of `P_ω` at `ω₀ ζ`, `ζ` a primitive
`n`-th root of unity with `n ∣ L`, has size `μ_n`. -/
theorem jordanIndex_Pw_primitive (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℂ) (h0 : ω₀ ≠ 0)
    (h1 : ω₁ ≠ 0) (hW : (ω₀ + ω₁) ^ W.ord ≠ ω₀ ^ W.ord) {n : ℕ} (hn : n ∣ W.ord) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    jordanIndex (W.Pw ℂ ω₀ ω₁) (ω₀ * ζ) = W.mu n := by
  rw [jordanIndex_eq_rootMultiplicity, W.rootMultiplicity_minpoly_Pw hL ω₀ ω₁ h0 h1 hW hn hζ]

/-- With weights: the eigenvalue `ω₀ + ω₁` is simple, so its Jordan block has size `1`
(every prime, no lifting hypothesis). -/
theorem jordanIndex_Pw_sum (ω₀ ω₁ : ℂ) (hW : (ω₀ + ω₁) ^ W.ord ≠ ω₀ ^ W.ord) :
    jordanIndex (W.Pw ℂ ω₀ ω₁) (ω₀ + ω₁) = 1 := by
  rw [jordanIndex_eq_rootMultiplicity]
  have hne := W.minpoly_Pw_ne_zero ω₀ ω₁
  have hcp : (W.Pw ℂ ω₀ ω₁).charpoly ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
  have hle : (minpoly ℂ (W.Pw ℂ ω₀ ω₁)).rootMultiplicity (ω₀ + ω₁) ≤ 1 := by
    rw [← W.rootMultiplicity_charpoly_Pw ω₀ ω₁ hW, le_rootMultiplicity_iff hcp]
    exact (pow_rootMultiplicity_dvd _ _).trans (LinearMap.minpoly_dvd_charpoly _)
  have hpos : 0 < (minpoly ℂ (W.Pw ℂ ω₀ ω₁)).rootMultiplicity (ω₀ + ω₁) := by
    rw [rootMultiplicity_pos hne, ← Module.End.hasEigenvalue_iff_isRoot,
      W.hasEigenvalue_Pw_iff]
    exact Or.inl rfl
  omega

/-- With weights: every Jordan block of `P_ω` has size at most `κ`. -/
theorem jordanIndex_Pw_le (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℂ) (h0 : ω₀ ≠ 0) (h1 : ω₁ ≠ 0)
    (hW : (ω₀ + ω₁) ^ W.ord ≠ ω₀ ^ W.ord) (μ : ℂ) :
    jordanIndex (W.Pw ℂ ω₀ ω₁) μ ≤ W.kappa := by
  by_cases hμ : (W.Pw ℂ ω₀ ω₁).HasEigenvalue μ
  · rcases (W.hasEigenvalue_Pw_iff ω₀ ω₁ μ).mp hμ with rfl | hμ'
    · rw [W.jordanIndex_Pw_sum ω₀ ω₁ hW]
      exact W.one_le_kappa
    · set ζ := μ / ω₀ with hζdef
      have hζ1 : ζ ^ W.ord = 1 := by
        rw [hζdef, div_pow, hμ', div_self (pow_ne_zero _ h0)]
      have hdvd : orderOf ζ ∣ W.ord := orderOf_dvd_of_pow_eq_one hζ1
      have hμζ : μ = ω₀ * ζ := by rw [hζdef, mul_div_cancel₀ _ h0]
      rw [hμζ, W.jordanIndex_Pw_primitive hL ω₀ ω₁ h0 h1 hW hdvd (IsPrimitiveRoot.orderOf ζ)]
      exact W.mu_le_kappa hdvd
  · rw [(jordanIndex_eq_zero_iff _ _).mpr hμ]
    exact Nat.zero_le _

/-- With weights: the largest Jordan block of `P_ω`, of size `κ`, occurs at `ω₀`. -/
theorem jordanIndex_Pw_self (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℂ) (h0 : ω₀ ≠ 0) (h1 : ω₁ ≠ 0)
    (hW : (ω₀ + ω₁) ^ W.ord ≠ ω₀ ^ W.ord) : jordanIndex (W.Pw ℂ ω₀ ω₁) ω₀ = W.kappa := by
  have h := W.jordanIndex_Pw_primitive hL ω₀ ω₁ h0 h1 hW (one_dvd _) IsPrimitiveRoot.one
  rwa [mul_one, W.mu_eq_kappa (one_dvd _)] at h

/-- With weights: `P_ω` is diagonalizable iff `κ = 1`. -/
theorem isDiagonalizable_Pw_iff (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℂ) (h0 : ω₀ ≠ 0)
    (h1 : ω₁ ≠ 0) (hW : (ω₀ + ω₁) ^ W.ord ≠ ω₀ ^ W.ord) :
    IsDiagonalizable (W.Pw ℂ ω₀ ω₁) ↔ W.kappa = 1 := by
  rw [isDiagonalizable_iff_forall_jordanIndex_le_one]
  have hk := W.one_le_kappa
  constructor
  · intro h
    have := h ω₀
    rw [W.jordanIndex_Pw_self hL ω₀ ω₁ h0 h1 hW] at this
    omega
  · intro h μ
    exact h ▸ W.jordanIndex_Pw_le hL ω₀ ω₁ h0 h1 hW μ

/-! ### Theorem 1.2 for `P` -/

theorem P_eq_Pw (R : Type*) [CommRing R] : W.P R = W.Pw R 1 1 := rfl

private theorem two_eq : (1 : ℂ) + 1 = 2 := one_add_one_eq_two

/-- Theorem 1.2(1) (characteristic polynomial):
`det(x - P) = (x - 2) ∏_{j=1}^{a} (x^{L_j} - 1)^{φ(p^j)/L_j}` (this is `charpoly_P`). -/
theorem jordan_charpoly :
    (W.P ℂ).charpoly =
      (X - C 2) * ∏ j ∈ Icc 1 W.a, (X ^ W.L j - 1) ^ (Nat.totient (W.p ^ j) / W.L j) :=
  W.charpoly_P

/-- Theorem 1.2(2): the constant function `1` is an eigenvector for the eigenvalue `2`. -/
theorem hasEigenvector_P_two : (W.P ℂ).HasEigenvector 2 (fun _ => 1) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h => one_ne_zero (congrFun h 0)⟩
  funext r
  simp only [P, Pw_apply, Pi.smul_apply, smul_eq_mul]
  norm_num

/-- Theorem 1.2(2): the eigenvalue `2` is simple, i.e. a simple root of the characteristic
polynomial (this is `rootMultiplicity_two_charpoly_P`). -/
theorem jordan_two_simple : (W.P ℂ).charpoly.rootMultiplicity 2 = 1 :=
  W.rootMultiplicity_two_charpoly_P

/-- Theorem 1.2(2): the `2`-eigenspace of `P` is spanned by the constant function `1`. -/
theorem eigenspace_P_two :
    (W.P ℂ).eigenspace 2 = Submodule.span ℂ {fun _ : ZMod W.N => (1 : ℂ)} := by
  rw [P_eq_Pw, ← two_eq]
  exact W.eigenspace_Pw 1 1 W.two_pow_ord_ne

/-- Theorem 1.2(2): the eigenvalues of `P` are `2` and the `L`-th roots of unity (all of them). -/
theorem hasEigenvalue_P_iff (μ : ℂ) : (W.P ℂ).HasEigenvalue μ ↔ μ = 2 ∨ μ ^ W.ord = 1 := by
  rw [P_eq_Pw, W.hasEigenvalue_Pw_iff, one_pow, two_eq]

/-- Motivation paragraph: every eigenvalue `μ ≠ 2` of `P` has `‖μ‖ = 1`. -/
theorem norm_eq_one_of_hasEigenvalue_P {μ : ℂ} (hμ : (W.P ℂ).HasEigenvalue μ) (h2 : μ ≠ 2) :
    ‖μ‖ = 1 := by
  rcases (W.hasEigenvalue_P_iff μ).mp hμ with h | h
  · exact absurd h h2
  · exact Complex.norm_eq_one_of_pow_eq_one h (W.L_pos _).ne'

private theorem eigenspace_smul (T : Module.End ℂ (ZMod W.N → ℂ)) {t : ℂ} (ht : t ≠ 0) (ν : ℂ) :
    (t • T).eigenspace ν = T.eigenspace (ν / t) := by
  ext f
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, LinearMap.smul_apply]
  constructor
  · intro h
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ ht, one_smul]
  · intro h
    rw [h, smul_smul, mul_div_cancel₀ _ ht]

/-- Motivation paragraph: `ν` is an eigenvalue of `Q = P/2` iff `2ν` is an eigenvalue of `P`. -/
theorem hasEigenvalue_Q_iff (ν : ℂ) :
    ((1 / 2 : ℂ) • W.P ℂ).HasEigenvalue ν ↔ (W.P ℂ).HasEigenvalue (2 * ν) := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff,
    W.eigenspace_smul (W.P ℂ) (by norm_num) ν, div_div_eq_mul_div, div_one, mul_comm]

/-- Motivation paragraph: all eigenvalues of the stochastic matrix `Q = P/2` other than `1` have
modulus exactly `1/2`. -/
theorem norm_eq_half_of_hasEigenvalue_Q {ν : ℂ} (hν : ((1 / 2 : ℂ) • W.P ℂ).HasEigenvalue ν)
    (h1 : ν ≠ 1) : ‖ν‖ = 1 / 2 := by
  have h := W.norm_eq_one_of_hasEigenvalue_P ((W.hasEigenvalue_Q_iff ν).mp hν)
    (fun h => h1 (by linear_combination h / 2))
  rw [norm_mul, Complex.norm_two] at h
  linarith

/-- Theorem 4.5 for `P`: the minimal polynomial is `(x - 2) ∏_{i<κ} (x^{L_{g_i}} - 1)`. -/
theorem minpoly_P (hL : W.LTE ∨ W.s = W.a) :
    minpoly ℂ (W.P ℂ) = (X - C 2) * ∏ i ∈ range W.kappa, (X ^ W.L (W.g i) - 1) := by
  rw [P_eq_Pw, W.minpoly_Pw hL 1 1 one_ne_zero one_ne_zero W.two_pow_ord_ne, two_eq]
  simp [fac]

/-- Theorem 1.2(3), cyclotomic form of the minimal polynomial:
`(x - 2) ∏_{n ∣ L} Φ_n(x)^{μ_n}`, with `μ_n = 1 + ⌊max(0, a' - h_n)/e⌋`. -/
theorem minpoly_P_cyclotomic (hL : W.LTE ∨ W.s = W.a) :
    minpoly ℂ (W.P ℂ) = (X - C 2) * ∏ n ∈ W.ord.divisors, cyclotomic n ℂ ^ W.mu n := by
  classical
  rw [W.minpoly_P hL]
  congr 1
  have hord : W.ord ≠ 0 := (W.L_pos _).ne'
  have hgle : ∀ i, W.g i ≤ W.a := by
    intro i
    unfold g
    split_ifs
    · exact le_rfl
    · exact (Nat.sub_le _ _).trans W.a'_le
  have step : ∀ i, (X ^ W.L (W.g i) - 1 : ℂ[X]) =
      ∏ n ∈ W.ord.divisors, if n ∣ W.L (W.g i) then cyclotomic n ℂ else 1 := by
    intro i
    rw [← prod_filter, ← prod_cyclotomic_eq_X_pow_sub_one (W.L_pos _)]
    congr 1
    ext n
    simp only [mem_filter, Nat.mem_divisors]
    refine ⟨fun h => ⟨⟨h.1.trans (W.L_dvd_L (hgle i)), hord⟩, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
    exact (W.L_pos _).ne'
  simp only [step]
  rw [prod_comm]
  refine prod_congr rfl fun n hn => ?_
  rw [← prod_filter, W.filter_dvd_L_g (Nat.dvd_of_mem_divisors hn), prod_const, card_range]

/-- Theorem 1.2(3): for `n ∣ L` and a primitive `n`-th root of unity `ζ`, the largest Jordan
block of `P` at `ζ` has size `μ_n`. -/
theorem jordanIndex_P_primitive (hL : W.LTE ∨ W.s = W.a) {n : ℕ} (hn : n ∣ W.ord) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) : jordanIndex (W.P ℂ) ζ = W.mu n := by
  have h := W.jordanIndex_Pw_primitive hL 1 1 one_ne_zero one_ne_zero W.two_pow_ord_ne hn hζ
  rwa [one_mul] at h

/-- Theorem 1.2(2),(3): the Jordan block at the eigenvalue `2` has size `1`. -/
theorem jordanIndex_P_two : jordanIndex (W.P ℂ) 2 = 1 := by
  have h := W.jordanIndex_Pw_sum 1 1 W.two_pow_ord_ne
  rwa [two_eq] at h

/-- Theorem 1.2(3): `μ_n = κ` for every `n ∣ L_1`: the largest Jordan block at every root of
unity of order dividing `L_1` has size `κ`. -/
theorem jordanIndex_P_of_pow_L_one (hL : W.LTE ∨ W.s = W.a) {ζ : ℂ} (hζ : ζ ^ W.L 1 = 1) :
    jordanIndex (W.P ℂ) ζ = W.kappa := by
  have hd : orderOf ζ ∣ W.L 1 := orderOf_dvd_of_pow_eq_one hζ
  rw [W.jordanIndex_P_primitive hL (hd.trans (W.L_dvd_L W.one_le_a)) (IsPrimitiveRoot.orderOf ζ),
    W.mu_eq_kappa hd]

/-- Theorem 1.2(3): the largest Jordan block of `P` at the eigenvalue `1` has size `κ`. -/
theorem jordanIndex_P_one (hL : W.LTE ∨ W.s = W.a) : jordanIndex (W.P ℂ) 1 = W.kappa :=
  W.jordanIndex_P_of_pow_L_one hL (one_pow _)

/-- Theorem 1.2(3): every Jordan block of `P` has size at most `κ`. -/
theorem jordanIndex_P_le (hL : W.LTE ∨ W.s = W.a) (μ : ℂ) : jordanIndex (W.P ℂ) μ ≤ W.kappa :=
  W.jordanIndex_Pw_le hL 1 1 one_ne_zero one_ne_zero W.two_pow_ord_ne μ

/-- Theorem 1.2(3): the largest Jordan block of `P` has size `κ`. -/
theorem isGreatest_jordanIndex_P (hL : W.LTE ∨ W.s = W.a) :
    IsGreatest (Set.range (jordanIndex (W.P ℂ))) W.kappa :=
  ⟨⟨1, W.jordanIndex_P_one hL⟩, fun _ ⟨μ, hμ⟩ => hμ ▸ W.jordanIndex_P_le hL μ⟩

/-- Theorem 1.2(4): `P` is diagonalizable iff `κ = 1`. -/
theorem isDiagonalizable_P_iff (hL : W.LTE ∨ W.s = W.a) :
    IsDiagonalizable (W.P ℂ) ↔ W.kappa = 1 :=
  W.isDiagonalizable_Pw_iff hL 1 1 one_ne_zero one_ne_zero W.two_pow_ord_ne

/-- Theorem 1.2(4): `P` is diagonalizable iff `κ = 1` iff `e = a` or `w + s ≤ e`. -/
theorem isDiagonalizable_P_iff' (hL : W.LTE ∨ W.s = W.a) :
    IsDiagonalizable (W.P ℂ) ↔ W.e = W.a ∨ W.w + W.s ≤ W.e := by
  rw [W.isDiagonalizable_P_iff hL, W.kappa_eq_one_iff]

/-! ### Corollary 5.1: the stationary distribution -/

/-- `π` is a left `2`-eigenvector of `P` over `ℚ`: `π P = 2 π`, i.e. `π Q = π` for `Q = P/2`
(written with test functions: `∑_r π(r) (P f)(r) = 2 ∑_x π(x) f(x)` for all `f`). -/
def IsLeftFixed (π : ZMod W.N → ℚ) : Prop :=
  ∀ f : ZMod W.N → ℚ, ∑ r, π r * W.P ℚ f r = 2 * ∑ x, π x * f x

/-- `π` is a stationary distribution of the walk `Q = P/2`: a probability vector with
`π Q = π`. -/
def IsStationary (π : ZMod W.N → ℚ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1 ∧ W.IsLeftFixed π

theorem P_const_rat (z : ℚ) : W.P ℚ (fun _ => z) = (2 : ℚ) • fun _ => z := by
  funext r
  simp only [P, Pw_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem dot_P_sub {π : ZMod W.N → ℚ} (hπ : W.IsLeftFixed π) (g : ZMod W.N → ℚ) :
    dotProduct π (W.P ℚ g - (2 : ℚ) • g) = 0 := by
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  exact sub_eq_zero.mpr (hπ g)

private theorem dot_const (π : ZMod W.N → ℚ) (z : ℚ) :
    dotProduct π (fun _ => z) = z * ∑ x, π x := by
  rw [dotProduct, mul_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _

section Annihilator

variable {W} {F : ℚ[X]}

private theorem P_aeval (hF : aeval (W.P ℚ) ((X - C 2) * F) = 0) (f : ZMod W.N → ℚ) :
    W.P ℚ (aeval (W.P ℚ) F f) = (2 : ℚ) • aeval (W.P ℚ) F f := by
  have h := congrArg (fun T => T f) hF
  simp only [map_mul, map_sub, aeval_X, aeval_C, mul_apply_eq_comp, LinearMap.sub_apply,
    Module.algebraMap_end_apply, LinearMap.zero_apply] at h
  exact sub_eq_zero.mp h

private theorem aeval_P (hF : aeval (W.P ℚ) ((X - C 2) * F) = 0) (f : ZMod W.N → ℚ) :
    aeval (W.P ℚ) F (W.P ℚ f) = (2 : ℚ) • aeval (W.P ℚ) F f := by
  rw [mul_comm] at hF
  have h := congrArg (fun T => T f) hF
  simp only [map_mul, map_sub, aeval_X, aeval_C, mul_apply_eq_comp, LinearMap.sub_apply,
    Module.algebraMap_end_apply, LinearMap.zero_apply, map_sub, map_smul] at h
  exact sub_eq_zero.mp h

private theorem aeval_const_of_ann (hF : aeval (W.P ℚ) ((X - C 2) * F) = 0) (f : ZMod W.N → ℚ) :
    aeval (W.P ℚ) F f = fun _ => aeval (W.P ℚ) F f 0 := by
  obtain ⟨z, hz⟩ := (W.P_eq_two_smul_iff_rat _).mp (P_aeval hF f)
  rw [hz]

private theorem smul_eq_aeval_sub (F : ℚ[X]) :
    ∃ U : Module.End ℚ (ZMod W.N → ℚ), ∀ f : ZMod W.N → ℚ,
      F.eval 2 • f = aeval (W.P ℚ) F f - (W.P ℚ (U f) - (2 : ℚ) • U f) := by
  obtain ⟨u, hu⟩ := X_sub_C_dvd_sub_C_eval (a := (2 : ℚ)) (p := F)
  refine ⟨aeval (W.P ℚ) u, fun f => ?_⟩
  have hF : F = (X - C 2) * u + C (F.eval 2) := by rw [← hu]; ring
  conv_rhs => rw [hF]
  simp only [map_add, map_mul, map_sub, aeval_X, aeval_C, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.sub_apply, Module.algebraMap_end_apply]
  abel

/-- The functional `f ↦ (F(P) f)(0) / F(2)`, as a vector. -/
private noncomputable def statVec (W : Walk) (F : ℚ[X]) : ZMod W.N → ℚ :=
  fun y => aeval (W.P ℚ) F (Pi.single y 1) 0 / F.eval 2

private theorem statVec_dot (f : ZMod W.N → ℚ) :
    dotProduct (statVec W F) f = aeval (W.P ℚ) F f 0 / F.eval 2 := by
  classical
  conv_rhs => rw [eq_sum_smul_single f]
  rw [map_sum, Finset.sum_apply, sum_div, dotProduct]
  refine sum_congr rfl fun y _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, statVec]
  ring

private theorem dot_eq_statVec (hF : aeval (W.P ℚ) ((X - C 2) * F) = 0) (hF2 : F.eval 2 ≠ 0)
    {ρ : ZMod W.N → ℚ} (hρ : W.IsLeftFixed ρ) (hsum : ∑ x, ρ x = 1) (f : ZMod W.N → ℚ) :
    dotProduct ρ f = dotProduct (statVec W F) f := by
  obtain ⟨U, hU⟩ := smul_eq_aeval_sub (W := W) F
  have h := congrArg (dotProduct ρ) (hU f)
  rw [dotProduct_smul, dotProduct_sub, dot_P_sub W hρ, sub_zero, aeval_const_of_ann hF f,
    dot_const, hsum, mul_one, smul_eq_mul] at h
  rw [statVec_dot, eq_div_iff hF2, mul_comm, h]

private theorem statVec_isLeftFixed (hF : aeval (W.P ℚ) ((X - C 2) * F) = 0) :
    W.IsLeftFixed (statVec W F) := by
  intro f
  change dotProduct (statVec W F) (W.P ℚ f) = 2 * dotProduct (statVec W F) f
  rw [statVec_dot, statVec_dot, aeval_P hF, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

private theorem statVec_sum (hF2 : F.eval 2 ≠ 0) : ∑ x, statVec W F x = 1 := by
  have h := statVec_dot (W := W) (F := F) (fun _ => 1)
  have hev : Module.End.HasEigenvector (W.P ℚ) 2 (fun _ => (1 : ℚ)) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (W.P_const_rat 1),
      fun h => one_ne_zero (congrFun h 0)⟩
  rw [Module.End.aeval_apply_of_hasEigenvector hev, Pi.smul_apply, smul_eq_mul, mul_one,
    div_self hF2] at h
  rw [← h, dotProduct]
  simp

end Annihilator

/-! #### Nonnegativity: `|π|` is again left fixed -/

private theorem P_single_nonneg (y r : ZMod W.N) : 0 ≤ W.P ℚ (Pi.single y 1) r := by
  classical
  simp only [P, Pw_apply, one_mul, Pi.single_apply]
  split_ifs <;> norm_num

private theorem sum_P_single (r : ZMod W.N) : ∑ y, W.P ℚ (Pi.single y 1) r = 2 := by
  classical
  have h : ∑ y : ZMod W.N, (Pi.single y 1 : ZMod W.N → ℚ) = fun _ => 1 :=
    Finset.univ_sum_single (fun _ => (1 : ℚ))
  rw [← Finset.sum_apply, ← map_sum, h, W.P_const_rat]
  simp

private theorem isLeftFixed_of_single {ρ : ZMod W.N → ℚ}
    (h : ∀ y, ∑ r, ρ r * W.P ℚ (Pi.single y 1) r = 2 * ρ y) : W.IsLeftFixed ρ := by
  classical
  intro f
  conv_lhs => rw [eq_sum_smul_single f]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hy := h y
  calc ∑ r, ρ r * (f y * W.P ℚ (Pi.single y 1) r) = f y * ∑ r, ρ r * W.P ℚ (Pi.single y 1) r := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = 2 * (ρ y * f y) := by rw [hy]; ring

private theorem abs_isLeftFixed {π : ZMod W.N → ℚ} (hπ : W.IsLeftFixed π) :
    W.IsLeftFixed (fun x => |π x|) := by
  classical
  set K : ZMod W.N → ZMod W.N → ℚ := fun r y => W.P ℚ (Pi.single y 1) r with hK
  have hK0 : ∀ r y, 0 ≤ K r y := fun r y => W.P_single_nonneg y r
  have hrow : ∀ y, ∑ r, π r * K r y = 2 * π y := fun y => by
    have := hπ (Pi.single y 1)
    rw [this]
    congr 1
    exact (dotProduct_single _ _ _).trans (mul_one _)
  have hle : ∀ y, 2 * |π y| ≤ ∑ r, |π r| * K r y := fun y => by
    have h2 : 2 * |π y| = |∑ r, π r * K r y| := by
      rw [hrow, abs_mul, abs_two]
    rw [h2]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun r _ => ?_))
    rw [abs_mul, abs_of_nonneg (hK0 r y)]
  have htot : ∑ y, (∑ r, |π r| * K r y - 2 * |π y|) = 0 := by
    rw [sum_sub_distrib, sum_comm, ← mul_sum]
    simp only [← mul_sum, hK, W.sum_P_single]
    rw [← sum_mul]
    ring
  have hzero := (sum_eq_zero_iff_of_nonneg fun y _ => sub_nonneg.mpr (hle y)).mp htot
  refine W.isLeftFixed_of_single fun y => ?_
  have := hzero y (mem_univ y)
  exact (sub_eq_zero.mp this)

/-- Existence and uniqueness of the stationary distribution, given an annihilating polynomial
`(x - 2) F(x)` of `P` with `F(2) ≠ 0`. -/
private theorem existsUnique_stationary_of_ann {F : ℚ[X]}
    (hF : aeval (W.P ℚ) ((X - C 2) * F) = 0) (hF2 : F.eval 2 ≠ 0) :
    ∃ π, W.IsStationary π ∧ ∀ ρ, W.IsLeftFixed ρ → ∑ x, ρ x = 1 → ρ = π := by
  set π := statVec W F with hπdef
  have huniq : ∀ ρ, W.IsLeftFixed ρ → ∑ x, ρ x = 1 → ρ = π := fun ρ hρ hs => funext fun y => by
    have h := dot_eq_statVec hF hF2 hρ hs (Pi.single y 1)
    rwa [dotProduct_single, dotProduct_single, mul_one, mul_one] at h
  have hsum1 : ∑ x, π x = 1 := statVec_sum hF2
  have hfix : W.IsLeftFixed π := statVec_isLeftFixed hF
  refine ⟨π, ⟨?_, hsum1, hfix⟩, huniq⟩
  set S := ∑ x, |π x| with hSdef
  have hS : 1 ≤ S := hsum1 ▸ sum_le_sum fun x _ => le_abs_self (π x)
  have hfixS : W.IsLeftFixed (fun x => |π x| / S) := by
    intro f
    have h := W.abs_isLeftFixed hfix f
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [h, mul_div_assoc]
  have hsumS : ∑ x, |π x| / S = 1 := by
    rw [← sum_div, div_self (by linarith)]
  have h := huniq _ hfixS hsumS
  intro x
  rw [← congrFun h x]
  exact div_nonneg (abs_nonneg _) (by linarith)

/-- Polynomials in `P` commute with the inclusion `ℚ → ℂ`. -/
private theorem aeval_P_map_rat (g : ℚ[X]) (f : ZMod W.N → ℚ) :
    aeval (W.P ℂ) (g.map (Rat.castHom ℂ)) (Rat.castHom ℂ ∘ f) =
      Rat.castHom ℂ ∘ aeval (W.P ℚ) g f := by
  have hP := W.intertwines_Pw (Rat.castHom ℂ) 1 1
  rw [map_one] at hP
  induction g using Polynomial.induction_on generalizing f with
  | C a =>
    funext r
    simp
  | add g h hg hh =>
    rw [Polynomial.map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hg, hh]
    funext r
    simp
  | monomial n a ih =>
    have e1 : (C a * X ^ (n + 1) : ℚ[X]) = C a * X ^ n * X := by ring
    rw [e1, Polynomial.map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      Polynomial.map_X, aeval_X, aeval_X]
    change aeval (W.P ℂ) _ (W.Pw ℂ 1 1 (Rat.castHom ℂ ∘ f)) = _
    rw [hP f]
    exact ih _

/-- The cofactor of `x - 2` in the characteristic polynomial, over `ℚ`. -/
private noncomputable def charCofactor : ℚ[X] :=
  ∏ j ∈ Icc 1 W.a, (X ^ W.L j - 1) ^ (Nat.totient (W.p ^ j) / W.L j)

/-- Cayley–Hamilton over `ℚ`: `(P - 2) F(P) = 0` with `F = ∏_j (x^{L_j} - 1)^{φ(p^j)/L_j}`. -/
private theorem aeval_charCofactor :
    aeval (W.P ℚ) ((X - C 2) * W.charCofactor) = 0 := by
  have hmap : ((X - C 2) * W.charCofactor).map (Rat.castHom ℂ) = (W.P ℂ).charpoly := by
    rw [W.charpoly_P, charCofactor]
    simp [Polynomial.map_prod]
  have hCH := LinearMap.aeval_self_charpoly (W.P ℂ)
  refine LinearMap.ext fun f => funext fun r => ?_
  have h := congrFun (W.aeval_P_map_rat ((X - C 2) * W.charCofactor) f) r
  rw [hmap, hCH] at h
  have h2 := h.symm
  apply Rat.cast_injective (α := ℂ)
  simp at h2 ⊢
  linear_combination h2

private theorem eval_charCofactor : W.charCofactor.eval 2 ≠ 0 := by
  rw [charCofactor, eval_prod]
  refine prod_ne_zero_iff.mpr fun j _ => ?_
  simp only [eval_pow, eval_sub, eval_X, eval_one]
  refine pow_ne_zero _ (sub_ne_zero.mpr ?_)
  have h : 1 < 2 ^ W.L j := Nat.one_lt_two_pow (W.L_pos _).ne'
  exact_mod_cast h.ne'

/-- Corollary 5.1: `Q = P/2` has a stationary distribution `π`, and `π` is unique even among
signed vectors with `π P = 2 π` and `∑ π = 1` (every prime, no lifting hypothesis). -/
theorem exists_stationary :
    ∃ π, W.IsStationary π ∧ ∀ ρ, W.IsLeftFixed ρ → ∑ x, ρ x = 1 → ρ = π :=
  W.existsUnique_stationary_of_ann W.aeval_charCofactor W.eval_charCofactor

/-- Corollary 5.1: the stationary distribution of `Q = P/2` exists and is unique. -/
theorem existsUnique_stationary : ∃! π, W.IsStationary π := by
  obtain ⟨π, hπ, h⟩ := W.exists_stationary
  exact ⟨π, hπ, fun ρ hρ => h ρ hρ.2.2 hρ.2.1⟩

/-- Uniqueness: a signed left `2`-eigenvector `ρ` of `P` with `∑ ρ = 1` is the stationary
distribution. -/
theorem eq_of_isStationary {π ρ : ZMod W.N → ℚ}
    (hπ : W.IsStationary π) (hρ : W.IsLeftFixed ρ) (hsum : ∑ x, ρ x = 1) : ρ = π := by
  obtain ⟨π', _, h⟩ := W.exists_stationary
  rw [h ρ hρ hsum, h π hπ.2.2 hπ.2.1]

/-! ### Corollary 5.1: the exact restart -/

private theorem dot_P_pow {π : ZMod W.N → ℚ} (hπ : W.IsLeftFixed π) (k : ℕ)
    (f : ZMod W.N → ℚ) : ∑ r, π r * (W.P ℚ ^ k) f r = 2 ^ k * ∑ x, π x * f x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, hπ, pow_succ]
    ring

/-- The restart identity `P^L = I + (2^L - 1) 𝟙 π^T`, entrywise. -/
def Restart (π : ZMod W.N → ℚ) : Prop :=
  ∀ (f : ZMod W.N → ℚ) (r : ZMod W.N),
    (W.P ℚ ^ W.ord) f r = f r + (2 ^ W.ord - 1) * ∑ x, π x * f x

/-- The restart identity in the form of the paper,
`Q^L = 2^{-L} I + (1 - 2^{-L}) 𝟙 π^T` for `Q = P/2`. -/
def RestartQ (π : ZMod W.N → ℚ) : Prop :=
  ∀ (f : ZMod W.N → ℚ) (r : ZMod W.N),
    (((1 / 2 : ℚ) • W.P ℚ) ^ W.ord) f r =
      (1 / 2) ^ W.ord * f r + (1 - (1 / 2) ^ W.ord) * ∑ x, π x * f x

theorem restart_iff_restartQ (π : ZMod W.N → ℚ) : W.Restart π ↔ W.RestartQ π := by
  have ht : (1 / 2 : ℚ) ^ W.ord * 2 ^ W.ord = 1 := by rw [← mul_pow]; norm_num
  unfold Restart RestartQ
  simp only [_root_.smul_pow, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  refine forall₂_congr fun f r => ⟨fun h => ?_, fun h => ?_⟩
  · rw [h]
    linear_combination (∑ x, π x * f x) * ht
  · have h2 := congrArg (· * 2 ^ W.ord) h
    linear_combination h2 - ((W.P ℚ ^ W.ord) f r - f r + (∑ x, π x * f x)) * ht

/-- Corollary 5.1, (c) ⇒ κ = 1 (every prime, no lifting hypothesis). -/
theorem kappa_eq_one_of_restart {π : ZMod W.N → ℚ} (h : W.Restart π) : W.kappa = 1 := by
  have hk : W.kappa ≤ 1 := by
    refine W.index_P_lower ℚ (k := 1) (LinearMap.ext fun f => ?_)
    have hc : (W.P ℚ ^ W.ord - 1) f = fun _ => (2 ^ W.ord - 1) * ∑ x, π x * f x := by
      funext r
      rw [LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply, h f r]
      ring
    rw [pow_one, mul_apply_eq_comp, hc, LinearMap.sub_apply, W.P_const_rat,
      Module.End.ofNat_apply, LinearMap.zero_apply]
    funext r
    simp
  have := W.one_le_kappa
  omega

/-- Corollary 5.1, κ = 1 ⇒ (c). -/
theorem restart_of_kappa_eq_one (hL : W.LTE ∨ W.s = W.a) (hk : W.kappa = 1)
    {π : ZMod W.N → ℚ} (hπ : W.IsStationary π) : W.Restart π := by
  intro f r
  have h0 := W.index_P_upper ℚ hL (k := 1) hk.le
  have h1 := congrArg (fun T => T f) h0
  simp only [pow_one, mul_apply_eq_comp, LinearMap.sub_apply, Module.End.ofNat_apply,
    LinearMap.zero_apply] at h1
  obtain ⟨z, hz⟩ := (W.P_eq_two_smul_iff_rat _).mp (sub_eq_zero.mp h1)
  have hD : (W.P ℚ ^ W.ord) f - f = fun _ => z := by
    rw [← hz]
    rfl
  have hsum := congrArg (fun g => ∑ x, π x * g x) hD
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, W.dot_P_pow hπ.2.2] at hsum
  rw [← sum_mul, hπ.2.1, one_mul] at hsum
  have hr := congrFun hD r
  simp only [Pi.sub_apply] at hr
  linear_combination hr - hsum

/-- Corollary 5.1 (exact restart): with `π` the stationary distribution of `Q = P/2`, the
following are equivalent: (a) `e = a` or `w + s ≤ e`; (b) `P` is diagonalizable (over `ℂ`);
(c) `P^L = I + (2^L - 1) 𝟙 π^T`; (c') `Q^L = 2^{-L} I + (1 - 2^{-L}) 𝟙 π^T`. -/
theorem restart_tfae (hL : W.LTE ∨ W.s = W.a) {π : ZMod W.N → ℚ} (hπ : W.IsStationary π) :
    List.TFAE [W.e = W.a ∨ W.w + W.s ≤ W.e, IsDiagonalizable (W.P ℂ), W.Restart π,
      W.RestartQ π] := by
  tfae_have 1 ↔ 2 := (W.isDiagonalizable_P_iff' hL).symm
  tfae_have 1 → 3 := fun h => W.restart_of_kappa_eq_one hL (W.kappa_eq_one_iff.mpr h) hπ
  tfae_have 3 → 1 := fun h => W.kappa_eq_one_iff.mp (W.kappa_eq_one_of_restart h)
  tfae_have 3 ↔ 4 := W.restart_iff_restartQ π
  tfae_finish

/-- Under the restart identity, `(2^L - 1) π` is an integer vector: it is the row
`(P^L - I)_{0,·}` of the integer matrix `P^L - I`. -/
theorem integer_of_restart {π : ZMod W.N → ℚ} (h : W.Restart π) :
    ∃ v : ZMod W.N → ℤ, ∀ y, (2 ^ W.ord - 1) * π y = v y := by
  classical
  have hP := W.intertwines_Pw (Int.castRingHom ℚ) 1 1
  rw [map_one] at hP
  have hPL := hP.pow W.ord
  refine ⟨fun y => (W.P ℤ ^ W.ord) (Pi.single y 1) 0 -
    (Pi.single y 1 : ZMod W.N → ℤ) 0, fun y => ?_⟩
  have h1 := h (Pi.single y 1) 0
  have h2 := congrFun (hPL (Pi.single y 1)) 0
  rw [ringHom_comp_single] at h2
  have h3 : ∑ x, π x * (Pi.single y 1 : ZMod W.N → ℚ) x = π y :=
    (dotProduct_single _ _ _).trans (mul_one _)
  have h4 := congrFun (ringHom_comp_single (Int.castRingHom ℚ) y) 0
  simp only [Function.comp_apply, eq_intCast] at h2 h4
  rw [h3] at h1
  push_cast
  rw [h4]
  change _ = ((W.Pw ℤ 1 1 ^ W.ord) (Pi.single y 1) 0 : ℚ) - _
  rw [← h2]
  change _ = (W.P ℚ ^ W.ord) (Pi.single y 1) 0 - _
  rw [h1]
  ring

/-! ### Corollary 5.2 (Collatz) -/

section Collatz

variable (a : ℕ) (ha : 1 ≤ a)

theorem collatz_hL : (collatz a ha).LTE ∨ (collatz a ha).s = (collatz a ha).a :=
  Or.inl (collatz_LTE a ha)

/-- Corollary 5.2 (Collatz): for `(p, d, m, c) = (3, 2, 3, 1)` and every `a ≥ 1` the minimal
polynomial of `P` is `(x - 2)(x^L - 1)` with `L = 2 · 3^(a-1)`. -/
theorem collatz_minpoly :
    minpoly ℂ ((collatz a ha).P ℂ) = (X - C 2) * (X ^ (2 * 3 ^ (a - 1)) - 1) := by
  rw [(collatz a ha).minpoly_P (collatz_hL a ha), collatz_kappa, prod_range_one]
  have hg : (collatz a ha).g 0 = (collatz a ha).a := by simp [g]
  rw [hg, ← collatz_ord a ha]
  rfl

/-- Corollary 5.2 (Collatz): `P` is diagonalizable for every `a ≥ 1`. -/
theorem collatz_isDiagonalizable : IsDiagonalizable ((collatz a ha).P ℂ) :=
  ((collatz a ha).isDiagonalizable_P_iff (collatz_hL a ha)).mpr (collatz_kappa a ha)

/-- Corollary 5.2 (Collatz): the restart identity `Q^L = 2^{-L} I + (1 - 2^{-L}) 𝟙 π^T` (and
its form `P^L = I + (2^L - 1) 𝟙 π^T`) holds, and `(2^L - 1) π` is an integer vector, where `π`
is the stationary distribution and `L = 2 · 3^(a-1)`. -/
theorem collatz_restart {π : ZMod (collatz a ha).N → ℚ} (hπ : (collatz a ha).IsStationary π) :
    (collatz a ha).Restart π ∧ (collatz a ha).RestartQ π ∧
      ∃ v : ZMod (collatz a ha).N → ℤ, ∀ y, (2 ^ (2 * 3 ^ (a - 1)) - 1) * π y = v y := by
  have h := (collatz a ha).restart_of_kappa_eq_one (collatz_hL a ha) (collatz_kappa a ha) hπ
  refine ⟨h, ((collatz a ha).restart_iff_restartQ π).mp h, ?_⟩
  rw [← collatz_ord a ha]
  exact (collatz a ha).integer_of_restart h

end Collatz

/-! ### Corollary 5.3 (a lifting-the-exponent defect) -/

/-- The walk `(p, a, d, m, c) = (p, a, 2, p, 1)` of Corollary 5.3 (`p` an odd prime): the residue
chain of `x ↦ x/2, (px + 1)/2` modulo `p^a`. -/
def wiefWalk (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) : Walk where
  p := p
  a := a
  d := 2
  m := p
  c := 1
  prime := hp
  one_le_a := ha
  not_dvd_d := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  dvd_m := dvd_rfl

/-- Corollary 5.3: for `d = 2`, `m = p`, `c = 1`, `p` odd, `κ = min(a, w)` (`W.w` is
`min(w, a)`). -/
theorem wiefWalk_kappa (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) :
    (wiefWalk p a hp hp2 ha).kappa = (wiefWalk p a hp hp2 ha).w :=
  (wiefWalk p a hp hp2 ha).wief_kappa rfl rfl

/-- Corollary 5.3, for one modulus: `P` is diagonalizable modulo `p^a` iff `a = 1` or `p` is not
a base-2 Wieferich prime. -/
theorem wiefWalk_isDiagonalizable_iff (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) :
    IsDiagonalizable ((wiefWalk p a hp hp2 ha).P ℂ) ↔
      a = 1 ∨ ¬ 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  rw [(wiefWalk p a hp hp2 ha).isDiagonalizable_P_iff
    ((wiefWalk p a hp hp2 ha).LTE_or_of_odd hp2)]
  exact (wiefWalk p a hp hp2 ha).wief_kappa_eq_one_iff rfl rfl rfl hp2

/-- Corollary 5.3: `P` is diagonalizable modulo every `p^a` iff `p` is not a base-2 Wieferich
prime, i.e. `2^(p-1) ≢ 1 (mod p^2)`. -/
theorem forall_wiefWalk_isDiagonalizable_iff (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (∀ (a : ℕ) (ha : 1 ≤ a), IsDiagonalizable ((wiefWalk p a hp hp2 ha).P ℂ)) ↔
      ¬ 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  constructor
  · intro h
    rcases (wiefWalk_isDiagonalizable_iff p 2 hp hp2 (by norm_num)).mp (h 2 (by norm_num))
      with h2 | h2
    · omega
    · exact h2
  · intro h a ha
    exact (wiefWalk_isDiagonalizable_iff p a hp hp2 ha).mpr (Or.inr h)

/-- Corollary 5.3, general form: if `e = 1`, `s = 0` and `a = 2`, then `P` fails to be
diagonalizable iff `p ∤ ord_{p^2}(d)`. -/
theorem not_isDiagonalizable_iff_of_a_two (hL : W.LTE ∨ W.s = W.a) (he : W.e = 1)
    (hs : W.s = 0) (ha : W.a = 2) : ¬ IsDiagonalizable (W.P ℂ) ↔ ¬ W.p ∣ W.L 2 := by
  rw [W.isDiagonalizable_P_iff hL, W.kappa_eq_one_iff_of_a_two he hs ha]

/-- Corollary 5.3, general form, for odd `p`. -/
theorem not_isDiagonalizable_iff_of_a_two_of_odd (hp : W.p ≠ 2) (he : W.e = 1)
    (hs : W.s = 0) (ha : W.a = 2) : ¬ IsDiagonalizable (W.P ℂ) ↔ ¬ W.p ∣ ordPow W.p W.d 2 :=
  W.not_isDiagonalizable_iff_of_a_two (W.LTE_or_of_odd hp) he hs ha

/-! ### Corollary 5.5 (Jordan exponents) -/

/-- The paragraph after Corollary 5.5: `v_n = a - h_n = max {v < a | n ∣ L_{a-v}}`. -/
theorem isGreatest_a_sub_hn {n : ℕ} (hn : n ∣ W.ord) :
    IsGreatest {v | v < W.a ∧ n ∣ W.L (W.a - v)} (W.a - W.hn n) := by
  have h1 := W.one_le_hn hn
  have h2 := W.hn_le_a hn
  refine ⟨⟨by omega, ?_⟩, fun v ⟨hv, hd⟩ => ?_⟩
  · rw [show W.a - (W.a - W.hn n) = W.hn n by omega]
    exact (W.hn_mem hn).2
  · have := (W.dvd_L_iff_hn_le hn (by omega)).mp hd
    omega

/-- The paragraph after Corollary 5.5: with `v_n = a - h_n`,
`μ_n = min(⌈(v_n + 1)/e⌉, 1 + ⌊max(0, w - 1 + s - (a - 1 - v_n))/e⌋)` (every prime). -/
theorem mu_eq_min {n : ℕ} (hn : n ∣ W.ord) :
    W.mu n = min ((W.a - W.hn n + 1 + W.e - 1) / W.e)
      (1 + (W.w - 1 + W.s - (W.a - 1 - (W.a - W.hn n))) / W.e) := by
  have h1 := W.one_le_hn hn
  have h2 := W.hn_le_a hn
  have he := W.one_le_e
  have hw := W.one_le_w
  have hA : (W.a - W.hn n + 1 + W.e - 1) / W.e = 1 + (W.a - W.hn n) / W.e := by
    rw [show W.a - W.hn n + 1 + W.e - 1 = (W.a - W.hn n) + W.e * 1 by omega,
      Nat.add_mul_div_left _ _ (by omega)]
    ring
  have hB : W.w - 1 + W.s - (W.a - 1 - (W.a - W.hn n)) = W.w + W.s - W.hn n := by omega
  rw [hA, hB, mu, a']
  have hmono : Monotone fun x => 1 + (x - W.hn n) / W.e := fun x y hxy =>
    Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le_sub_right hxy _)) 1
  exact hmono.map_min

private theorem not_dvd_L_one : ¬ W.p ∣ W.L 1 := fun h => by
  have h1 := Nat.le_of_dvd (W.L_pos 1) h
  have h2 : W.L 1 ≤ W.p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt W.prime.one_lt) W.L_one_dvd
  have h3 := W.prime.one_lt
  omega

private theorem dvd_L_one_mul_pow_iff {n₁ j : ℕ} (hn₁ : ¬ W.p ∣ n₁) (k : ℕ) :
    n₁ * W.p ^ j ∣ W.L 1 * W.p ^ k ↔ n₁ ∣ W.L 1 ∧ j ≤ k := by
  have hc1 : ∀ i, Nat.Coprime n₁ (W.p ^ i) := fun i =>
    Nat.Coprime.pow_right i ((W.prime.coprime_iff_not_dvd.mpr hn₁).symm)
  have hc2 : Nat.Coprime (W.p ^ j) (W.L 1) :=
    Nat.Coprime.pow_left j (W.prime.coprime_iff_not_dvd.mpr W.not_dvd_L_one)
  constructor
  · intro h
    refine ⟨(hc1 k).dvd_of_dvd_mul_right (dvd_of_mul_right_dvd h), ?_⟩
    exact (Nat.pow_dvd_pow_iff_le_right W.prime.one_lt).mp
      (hc2.dvd_of_dvd_mul_left (dvd_of_mul_left_dvd h))
  · rintro ⟨h1, h2⟩
    exact mul_dvd_mul h1 (pow_dvd_pow _ h2)

/-- Corollary 5.5, case `j = 0`: under the lifting hypothesis, if `n = n₁` with `p ∤ n₁` and
`n ∣ L`, then `μ_n = κ`. -/
theorem mu_eq_kappa_of_coprime (h : W.LTE) {n : ℕ} (hn : n ∣ W.ord) (hn₁ : ¬ W.p ∣ n) :
    W.mu n = W.kappa := by
  have ha := W.L_eq_of_LTE h W.one_le_a le_rfl
  have hd : n * W.p ^ 0 ∣ W.L 1 * W.p ^ (W.a - W.w) := by rw [pow_zero, mul_one, ← ha]; exact hn
  have := ((W.dvd_L_one_mul_pow_iff hn₁ _).mp hd).1
  exact W.mu_eq_kappa this

/-- Corollary 5.5, case `j ≥ 1`: under the lifting hypothesis, if `n = n₁ p^j` with `p ∤ n₁`,
`j ≥ 1` and `n ∣ L`, then `h_n = w + j` (so `w + j ≤ a`). -/
theorem hn_eq_of_LTE (h : W.LTE) {n n₁ j : ℕ} (hn : n ∣ W.ord) (hn₁ : ¬ W.p ∣ n₁)
    (hnj : n = n₁ * W.p ^ j) (hj : 1 ≤ j) : W.hn n = W.w + j := by
  subst hnj
  have ha := W.L_eq_of_LTE h W.one_le_a le_rfl
  have hd : n₁ * W.p ^ j ∣ W.L 1 * W.p ^ (W.a - W.w) := by rw [← ha]; exact hn
  obtain ⟨hn1, hja⟩ := (W.dvd_L_one_mul_pow_iff hn₁ _).mp hd
  have hw := W.one_le_w
  have hwa := W.w_le
  have hmem := (W.hn_mem hn).2
  have h1 := W.one_le_hn hn
  have h2 := W.hn_le_a hn
  rw [W.L_eq_of_LTE h h1 h2, W.dvd_L_one_mul_pow_iff hn₁] at hmem
  refine le_antisymm (Nat.sInf_le ⟨by omega, ?_⟩) (by omega)
  rw [W.L_eq_of_LTE h (by omega) (by omega), W.dvd_L_one_mul_pow_iff hn₁]
  exact ⟨hn1, by omega⟩

/-- Corollary 5.5 (Jordan exponents), under the lifting hypothesis (e.g. `p` odd): for `n ∣ L`,
`n = n₁ p^j` with `p ∤ n₁` and `j ≥ 1`, `μ_n = 1 + ⌊max(0, min(a - w, s) - j)/e⌋`. -/
theorem mu_eq_of_LTE (h : W.LTE) {n n₁ j : ℕ} (hn : n ∣ W.ord) (hn₁ : ¬ W.p ∣ n₁)
    (hnj : n = n₁ * W.p ^ j) (hj : 1 ≤ j) :
    W.mu n = 1 + (min (W.a - W.w) W.s - j) / W.e := by
  rw [mu, W.hn_eq_of_LTE h hn hn₁ hnj hj, a']
  have := W.w_le
  congr 2
  omega

/-- Corollary 5.5 (Jordan exponents), both cases: for `n ∣ L`, `n = n₁ p^j`, `p ∤ n₁`, the largest
Jordan block of `P` at a primitive `n`-th root of unity has size `κ` if `j = 0` and
`1 + ⌊max(0, min(a - w, s) - j)/e⌋` if `j ≥ 1`. -/
theorem jordanIndex_P_exponents (h : W.LTE) {n n₁ j : ℕ} (hn : n ∣ W.ord) (hn₁ : ¬ W.p ∣ n₁)
    (hnj : n = n₁ * W.p ^ j) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    jordanIndex (W.P ℂ) ζ =
      if j = 0 then W.kappa else 1 + (min (W.a - W.w) W.s - j) / W.e := by
  rw [W.jordanIndex_P_primitive (Or.inl h) hn hζ]
  split_ifs with hj
  · subst hj
    rw [pow_zero, mul_one] at hnj
    subst hnj
    exact W.mu_eq_kappa_of_coprime h hn hn₁
  · exact W.mu_eq_of_LTE h hn hn₁ hnj (by omega)

/-- Corollary 5.5 for odd `p`. -/
theorem jordanIndex_P_exponents_of_odd (hp : W.p ≠ 2) {n n₁ j : ℕ} (hn : n ∣ W.ord)
    (hn₁ : ¬ W.p ∣ n₁) (hnj : n = n₁ * W.p ^ j) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    jordanIndex (W.P ℂ) ζ =
      if j = 0 then W.kappa else 1 + (min (W.a - W.w) W.s - j) / W.e :=
  W.jordanIndex_P_exponents (W.LTE_of_odd hp) hn hn₁ hnj hζ

/-- Corollary 5.5: if `s ≤ e`, all Jordan blocks at eigenvalues of order divisible by `p` are
trivial (under the lifting hypothesis, e.g. `p` odd). -/
theorem jordanIndex_P_eq_one_of_s_le (h : W.LTE) (hse : W.s ≤ W.e) {n : ℕ} (hn : n ∣ W.ord)
    (hpn : W.p ∣ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) : jordanIndex (W.P ℂ) ζ = 1 := by
  have hn0 : n ≠ 0 := fun h0 => (W.L_pos W.a).ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ hn))
  obtain ⟨j, n₁, hn₁, hnj⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 W.p W.prime.ne_one
  have hj : j ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hnj
    exact hn₁ (hnj ▸ hpn)
  rw [W.jordanIndex_P_exponents h hn hn₁ (by rw [hnj, mul_comm]) hζ]
  simp only [hj, ↓reduceIte]
  have he := W.one_le_e
  rw [Nat.div_eq_of_lt (by omega)]

/-- Corollary 5.5: the largest Jordan block occurs at the eigenvalue `1` (it has size `κ`). -/
theorem jordanIndex_P_one_eq_max (hL : W.LTE ∨ W.s = W.a) (μ : ℂ) :
    jordanIndex (W.P ℂ) μ ≤ jordanIndex (W.P ℂ) 1 := by
  rw [W.jordanIndex_P_one hL]
  exact W.jordanIndex_P_le hL μ

/-! ### Theorem 1.2 in one statement, and the instances of Remark 5.4(iii) -/

/-- Theorem 1.2(3),(4) in one statement, under the lifting hypothesis (`hL`): the cyclotomic form
of the minimal polynomial, the size `μ_n` of the largest Jordan block at a primitive `n`-th root
of unity, the trivial block at `2`, the largest block `κ` (attained at `1`), and the
diagonalizability criterion. -/
theorem jordan_structure (hL : W.LTE ∨ W.s = W.a) :
    minpoly ℂ (W.P ℂ) = (X - C 2) * ∏ n ∈ W.ord.divisors, cyclotomic n ℂ ^ W.mu n ∧
    (∀ n, n ∣ W.ord → ∀ ζ : ℂ, IsPrimitiveRoot ζ n → jordanIndex (W.P ℂ) ζ = W.mu n) ∧
    jordanIndex (W.P ℂ) 2 = 1 ∧
    (∀ μ, jordanIndex (W.P ℂ) μ ≤ W.kappa) ∧ jordanIndex (W.P ℂ) 1 = W.kappa ∧
    (IsDiagonalizable (W.P ℂ) ↔ W.kappa = 1) ∧
    (IsDiagonalizable (W.P ℂ) ↔ W.e = W.a ∨ W.w + W.s ≤ W.e) :=
  ⟨W.minpoly_P_cyclotomic hL, fun _ hn _ hζ => W.jordanIndex_P_primitive hL hn hζ,
    W.jordanIndex_P_two, W.jordanIndex_P_le hL, W.jordanIndex_P_one hL,
    W.isDiagonalizable_P_iff hL, W.isDiagonalizable_P_iff' hL⟩

/-- Theorem 1.2 for odd `p` (the setting of the paper). -/
theorem jordan_structure_of_odd (hp : W.p ≠ 2) :
    minpoly ℂ (W.P ℂ) = (X - C 2) * ∏ n ∈ W.ord.divisors, cyclotomic n ℂ ^ W.mu n ∧
    (∀ n, n ∣ W.ord → ∀ ζ : ℂ, IsPrimitiveRoot ζ n → jordanIndex (W.P ℂ) ζ = W.mu n) ∧
    jordanIndex (W.P ℂ) 2 = 1 ∧
    (∀ μ, jordanIndex (W.P ℂ) μ ≤ W.kappa) ∧ jordanIndex (W.P ℂ) 1 = W.kappa ∧
    (IsDiagonalizable (W.P ℂ) ↔ W.kappa = 1) ∧
    (IsDiagonalizable (W.P ℂ) ↔ W.e = W.a ∨ W.w + W.s ≤ W.e) :=
  W.jordan_structure (W.LTE_or_of_odd hp)

/-- Remark 5.4(iii): Theorem 1.2 holds for `p = 2` and `d ≡ 1 (mod 4)`. -/
theorem jordan_structure_of_two (hp : W.p = 2) (hd : W.d % 4 = 1) :
    minpoly ℂ (W.P ℂ) = (X - C 2) * ∏ n ∈ W.ord.divisors, cyclotomic n ℂ ^ W.mu n ∧
    (∀ n, n ∣ W.ord → ∀ ζ : ℂ, IsPrimitiveRoot ζ n → jordanIndex (W.P ℂ) ζ = W.mu n) ∧
    jordanIndex (W.P ℂ) 2 = 1 ∧
    (∀ μ, jordanIndex (W.P ℂ) μ ≤ W.kappa) ∧ jordanIndex (W.P ℂ) 1 = W.kappa ∧
    (IsDiagonalizable (W.P ℂ) ↔ W.kappa = 1) ∧
    (IsDiagonalizable (W.P ℂ) ↔ W.e = W.a ∨ W.w + W.s ≤ W.e) :=
  W.jordan_structure (W.LTE_or_of_two hp hd)

/-- Remark 5.4(iii): Theorem 1.2 holds when `c ≡ 0 (mod p^a)` (every prime). -/
theorem jordan_structure_of_dvd_c (hc : W.p ^ W.a ∣ W.c) :
    minpoly ℂ (W.P ℂ) = (X - C 2) * ∏ n ∈ W.ord.divisors, cyclotomic n ℂ ^ W.mu n ∧
    (∀ n, n ∣ W.ord → ∀ ζ : ℂ, IsPrimitiveRoot ζ n → jordanIndex (W.P ℂ) ζ = W.mu n) ∧
    jordanIndex (W.P ℂ) 2 = 1 ∧
    (∀ μ, jordanIndex (W.P ℂ) μ ≤ W.kappa) ∧ jordanIndex (W.P ℂ) 1 = W.kappa ∧
    (IsDiagonalizable (W.P ℂ) ↔ W.kappa = 1) ∧
    (IsDiagonalizable (W.P ℂ) ↔ W.e = W.a ∨ W.w + W.s ≤ W.e) :=
  W.jordan_structure (W.LTE_or_of_dvd_c hc)

/-- Theorem 1.1 (index) as stated in the paper: for an odd prime `p`, over `ℚ`,
(1) `(P - 2)(P^L - 1)^k = 0`, (2) `(P^L - 1)^k` maps every function to a constant, and
(3) `k ≥ κ` are equivalent. -/
theorem index_tfae_of_odd (hp : W.p ≠ 2) (k : ℕ) :
    List.TFAE [(W.P ℚ - 2) * (W.P ℚ ^ W.ord - 1) ^ k = 0,
      ∀ f, ∃ z : ℚ, ((W.P ℚ ^ W.ord - 1) ^ k) f = fun _ => z,
      W.kappa ≤ k] :=
  W.index_tfae (W.LTE_or_of_odd hp) k

/-- Theorem 1.1, last sentence, for an odd prime `p` (any ring of characteristic zero): the
least `k ≥ 1` with `(P - 2)(P^L - 1)^k = 0` is `κ`. -/
theorem isLeast_index_P_of_odd (R : Type*) [CommRing R] [CharZero R] (hp : W.p ≠ 2) :
    IsLeast {k | 1 ≤ k ∧ (W.P R - 2) * (W.P R ^ W.ord - 1) ^ k = 0} W.kappa :=
  W.isLeast_index_P R (W.LTE_or_of_odd hp)

/-- Remark 5.4(i),(ii) for an odd prime `p`: over every commutative ring and for arbitrary
weights, `(P_ω - (ω₀ + ω₁)) (P_ω^L - ω₀^L)^k = 0` for `k ≥ κ`. -/
theorem index_upper_of_odd (R : Type*) [CommRing R] (hp : W.p ≠ 2) (ω₀ ω₁ : R) {k : ℕ}
    (hk : W.kappa ≤ k) :
    (W.Pw R ω₀ ω₁ - (ω₀ + ω₁) • 1) * (W.Pw R ω₀ ω₁ ^ W.ord - ω₀ ^ W.ord • 1) ^ k = 0 :=
  W.index_upper R (W.LTE_or_of_odd hp) ω₀ ω₁ hk

/-- Remark 5.4(iii): Theorem 1.1 for `p = 2` and `d ≡ 1 (mod 4)`. -/
theorem index_tfae_of_two (hp : W.p = 2) (hd : W.d % 4 = 1) (k : ℕ) :
    List.TFAE [(W.P ℚ - 2) * (W.P ℚ ^ W.ord - 1) ^ k = 0,
      ∀ f, ∃ z : ℚ, ((W.P ℚ ^ W.ord - 1) ^ k) f = fun _ => z,
      W.kappa ≤ k] :=
  W.index_tfae (W.LTE_or_of_two hp hd) k

/-- Remark 5.4(iii): Theorem 1.1 when `c ≡ 0 (mod p^a)`. -/
theorem index_tfae_of_dvd_c (hc : W.p ^ W.a ∣ W.c) (k : ℕ) :
    List.TFAE [(W.P ℚ - 2) * (W.P ℚ ^ W.ord - 1) ^ k = 0,
      ∀ f, ∃ z : ℚ, ((W.P ℚ ^ W.ord - 1) ^ k) f = fun _ => z,
      W.kappa ≤ k] :=
  W.index_tfae (W.LTE_or_of_dvd_c hc) k

/-- Remark 5.4(iii): Theorem 4.5 (with weights) for `p = 2` and `d ≡ 1 (mod 4)`. -/
theorem minpoly_Pw_of_two (hp : W.p = 2) (hd : W.d % 4 = 1) (ω₀ ω₁ : ℂ) (h0 : ω₀ ≠ 0)
    (h1 : ω₁ ≠ 0) (hW : (ω₀ + ω₁) ^ W.ord ≠ ω₀ ^ W.ord) :
    minpoly ℂ (W.Pw ℂ ω₀ ω₁) =
      (X - C (ω₀ + ω₁)) * ∏ i ∈ range W.kappa, fac ω₀ (W.L (W.g i)) :=
  W.minpoly_Pw (W.LTE_or_of_two hp hd) ω₀ ω₁ h0 h1 hW

/-- Remark 5.4(iii): Theorem 4.5 (with weights) when `c ≡ 0 (mod p^a)`. -/
theorem minpoly_Pw_of_dvd_c (hc : W.p ^ W.a ∣ W.c) (ω₀ ω₁ : ℂ) (h0 : ω₀ ≠ 0)
    (h1 : ω₁ ≠ 0) (hW : (ω₀ + ω₁) ^ W.ord ≠ ω₀ ^ W.ord) :
    minpoly ℂ (W.Pw ℂ ω₀ ω₁) =
      (X - C (ω₀ + ω₁)) * ∏ i ∈ range W.kappa, fac ω₀ (W.L (W.g i)) :=
  W.minpoly_Pw (W.LTE_or_of_dvd_c hc) ω₀ ω₁ h0 h1 hW

/-- Theorem 4.5 for `P` and odd `p`. -/
theorem minpoly_P_of_odd (hp : W.p ≠ 2) :
    minpoly ℂ (W.P ℂ) = (X - C 2) * ∏ i ∈ range W.kappa, (X ^ W.L (W.g i) - 1) :=
  W.minpoly_P (W.LTE_or_of_odd hp)

/-- Corollary 5.1 for odd `p`: existence and uniqueness of the stationary distribution and the
equivalence (a) ⇔ (b) ⇔ (c). -/
theorem restart_tfae_of_odd (hp : W.p ≠ 2) {π : ZMod W.N → ℚ} (hπ : W.IsStationary π) :
    List.TFAE [W.e = W.a ∨ W.w + W.s ≤ W.e, IsDiagonalizable (W.P ℂ), W.Restart π,
      W.RestartQ π] :=
  W.restart_tfae (W.LTE_or_of_odd hp) hπ

/-! ### Remark 5.4(ii): positive weights -/

theorem pow_ord_ne_of_pos (ω₀ ω₁ : ℝ) (h0 : 0 < ω₀) (h1 : 0 < ω₁) :
    ((ω₀ : ℂ) + ω₁) ^ W.ord ≠ (ω₀ : ℂ) ^ W.ord := by
  have h : ω₀ ^ W.ord < (ω₀ + ω₁) ^ W.ord :=
    pow_lt_pow_left₀ (by linarith) h0.le (W.L_pos _).ne'
  exact_mod_cast h.ne'

/-- Remark 5.4(ii), positive weights: the minimal polynomial of `P_ω` is
`(x - (ω₀ + ω₁)) ∏_{i<κ} (x^{L_{g_i}} - ω₀^{L_{g_i}})`. -/
theorem minpoly_Pw_pos (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℝ) (h0 : 0 < ω₀) (h1 : 0 < ω₁) :
    minpoly ℂ (W.Pw ℂ ω₀ ω₁) =
      (X - C ((ω₀ : ℂ) + ω₁)) * ∏ i ∈ range W.kappa, fac (ω₀ : ℂ) (W.L (W.g i)) :=
  W.minpoly_Pw hL ω₀ ω₁ (by exact_mod_cast h0.ne') (by exact_mod_cast h1.ne')
    (W.pow_ord_ne_of_pos ω₀ ω₁ h0 h1)

/-- Remark 5.4(ii), positive weights: the Jordan structure of `P_ω`. The largest block at
`ω₀ ζ` (`ζ` a primitive `n`-th root of unity, `n ∣ L`) has size `μ_n`, the block at `ω₀ + ω₁`
has size `1`, every block has size at most `κ`, with equality at `ω₀`, and `P_ω` is
diagonalizable iff `κ = 1`. -/
theorem jordan_structure_Pw_pos (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℝ) (h0 : 0 < ω₀)
    (h1 : 0 < ω₁) :
    (∀ n, n ∣ W.ord → ∀ ζ : ℂ, IsPrimitiveRoot ζ n →
      jordanIndex (W.Pw ℂ ω₀ ω₁) (ω₀ * ζ) = W.mu n) ∧
    jordanIndex (W.Pw ℂ ω₀ ω₁) ((ω₀ : ℂ) + ω₁) = 1 ∧
    (∀ μ, jordanIndex (W.Pw ℂ ω₀ ω₁) μ ≤ W.kappa) ∧
    jordanIndex (W.Pw ℂ ω₀ ω₁) ω₀ = W.kappa ∧
    (IsDiagonalizable (W.Pw ℂ ω₀ ω₁) ↔ W.kappa = 1) := by
  have h0' : (ω₀ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h1' : (ω₁ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have hW := W.pow_ord_ne_of_pos ω₀ ω₁ h0 h1
  exact ⟨fun _ hn _ hζ => W.jordanIndex_Pw_primitive hL _ _ h0' h1' hW hn hζ,
    W.jordanIndex_Pw_sum _ _ hW, W.jordanIndex_Pw_le hL _ _ h0' h1' hW,
    W.jordanIndex_Pw_self hL _ _ h0' h1' hW, W.isDiagonalizable_Pw_iff hL _ _ h0' h1' hW⟩

end Walk

end AffineWalk
