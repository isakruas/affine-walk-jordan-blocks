/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  The lower bound on the Fourier side: the leading term of a chain of operators
  `P_ω^M - ω₀^M` on a character, and the divisibility lemma coming from the permutation action
  of `P` on a layer of characters (proof of Theorem 4.5).
-/
import AffineWalk.Upper

namespace AffineWalk

namespace Walk

open Finset Polynomial

variable (W : Walk)

/-! ### The leading term -/

theorem Cw_one (ω₀ ω₁ : ℂ) (M : ℕ) (θ : ZMod W.N) :
    W.Cw ω₀ ω₁ M 1 θ =
      ω₀ ^ (M - 1) * ω₁ * ∑ j ∈ range M, W.ee (θ * W.c * (W.d : ZMod W.N) ^ j) := by
  have h := W.Cu_add 0 0 θ M
  simp only [zero_add, W.Cw_zero_right, one_pow, mul_one] at h
  rw [W.Cw_eq, h, W.Cw_of_lt 1 1 0 1 θ (by omega), zero_add, pow_one]

theorem Tw_chi_lead (ω₀ ω₁ : ℂ) {M : ℕ} {θ : ZMod W.N}
    (h : (W.d : ZMod W.N) ^ M * θ = θ) :
    W.Tw ω₀ ω₁ M (W.chi θ) - W.Cw ω₀ ω₁ M 1 θ • W.chi ((W.m : ZMod W.N) * θ) ∈
      W.Wv (min W.a (W.v θ + 2 * W.e)) := by
  rw [W.Tw_chi ω₀ ω₁ h]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [W.Cw_of_lt ω₀ ω₁ 0 1 θ (by omega)]
  · obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    rw [sum_range_succ', zero_add, pow_one, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (W.chi_mem_Wv ?_)
    have he := W.one_le_e
    have h2 : (l + 1 + 1) * W.e = l * W.e + W.e + W.e := by ring
    rw [W.v_m_pow_mul, h2]
    omega

/-- The leading term of a chain on the character `χ_ξ` with `v(ξ) = a - a'`:
if `L_{a' - ie} ∣ M_i` for all `i`, then for `I e < a'`,
`∏_{i<I} (P_ω^{M_i} - ω₀^{M_i}) χ_ξ = (∏_{i<I} C(M_i, 1, m^i ξ)) χ_{m^I ξ}` modulo characters of
larger valuation. -/
theorem lower_chain (ω₀ ω₁ : ℂ) (Ms : ℕ → ℕ) (ξ : ZMod W.N) (hξ : W.v ξ = W.a - W.a')
    (hMs : ∀ i, W.L (W.a' - i * W.e) ∣ Ms i) :
    ∀ I, I * W.e < W.a' →
      aeval (W.Pw ℂ ω₀ ω₁) (∏ i ∈ range I, fac ω₀ (Ms i)) (W.chi ξ) -
        (∏ i ∈ range I, W.Cw ω₀ ω₁ (Ms i) 1 ((W.m : ZMod W.N) ^ i * ξ)) •
          W.chi ((W.m : ZMod W.N) ^ I * ξ) ∈ W.Wv (W.a - W.a' + I * W.e + 1) := by
  intro I
  induction I with
  | zero => intro _; simp
  | succ I ih =>
    intro hI
    have hmul : (I + 1) * W.e = I * W.e + W.e := Nat.succ_mul _ _
    rw [hmul] at hI ⊢
    have ih' := ih (by omega)
    have ha' := W.a'_le
    have he := W.one_le_e
    have hvθ : W.v ((W.m : ZMod W.N) ^ I * ξ) = W.a - W.a' + I * W.e := by
      rw [W.v_m_pow_mul, hξ]; omega
    have hdθ : (W.d : ZMod W.N) ^ Ms I * ((W.m : ZMod W.N) ^ I * ξ) =
        (W.m : ZMod W.N) ^ I * ξ :=
      W.d_pow_mul_eq ((W.L_dvd_L (by rw [hvθ]; omega)).trans (hMs I))
    rw [W.aeval_prod_succ, prod_range_succ]
    have key : ∀ (A : ZMod W.N → ℂ) (G c : ℂ),
        W.Tw ω₀ ω₁ (Ms I) A - (G * c) • W.chi ((W.m : ZMod W.N) ^ (I + 1) * ξ) =
          W.Tw ω₀ ω₁ (Ms I) (A - G • W.chi ((W.m : ZMod W.N) ^ I * ξ)) +
            G • (W.Tw ω₀ ω₁ (Ms I) (W.chi ((W.m : ZMod W.N) ^ I * ξ)) -
              c • W.chi ((W.m : ZMod W.N) * ((W.m : ZMod W.N) ^ I * ξ))) := by
      intro A G c
      have hm : (W.m : ZMod W.N) ^ (I + 1) * ξ =
          (W.m : ZMod W.N) * ((W.m : ZMod W.N) ^ I * ξ) := by ring
      rw [hm, map_sub, map_smul, smul_sub, smul_smul]
      abel
    rw [key]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · refine W.map_Wv _ (fun θ' hθ' => ?_) ih'
      have hd' : (W.d : ZMod W.N) ^ Ms I * θ' = θ' :=
        W.d_pow_mul_eq ((W.L_dvd_L (by omega)).trans (hMs I))
      exact W.Wv_anti (by omega) (W.Tw_chi_mem ω₀ ω₁ hd')
    · exact W.Wv_anti (by rw [hvθ]; omega) (W.Tw_chi_lead ω₀ ω₁ hdθ)

/-! ### The action on a layer of characters -/

/-- The Fourier coefficients of `f` at the frequencies of valuation exactly `k`. -/
noncomputable def proj (k : ℕ) : (ZMod W.N → ℂ) →ₗ[ℂ] (ZMod W.N → ℂ) where
  toFun f θ := if W.v θ = k then W.chiBasis.repr f θ else 0
  map_add' f g := by
    funext θ
    simp only [map_add, Finsupp.add_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' z f := by
    funext θ
    simp only [map_smul, Finsupp.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

theorem proj_chi (k : ℕ) (φ : ZMod W.N) :
    W.proj k (W.chi φ) = if W.v φ = k then Pi.single φ 1 else 0 := by
  funext θ
  have hrepr : W.chiBasis.repr (W.chi φ) = Finsupp.single φ 1 := by
    rw [← W.chiBasis_apply, Module.Basis.repr_self]
  simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, hrepr, Finsupp.single_apply]
  by_cases h : φ = θ
  · subst h
    by_cases hv : W.v φ = k <;> simp [hv]
  · have h' : θ ≠ φ := fun e => h e.symm
    by_cases hv : W.v φ = k <;> simp [h, h', hv]

/-- The shift `(S c)(θ) = c(d θ)` on functions of the frequency. -/
def shift : (ZMod W.N → ℂ) →ₗ[ℂ] (ZMod W.N → ℂ) where
  toFun c θ := c ((W.d : ZMod W.N) * θ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_pow_apply (j : ℕ) (c : ZMod W.N → ℂ) (θ : ZMod W.N) :
    (W.shift ^ j) c θ = c ((W.d : ZMod W.N) ^ j * θ) := by
  induction j generalizing c with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    show c ((W.d : ZMod W.N) * ((W.d : ZMod W.N) ^ j * θ)) = _
    congr 1
    ring

theorem exists_d_mul (φ : ZMod W.N) : ∃ φ', φ = (W.d : ZMod W.N) * φ' :=
  ⟨(W.d : ZMod W.N)⁻¹ * φ, by rw [← mul_assoc, W.d_mul_inv, one_mul]⟩

theorem v_d_mul (φ : ZMod W.N) : W.v ((W.d : ZMod W.N) * φ) = W.v φ :=
  W.v_mul_of_isUnit W.isUnit_d _

theorem proj_Pw_chi (ω₀ ω₁ : ℂ) {k : ℕ} (hk : k < W.a) {φ : ZMod W.N} (hφ : k ≤ W.v φ) :
    W.proj k (W.Pw ℂ ω₀ ω₁ (W.chi φ)) = ω₀ • W.shift (W.proj k (W.chi φ)) := by
  obtain ⟨φ', rfl⟩ := W.exists_d_mul φ
  rw [W.v_d_mul] at hφ
  have he := W.one_le_e
  have hm : W.v ((W.m : ZMod W.N) * φ') ≠ k := by
    rw [W.v_mul, W.v_m]; omega
  rw [W.Pw_chi, map_add, map_smul, map_smul, W.proj_chi, W.proj_chi, W.proj_chi, W.v_d_mul,
    ite_eq_right hm, smul_zero, add_zero]
  by_cases h : W.v φ' = k
  · rw [ite_eq_left h, ite_eq_left h]
    congr 1
    funext θ
    show (Pi.single φ' (1 : ℂ) : ZMod W.N → ℂ) θ =
      (Pi.single ((W.d : ZMod W.N) * φ') (1 : ℂ) : ZMod W.N → ℂ) ((W.d : ZMod W.N) * θ)
    simp only [Pi.single_apply, W.isUnit_d.mul_right_inj]
  · rw [ite_eq_right h, ite_eq_right h]
    simp

theorem Pw_mem_Wv (ω₀ ω₁ : ℂ) {k : ℕ} {f : ZMod W.N → ℂ} (hf : f ∈ W.Wv k) :
    W.Pw ℂ ω₀ ω₁ f ∈ W.Wv k := by
  refine W.map_Wv _ (fun φ hφ => ?_) hf
  obtain ⟨φ', rfl⟩ := W.exists_d_mul φ
  rw [W.v_d_mul] at hφ
  rw [W.Pw_chi]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (W.chi_mem_Wv hφ))
    (Submodule.smul_mem _ _ (W.chi_mem_Wv ?_))
  have := W.v_le φ'
  rw [W.v_mul, W.v_m]
  omega

theorem Pw_pow_mem_Wv (ω₀ ω₁ : ℂ) {k : ℕ} : ∀ (n : ℕ) {f : ZMod W.N → ℂ}, f ∈ W.Wv k →
    (W.Pw ℂ ω₀ ω₁ ^ n) f ∈ W.Wv k
  | 0, _, hf => by simpa using hf
  | n + 1, _, hf => by
    rw [pow_succ, mul_apply_eq_comp]
    exact Pw_pow_mem_Wv ω₀ ω₁ n (W.Pw_mem_Wv ω₀ ω₁ hf)

theorem aeval_mem_Wv (ω₀ ω₁ : ℂ) (R : ℂ[X]) {k : ℕ} {f : ZMod W.N → ℂ} (hf : f ∈ W.Wv k) :
    aeval (W.Pw ℂ ω₀ ω₁) R f ∈ W.Wv k := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (W.Pw_pow_mem_Wv ω₀ ω₁ i hf)

theorem proj_Pw (ω₀ ω₁ : ℂ) {k : ℕ} (hk : k < W.a) {f : ZMod W.N → ℂ} (hf : f ∈ W.Wv k) :
    W.proj k (W.Pw ℂ ω₀ ω₁ f) = ω₀ • W.shift (W.proj k f) := by
  have hEq : Set.EqOn (⇑(W.proj k ∘ₗ W.Pw ℂ ω₀ ω₁))
      (⇑(ω₀ • (W.shift ∘ₗ W.proj k) : (ZMod W.N → ℂ) →ₗ[ℂ] (ZMod W.N → ℂ)))
      (W.chi '' {θ | k ≤ W.v θ}) := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact W.proj_Pw_chi ω₀ ω₁ hk hφ
  exact LinearMap.eqOn_span (f := W.proj k ∘ₗ W.Pw ℂ ω₀ ω₁)
    (g := ω₀ • (W.shift ∘ₗ W.proj k)) hEq hf

theorem proj_eq_zero {k : ℕ} {f : ZMod W.N → ℂ} (hf : f ∈ W.Wv (k + 1)) : W.proj k f = 0 := by
  have hEq : Set.EqOn (W.proj k) (0 : (ZMod W.N → ℂ) →ₗ[ℂ] (ZMod W.N → ℂ))
      (W.chi '' {θ | k + 1 ≤ W.v θ}) := by
    rintro _ ⟨φ, hφ, rfl⟩
    have hne : W.v φ ≠ k := by
      have : k + 1 ≤ W.v φ := hφ
      omega
    rw [W.proj_chi, ite_eq_right hne]
    rfl
  exact LinearMap.eqOn_span hEq hf

theorem proj_pow (ω₀ ω₁ : ℂ) {k : ℕ} (hk : k < W.a) : ∀ (n : ℕ) {f : ZMod W.N → ℂ},
    f ∈ W.Wv k → W.proj k ((W.Pw ℂ ω₀ ω₁ ^ n) f) = ((ω₀ • W.shift) ^ n) (W.proj k f)
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    rw [pow_succ, mul_apply_eq_comp, proj_pow ω₀ ω₁ hk n (W.Pw_mem_Wv ω₀ ω₁ hf),
      W.proj_Pw ω₀ ω₁ hk hf, pow_succ, mul_apply_eq_comp]
    rfl

theorem proj_aeval (ω₀ ω₁ : ℂ) {k : ℕ} (hk : k < W.a) (R : ℂ[X]) {f : ZMod W.N → ℂ}
    (hf : f ∈ W.Wv k) :
    W.proj k (aeval (W.Pw ℂ ω₀ ω₁) R f) = aeval (ω₀ • W.shift) R (W.proj k f) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, W.proj_pow ω₀ ω₁ hk i hf]

/-- For `v(η) = k < a`: `d^n η = η` iff `L_{a-k} ∣ n`. -/
theorem d_pow_mul_eq_iff {η : ZMod W.N} (hη : W.v η < W.a) (n : ℕ) :
    (W.d : ZMod W.N) ^ n * η = η ↔ W.L (W.a - W.v η) ∣ n := by
  constructor
  · intro h
    have h2 : ((W.d : ZMod W.N) ^ n - 1) * η = 0 := by linear_combination h
    rw [W.mul_eq_zero_iff] at h2
    exact (W.L_dvd_iff (Nat.sub_le _ _) n).mpr (by omega)
  · exact W.d_pow_mul_eq

/-- The divisibility lemma: if `R(P_ω) χ_η` has no component on the characters of valuation
`v(η) < a`, then `x^{L_g} - ω₀^{L_g}` divides `R`, where `g = a - v(η)`. -/
theorem fac_dvd_of_mem (ω₀ ω₁ : ℂ) (hω₀ : ω₀ ≠ 0) {η : ZMod W.N} (hη : W.v η < W.a) (R : ℂ[X])
    (h : aeval (W.Pw ℂ ω₀ ω₁) R (W.chi η) ∈ W.Wv (W.v η + 1)) :
    fac ω₀ (W.L (W.a - W.v η)) ∣ R := by
  have hLpos := W.L_pos (W.a - W.v η)
  have hmonic : (fac ω₀ (W.L (W.a - W.v η))).Monic := monic_X_pow_sub_C _ hLpos.ne'
  have hdeg : (fac ω₀ (W.L (W.a - W.v η))).natDegree = W.L (W.a - W.v η) :=
    natDegree_X_pow_sub_C _
  -- transport to the layer
  have h0 : aeval (ω₀ • W.shift) R (Pi.single η (1 : ℂ)) = 0 := by
    have h1 := W.proj_aeval ω₀ ω₁ hη R (W.chi_mem_Wv (le_refl (W.v η)))
    rw [W.proj_eq_zero h, W.proj_chi, ite_eq_left rfl] at h1
    exact h1.symm
  -- the shift has order `L_g` on `δ_η`
  have hshift : ∀ j : ℕ, ∀ θ : ZMod W.N, ((ω₀ • W.shift) ^ j) (Pi.single η (1 : ℂ)) θ =
      ω₀ ^ j * (if (W.d : ZMod W.N) ^ j * θ = η then 1 else 0) := by
    intro j θ
    rw [_root_.smul_pow, LinearMap.smul_apply, Pi.smul_apply, W.shift_pow_apply, smul_eq_mul,
      Pi.single_apply]
  have hfac0 : aeval (ω₀ • W.shift) (fac ω₀ (W.L (W.a - W.v η))) (Pi.single η (1 : ℂ)) = 0 := by
    funext θ
    have hiff : (W.d : ZMod W.N) ^ W.L (W.a - W.v η) * θ = η ↔ θ = η := by
      constructor
      · intro hθ
        have hv : W.v θ = W.v η := by
          rw [← hθ, W.v_mul_of_isUnit (W.isUnit_d_pow _)]
        have : (W.d : ZMod W.N) ^ W.L (W.a - W.v η) * θ = θ :=
          W.d_pow_mul_eq (by rw [hv])
        rw [← this, hθ]
      · rintro rfl
        exact W.d_pow_mul_eq dvd_rfl
    simp only [fac, map_sub, aeval_X_pow, aeval_C, LinearMap.sub_apply, Pi.sub_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, hshift, hiff, Pi.single_apply]
    ring
  -- the remainder vanishes
  set r := R %ₘ fac ω₀ (W.L (W.a - W.v η)) with hr
  have hrdeg : r.natDegree < W.L (W.a - W.v η) := by
    have hne1 : fac ω₀ (W.L (W.a - W.v η)) ≠ 1 := by
      intro h1
      have := congrArg natDegree h1
      rw [hdeg, natDegree_one] at this
      omega
    have := natDegree_modByMonic_lt R hmonic hne1
    rwa [hdeg] at this
  have hr0 : aeval (ω₀ • W.shift) r (Pi.single η (1 : ℂ)) = 0 := by
    have hsplit := modByMonic_add_div R (fac ω₀ (W.L (W.a - W.v η)))
    rw [← hsplit, mul_comm, map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, hfac0,
      map_zero, add_zero] at h0
    exact h0
  have hcoeff : ∀ j₀, j₀ < W.L (W.a - W.v η) → r.coeff j₀ = 0 := by
    intro j₀ hj₀
    have hev := congrFun hr0 ((W.d : ZMod W.N) ^ (W.L (W.a - W.v η) - j₀) * η)
    rw [aeval_eq_sum_range' hrdeg, LinearMap.sum_apply, Finset.sum_apply] at hev
    have hterm : ∀ j ∈ range (W.L (W.a - W.v η)),
        (r.coeff j • (ω₀ • W.shift) ^ j) (Pi.single η (1 : ℂ))
          ((W.d : ZMod W.N) ^ (W.L (W.a - W.v η) - j₀) * η) =
        if j = j₀ then r.coeff j₀ * ω₀ ^ j₀ else 0 := by
      intro j hj
      rw [mem_range] at hj
      rw [LinearMap.smul_apply, Pi.smul_apply, hshift, ← mul_assoc, ← pow_add, smul_eq_mul]
      by_cases hjj : j = j₀
      · subst hjj
        have hyes : (W.d : ZMod W.N) ^ (j + (W.L (W.a - W.v η) - j)) * η = η :=
          (W.d_pow_mul_eq_iff hη _).mpr (by rw [Nat.add_sub_cancel' hj.le])
        simp only [hyes, ite_true, mul_one]
      · have hno : ¬ (W.d : ZMod W.N) ^ (j + (W.L (W.a - W.v η) - j₀)) * η = η := by
          rw [W.d_pow_mul_eq_iff hη]
          rintro ⟨q, hq⟩
          rcases q with _ | _ | q
          · omega
          · omega
          · rw [Nat.mul_succ, Nat.mul_succ] at hq
            omega
        simp only [hno, hjj, ite_false, mul_zero]
    rw [sum_congr rfl hterm, sum_ite_eq' , ite_eq_left (mem_range.mpr hj₀)] at hev
    exact (mul_eq_zero.mp hev).resolve_right (pow_ne_zero _ hω₀)
  have hrzero : r = 0 := by
    ext j
    rw [coeff_zero]
    rcases Nat.lt_or_ge j (W.L (W.a - W.v η)) with hj | hj
    · exact hcoeff j hj
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hrdeg hj)
  exact (modByMonic_eq_zero_iff_dvd hmonic).mp hrzero

end Walk

end AffineWalk
