/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  The index formula (Theorem 1.1) and the minimal polynomial (Theorem 4.5), over `ℂ` and with
  weights.
-/
import AffineWalk.Lower
import AffineWalk.Gauss

namespace AffineWalk

namespace Walk

open Finset Polynomial

variable (W : Walk)

theorem lt_kappa_iff (I : ℕ) : I < W.kappa ↔ I * W.e < W.a' := by
  rw [← not_le, W.kappa_le_iff, not_le]

/-- `g_0 = a` and `g_i = a' - i e` for `i ≥ 1`. -/
noncomputable def g (i : ℕ) : ℕ := if i = 0 then W.a else W.a' - i * W.e

/-- The frequency `ξ = p^(a - a')`, of valuation `a - a'`. -/
noncomputable def xi : ZMod W.N := (W.p : ZMod W.N) ^ (W.a - W.a')

theorem v_xi : W.v W.xi = W.a - W.a' := by
  have h := W.v_pow_mul_unit (W.a - W.a') 1
  rw [Units.val_one, mul_one] at h
  rw [xi, h]
  omega

theorem Cw_one_ne_zero (ω₀ ω₁ : ℂ) (h0 : ω₀ ≠ 0) (h1 : ω₁ ≠ 0) {M : ℕ} (hM : 0 < M)
    (hLM : W.L 1 ∣ M) {θ : ZMod W.N} (hθ : W.a ≤ W.v (θ * W.c) + W.w) :
    W.Cw ω₀ ω₁ M 1 θ ≠ 0 := by
  rw [W.Cw_one]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) h1) (W.gauss_sum_ne_zero (θ * W.c) hM hLM hθ)

/-- The step of the lower bound: if `R(P_ω) ∏_{i<I} (P_ω^{M_i} - ω₀^{M_i})` kills the character
`χ_ξ`, where `L_{a'-ie} ∣ M_i` and `I e < a'`, then `x^{L_{a'-Ie}} - ω₀^{L_{a'-Ie}}` divides `R`. -/
theorem fac_dvd_of_chain (ω₀ ω₁ : ℂ) (h0 : ω₀ ≠ 0) (h1 : ω₁ ≠ 0) (Ms : ℕ → ℕ)
    (hMs : ∀ i, W.L (W.a' - i * W.e) ∣ Ms i) (hpos : ∀ i, 0 < Ms i) {I : ℕ}
    (hI : I * W.e < W.a') (R : ℂ[X])
    (hR : aeval (W.Pw ℂ ω₀ ω₁) (R * ∏ i ∈ range I, fac ω₀ (Ms i)) (W.chi W.xi) = 0) :
    fac ω₀ (W.L (W.a' - I * W.e)) ∣ R := by
  have ha' := W.a'_le
  have hchain := W.lower_chain ω₀ ω₁ Ms W.xi W.v_xi hMs I hI
  have hvη : W.v ((W.m : ZMod W.N) ^ I * W.xi) = W.a - W.a' + I * W.e := by
    rw [W.v_m_pow_mul, W.v_xi]; omega
  have hG : ∏ i ∈ range I, W.Cw ω₀ ω₁ (Ms i) 1 ((W.m : ZMod W.N) ^ i * W.xi) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi => ?_
    rw [mem_range] at hi
    have hie : i * W.e ≤ I * W.e := Nat.mul_le_mul_right _ hi.le
    refine W.Cw_one_ne_zero ω₀ ω₁ h0 h1 (hpos i) ((W.L_dvd_L (by omega)).trans (hMs i)) ?_
    rw [W.v_mul, W.v_m_pow_mul, W.v_c, W.v_xi]
    unfold a'
    omega
  rw [map_mul, mul_apply_eq_comp] at hR
  -- `R(P)` of the leading term lies one level up
  have hmem := W.aeval_mem_Wv ω₀ ω₁ R hchain
  rw [map_sub, hR, zero_sub, map_smul] at hmem
  have hmem2 : aeval (W.Pw ℂ ω₀ ω₁) R (W.chi ((W.m : ZMod W.N) ^ I * W.xi)) ∈
      W.Wv (W.v ((W.m : ZMod W.N) ^ I * W.xi) + 1) := by
    rw [hvη]
    have h2 := Submodule.smul_mem _
      (-(∏ i ∈ range I, W.Cw ω₀ ω₁ (Ms i) 1 ((W.m : ZMod W.N) ^ i * W.xi))⁻¹) hmem
    rwa [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hG, one_smul] at h2
  have hdvd := W.fac_dvd_of_mem ω₀ ω₁ h0 (by rw [hvη]; omega) R hmem2
  have hidx : W.a - W.v ((W.m : ZMod W.N) ^ I * W.xi) = W.a' - I * W.e := by
    rw [hvη]; omega
  rwa [hidx] at hdvd

theorem aeval_index_poly (ω₀ ω₁ : ℂ) (k : ℕ) :
    aeval (W.Pw ℂ ω₀ ω₁) ((X - C (ω₀ + ω₁)) * ∏ _i ∈ range k, fac ω₀ W.ord) =
      (W.Pw ℂ ω₀ ω₁ - (ω₀ + ω₁) • 1) * (W.Pw ℂ ω₀ ω₁ ^ W.ord - ω₀ ^ W.ord • 1) ^ k := by
  rw [prod_const, card_range, map_mul, map_pow, W.aeval_fac]
  simp [Tw, Algebra.algebraMap_eq_smul_one, add_smul]

/-- The lower bound of Theorem 1.1 over `ℂ`, with weights `ω₀ ω₁ ≠ 0`. It holds for every prime
`p` (no lifting-the-exponent hypothesis). -/
theorem index_Pw_lower (ω₀ ω₁ : ℂ) (h0 : ω₀ ≠ 0) (h1 : ω₁ ≠ 0) {k : ℕ}
    (h : (W.Pw ℂ ω₀ ω₁ - (ω₀ + ω₁) • 1) * (W.Pw ℂ ω₀ ω₁ ^ W.ord - ω₀ ^ W.ord • 1) ^ k = 0) :
    W.kappa ≤ k := by
  rw [← W.aeval_index_poly] at h
  by_contra hk
  rw [not_le, W.lt_kappa_iff] at hk
  have hdvd := W.fac_dvd_of_chain ω₀ ω₁ h0 h1 (fun _ => W.ord)
    (fun i => W.L_dvd_L (le_trans (Nat.sub_le _ _) W.a'_le)) (fun _ => W.L_pos _) hk
    (X - C (ω₀ + ω₁)) (by rw [h]; rfl)
  have hroot : (fac ω₀ (W.L (W.a' - k * W.e))).eval ω₀ = 0 := by simp [fac]
  have h2 := eval_dvd (x := ω₀) hdvd
  rw [hroot, zero_dvd_iff] at h2
  simp at h2
  exact h1 h2

/-- The upper bound of Theorem 1.1 over `ℂ`, with arbitrary weights. -/
theorem index_Pw_upper (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℂ) {k : ℕ} (hk : W.kappa ≤ k) :
    (W.Pw ℂ ω₀ ω₁ - (ω₀ + ω₁) • 1) * (W.Pw ℂ ω₀ ω₁ ^ W.ord - ω₀ ^ W.ord • 1) ^ k = 0 := by
  rw [← W.aeval_index_poly]
  exact W.annihilate hL ω₀ ω₁ (fun _ => W.ord) rfl
    (fun i _ => W.L_dvd_L (le_trans (Nat.sub_le _ _) W.a'_le)) hk

/-- Theorem 1.1 over `ℂ`, with weights: for `ω₀ ω₁ ≠ 0`, the least `k` with
`(P_ω - (ω₀ + ω₁))(P_ω^L - ω₀^L)^k = 0` is `κ`. -/
theorem index_Pw (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℂ) (h0 : ω₀ ≠ 0) (h1 : ω₁ ≠ 0) (k : ℕ) :
    (W.Pw ℂ ω₀ ω₁ - (ω₀ + ω₁) • 1) * (W.Pw ℂ ω₀ ω₁ ^ W.ord - ω₀ ^ W.ord • 1) ^ k = 0 ↔
      W.kappa ≤ k :=
  ⟨W.index_Pw_lower ω₀ ω₁ h0 h1, W.index_Pw_upper hL ω₀ ω₁⟩

theorem aeval_const (ω₀ ω₁ : ℂ) (R : ℂ[X]) :
    aeval (W.Pw ℂ ω₀ ω₁) R (fun _ => 1) = R.eval (ω₀ + ω₁) • (fun _ : ZMod W.N => (1 : ℂ)) := by
  apply Module.End.aeval_apply_of_hasEigenvector
  refine ⟨Module.End.mem_eigenspace_iff.mpr (W.Pw_const ω₀ ω₁ 1), ?_⟩
  intro h
  have := congrFun h 0
  simp at this

/-- Theorem 4.5 (minimal polynomial), with weights: if `ω₀ ω₁ ≠ 0` and `(ω₀ + ω₁)^L ≠ ω₀^L`,
the minimal polynomial of `P_ω` is `(x - (ω₀ + ω₁)) ∏_{i<κ} (x^{L_{g_i}} - ω₀^{L_{g_i}})`. -/
theorem minpoly_Pw (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℂ) (h0 : ω₀ ≠ 0) (h1 : ω₁ ≠ 0)
    (hW : (ω₀ + ω₁) ^ W.ord ≠ ω₀ ^ W.ord) :
    minpoly ℂ (W.Pw ℂ ω₀ ω₁) =
      (X - C (ω₀ + ω₁)) * ∏ i ∈ range W.kappa, fac ω₀ (W.L (W.g i)) := by
  have ha' := W.a'_le
  have hg0 : W.g 0 = W.a := by simp [g]
  have hgi : ∀ i, 1 ≤ i → W.g i = W.a' - i * W.e := by
    intro i hi
    simp [g, show i ≠ 0 by omega]
  have hgle : ∀ i, W.g i ≤ W.a := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hg0]
    · rw [hgi i hi]; omega
  have hann : aeval (W.Pw ℂ ω₀ ω₁)
      ((X - C (ω₀ + ω₁)) * ∏ i ∈ range W.kappa, fac ω₀ (W.L (W.g i))) = 0 :=
    W.annihilate hL ω₀ ω₁ (fun i => W.L (W.g i)) (by rw [hg0]; rfl)
      (fun i hi => by rw [hgi i hi]) le_rfl
  have hmonic : ((X - C (ω₀ + ω₁)) * ∏ i ∈ range W.kappa, fac ω₀ (W.L (W.g i))).Monic :=
    (monic_X_sub_C _).mul
      (monic_prod_of_monic _ _ fun i _ => monic_X_pow_sub_C _ (W.L_pos _).ne')
  have hint : IsIntegral ℂ (W.Pw ℂ ω₀ ω₁) := Algebra.IsIntegral.isIntegral _
  have hμ := minpoly.aeval ℂ (W.Pw ℂ ω₀ ω₁)
  -- the chain divides the minimal polynomial
  have hchain : ∀ I, I ≤ W.kappa →
      ∏ i ∈ range I, fac ω₀ (W.L (W.g i)) ∣ minpoly ℂ (W.Pw ℂ ω₀ ω₁) := by
    intro I
    induction I with
    | zero => intro _; simp
    | succ I ih =>
      intro hI
      obtain ⟨R, hR⟩ := ih (by omega)
      rw [prod_range_succ, hR]
      refine mul_dvd_mul_left _ ?_
      rcases Nat.eq_zero_or_pos I with rfl | hIpos
      · -- the first factor: use a character of valuation `0`
        have hv1 : W.v (1 : ZMod W.N) = 0 := W.v_of_isUnit isUnit_one
        have hR' : minpoly ℂ (W.Pw ℂ ω₀ ω₁) = R := by simpa using hR
        have hmem : aeval (W.Pw ℂ ω₀ ω₁) R (W.chi 1) ∈ W.Wv (W.v (1 : ZMod W.N) + 1) := by
          rw [← hR', hμ]
          exact Submodule.zero_mem _
        have hdvd := W.fac_dvd_of_mem ω₀ ω₁ h0
          (by rw [hv1]; exact lt_of_lt_of_le Nat.zero_lt_one W.one_le_a) R hmem
        rwa [hv1, Nat.sub_zero, ← hg0] at hdvd
      · have hIe : I * W.e < W.a' := (W.lt_kappa_iff I).mp (by omega)
        have hdvd := W.fac_dvd_of_chain ω₀ ω₁ h0 h1 (fun i => W.L (W.g i))
          (fun i => by
            rcases Nat.eq_zero_or_pos i with rfl | hi
            · rw [hg0]; exact W.L_dvd_L (by omega)
            · rw [hgi i hi])
          (fun _ => W.L_pos _) hIe R (by rw [mul_comm, ← hR, hμ]; rfl)
        rwa [← hgi I hIpos] at hdvd
  have hroot : (X - C (ω₀ + ω₁)) ∣ minpoly ℂ (W.Pw ℂ ω₀ ω₁) := by
    rw [dvd_iff_isRoot, IsRoot]
    have h := W.aeval_const ω₀ ω₁ (minpoly ℂ (W.Pw ℂ ω₀ ω₁))
    rw [hμ] at h
    have h2 := congrFun h 0
    simpa using h2.symm
  have hcop : IsCoprime (X - C (ω₀ + ω₁)) (∏ i ∈ range W.kappa, fac ω₀ (W.L (W.g i))) := by
    rw [(irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot, eval_prod,
      prod_eq_zero_iff]
    rintro ⟨i, _, hi⟩
    obtain ⟨q, hq⟩ : W.L (W.g i) ∣ W.ord := W.L_dvd_L (hgle i)
    have hi' : (ω₀ + ω₁) ^ W.L (W.g i) = ω₀ ^ W.L (W.g i) := by
      simpa [fac, sub_eq_zero] using hi
    exact hW (by rw [hq, pow_mul, pow_mul, hi'])
  exact eq_of_monic_of_associated (minpoly.monic hint) hmonic
    (associated_of_dvd_dvd (minpoly.dvd ℂ _ hann)
      (hcop.mul_dvd hroot (hchain W.kappa le_rfl)))

end Walk

end AffineWalk
