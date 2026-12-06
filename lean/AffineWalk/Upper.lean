/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  The upper bound: products of the operators `P_ω^M - ω₀^M` push every function down to the
  constants (Theorem 3.3 and the annihilation half of Theorem 4.5).
-/
import AffineWalk.Levels

namespace AffineWalk

open Polynomial

/-- The polynomial `x^M - ω₀^M`. -/
noncomputable def fac (ω₀ : ℂ) (M : ℕ) : ℂ[X] := X ^ M - C (ω₀ ^ M)

namespace Walk

open Finset

variable (W : Walk)

/-! ### The index `κ` -/

theorem a'_pos : 1 ≤ W.a' := by
  have h1 := W.one_le_a
  have h2 := W.one_le_w
  unfold a'
  omega

theorem a'_le : W.a' ≤ W.a := min_le_left _ _

theorem le_kappa_mul : W.a' ≤ W.kappa * W.e := by
  have he := W.one_le_e
  have h := Nat.lt_div_mul_add (a := W.a' + W.e - 1) he
  unfold kappa
  omega

theorem kappa_le_iff (k : ℕ) : W.kappa ≤ k ↔ W.a' ≤ k * W.e := by
  constructor
  · intro h
    exact le_trans W.le_kappa_mul (Nat.mul_le_mul_right _ h)
  · intro h
    have he := W.one_le_e
    have h1 : (W.a' + W.e - 1) / W.e < k + 1 :=
      (Nat.div_lt_iff_lt_mul he).mpr (by rw [Nat.succ_mul]; omega)
    unfold kappa
    omega

theorem one_le_kappa : 1 ≤ W.kappa := by
  by_contra h
  have h0 := (W.kappa_le_iff 0).mp (by omega)
  have := W.a'_pos
  omega

/-! ### Products of the factors -/

theorem aeval_fac (ω₀ ω₁ : ℂ) (M : ℕ) :
    aeval (W.Pw ℂ ω₀ ω₁) (fac ω₀ M) = W.Tw ω₀ ω₁ M := by
  simp [fac, Tw, Algebra.algebraMap_eq_smul_one, _root_.smul_pow]

theorem aeval_prod_succ (ω₀ ω₁ : ℂ) (Ms : ℕ → ℕ) (n : ℕ) (f : ZMod W.N → ℂ) :
    aeval (W.Pw ℂ ω₀ ω₁) (∏ i ∈ range (n + 1), fac ω₀ (Ms i)) f =
      W.Tw ω₀ ω₁ (Ms n) (aeval (W.Pw ℂ ω₀ ω₁) (∏ i ∈ range n, fac ω₀ (Ms i)) f) := by
  rw [prod_range_succ, mul_comm, map_mul, mul_apply_eq_comp, W.aeval_fac]

/-- Level drop along a chain: if `M_0 = L` and `L_{a' - ie} ∣ M_i` for `i ≥ 1`, then
`∏_{i<n} (P_ω^{M_i} - ω₀^{M_i})` maps every function into the span of the characters of
valuation at least `a - a' + n e`. -/
theorem chain_mem (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℂ) (Ms : ℕ → ℕ) (hM0 : Ms 0 = W.ord)
    (hMs : ∀ i, 1 ≤ i → W.L (W.a' - i * W.e) ∣ Ms i) :
    ∀ n, 1 ≤ n → ∀ f : ZMod W.N → ℂ,
      aeval (W.Pw ℂ ω₀ ω₁) (∏ i ∈ range n, fac ω₀ (Ms i)) f ∈
        W.Wv (min W.a (W.a - W.a' + n * W.e)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro f
    rw [prod_range_one, W.aeval_fac, hM0]
    have hf : f ∈ W.Wv 0 := by rw [W.Wv_zero]; exact Submodule.mem_top
    refine W.map_Wv _ (fun θ _ => ?_) hf
    exact W.Wv_anti (by omega) (W.D_chi_mem hL ω₀ ω₁ θ)
  | succ n hn ih =>
    intro f
    rw [W.aeval_prod_succ]
    refine W.map_Wv _ (fun θ hθ => ?_) (ih f)
    have hd : (W.d : ZMod W.N) ^ Ms n * θ = θ := by
      apply W.d_pow_mul_eq
      exact (W.L_dvd_L (by have := W.a'_le; omega)).trans (hMs n hn)
    refine W.Wv_anti ?_ (W.Tw_chi_mem ω₀ ω₁ hd)
    rw [Nat.succ_mul]
    omega

theorem Pw_const (ω₀ ω₁ z : ℂ) :
    W.Pw ℂ ω₀ ω₁ (fun _ => z) = (ω₀ + ω₁) • (fun _ : ZMod W.N => z) := by
  funext r
  simp [add_mul]

/-- Annihilation: `(P_ω - W) ∏_{i<n} (P_ω^{M_i} - ω₀^{M_i}) = 0` for `n ≥ κ`. -/
theorem annihilate (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℂ) (Ms : ℕ → ℕ) (hM0 : Ms 0 = W.ord)
    (hMs : ∀ i, 1 ≤ i → W.L (W.a' - i * W.e) ∣ Ms i) {n : ℕ} (hn : W.kappa ≤ n) :
    aeval (W.Pw ℂ ω₀ ω₁) ((X - C (ω₀ + ω₁)) * ∏ i ∈ range n, fac ω₀ (Ms i)) = 0 := by
  refine LinearMap.ext fun f => ?_
  rw [map_mul, mul_apply_eq_comp]
  have hmem := W.chain_mem hL ω₀ ω₁ Ms hM0 hMs n (le_trans W.one_le_kappa hn) f
  have hle : W.a ≤ W.a - W.a' + n * W.e := by
    have h1 := (W.kappa_le_iff n).mp hn
    have h2 := W.a'_le
    omega
  rw [min_eq_left hle] at hmem
  obtain ⟨z, hz⟩ := (W.mem_Wv_a_iff _).mp hmem
  rw [hz]
  simp [W.Pw_const, Algebra.algebraMap_eq_smul_one, add_smul]

end Walk

end AffineWalk
