/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  The upper bound (Section 3 of the paper), on the Fourier side: periodicity of the
  coefficients, the sweep, and the level drop.
-/
import AffineWalk.Fourier
import AffineWalk.Order

namespace AffineWalk

theorem sum_range_mul (g : ℕ → ℂ) (τ : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range (τ * n), g j = ∑ i ∈ Finset.range n, ∑ σ ∈ Finset.range τ, g (τ * i + σ)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, sum_range_mul g τ n, Finset.sum_range_succ]

theorem periodic_mul {f : ℕ → ℂ} {P : ℕ} (h : ∀ t, f (t + P) = f t) :
    ∀ (n t : ℕ), f (t + P * n) = f t
  | 0, t => by simp
  | n + 1, t => by rw [Nat.mul_succ, ← add_assoc, h, periodic_mul h n t]

namespace Walk

open Finset

variable (W : Walk)

/-! ### Orders -/

theorem L_pos (b : ℕ) : 0 < W.L b := ordPow_pos W.prime W.not_dvd_d b

theorem L_dvd_L {b b' : ℕ} (h : b ≤ b') : W.L b ∣ W.L b' := ordPow_dvd_ordPow _ _ h

theorem L_dvd_iff {b : ℕ} (hb : b ≤ W.a) (n : ℕ) :
    W.L b ∣ n ↔ b ≤ W.v ((W.d : ZMod W.N) ^ n - 1) := by
  rw [W.le_v_d_pow_sub_one_iff hb, pow_dvd_pow_sub_one_iff W.d_pos]
  exact Iff.rfl

theorem one_le_w : 1 ≤ W.w :=
  (le_capVal_iff W.one_le_a).mpr ((pow_dvd_pow_sub_one_iff W.d_pos 1 _).mpr dvd_rfl)

theorem d_pow_mul_eq {M : ℕ} {θ : ZMod W.N} (h : W.L (W.a - W.v θ) ∣ M) :
    (W.d : ZMod W.N) ^ M * θ = θ := by
  have h1 := (W.L_dvd_iff (Nat.sub_le _ _) M).mp h
  have h2 : ((W.d : ZMod W.N) ^ M - 1) * θ = 0 := by
    rw [W.mul_eq_zero_iff]; omega
  linear_combination h2

theorem d_pow_ord : (W.d : ZMod W.N) ^ W.ord = 1 := pow_orderOf_eq_one _

/-- The lifting-the-exponent property used by the upper bound: `L_b = p L_{b-1}` above the
defect. It holds for odd `p`, and for `p = 2` when `d ≡ 1 (mod 4)`. -/
def LTE : Prop := ∀ b, W.w < b → b ≤ W.a → W.L b = W.p * W.L (b - 1)

/-! ### Levels -/

/-- The span of the characters `χ_θ` with `v(θ) ≥ k`; in the notation of the paper this is
`V_{a-k} ⊗ ℂ`, the functions of `r mod p^(a-k)`. -/
noncomputable def Wv (k : ℕ) : Submodule ℂ (ZMod W.N → ℂ) :=
  Submodule.span ℂ (W.chi '' {θ | k ≤ W.v θ})

theorem chi_mem_Wv {k : ℕ} {θ : ZMod W.N} (h : k ≤ W.v θ) : W.chi θ ∈ W.Wv k :=
  Submodule.subset_span ⟨θ, h, rfl⟩

theorem Wv_anti {k k' : ℕ} (h : k ≤ k') : W.Wv k' ≤ W.Wv k :=
  Submodule.span_mono (Set.image_mono fun _ hθ => le_trans h hθ)

theorem Wv_zero : W.Wv 0 = ⊤ := by
  rw [Wv, eq_top_iff, ← W.chiBasis.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨θ, rfl⟩
  exact ⟨θ, Nat.zero_le _, (W.chiBasis_apply θ).symm⟩

theorem map_Wv {k k' : ℕ} (T : Module.End ℂ (ZMod W.N → ℂ))
    (h : ∀ θ, k ≤ W.v θ → T (W.chi θ) ∈ W.Wv k') {f : ZMod W.N → ℂ} (hf : f ∈ W.Wv k) :
    T f ∈ W.Wv k' := by
  have hle : W.Wv k ≤ (W.Wv k').comap T :=
    Submodule.span_le.mpr (by rintro _ ⟨θ, hθ, rfl⟩; exact h θ hθ)
  exact hle hf

theorem mem_Wv_a_iff (f : ZMod W.N → ℂ) : f ∈ W.Wv W.a ↔ ∃ z : ℂ, f = fun _ => z := by
  have hset : W.chi '' {θ | W.a ≤ W.v θ} = {W.chi 0} := by
    ext g
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have : θ = 0 := (W.v_eq_a_iff θ).mp (le_antisymm (W.v_le θ) hθ)
      rw [this]; rfl
    · rintro rfl
      exact ⟨0, by simp [W.v_zero], rfl⟩
  rw [Wv, hset, Submodule.mem_span_singleton, W.chi_zero]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, by funext r; simp⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, by funext r; simp⟩

/-! ### The unweighted coefficients -/

theorem Cw_eq (ω₀ ω₁ : ℂ) : ∀ (t l : ℕ) (θ : ZMod W.N),
    W.Cw ω₀ ω₁ t l θ = ω₀ ^ (t - l) * ω₁ ^ l * W.Cw 1 1 t l θ
  | t, 0, θ => by rw [W.Cw_zero_right, W.Cw_zero_right]; simp
  | 0, l + 1, θ => by simp [Cw]
  | t + 1, l + 1, θ => by
    rw [W.Cw_succ_succ, W.Cw_succ_succ, Cw_eq ω₀ ω₁ t (l + 1) θ, Cw_eq ω₀ ω₁ t l _,
      Nat.add_sub_add_right]
    rcases Nat.lt_or_ge t (l + 1) with h | h
    · rw [W.Cw_of_lt 1 1 t (l + 1) θ h]
      ring
    · have h1 : t - l = (t - (l + 1)) + 1 := by omega
      rw [h1, pow_succ]
      ring

theorem Cu_succ (t l : ℕ) (θ : ZMod W.N) :
    W.Cw 1 1 (t + 1) (l + 1) θ = W.Cw 1 1 t (l + 1) θ +
      W.ee (θ * W.c * (W.d : ZMod W.N) ^ t) * W.Cw 1 1 t l ((W.m : ZMod W.N) * θ) := by
  rw [W.Cw_succ_succ, one_mul, one_mul]

theorem Cu_add (t l : ℕ) (θ : ZMod W.N) (n : ℕ) :
    W.Cw 1 1 (t + n) (l + 1) θ = W.Cw 1 1 t (l + 1) θ +
      ∑ j ∈ range n, W.ee (θ * W.c * (W.d : ZMod W.N) ^ (t + j)) *
        W.Cw 1 1 (t + j) l ((W.m : ZMod W.N) * θ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, W.Cu_succ, ih, sum_range_succ]; ring

/-! ### The sweep (Lemma 3.1) -/

theorem sweep (z : ZMod W.N) (τ : ℕ)
    (h0 : W.v z + W.v ((W.d : ZMod W.N) ^ τ - 1) < W.a)
    (h1 : W.a ≤ W.v z + W.v ((W.d : ZMod W.N) ^ τ - 1) + 1)
    (h2 : W.a ≤ W.v z + 2 * W.v ((W.d : ZMod W.N) ^ τ - 1)) :
    ∑ i ∈ range W.p, W.ee (z * (W.d : ZMod W.N) ^ (τ * i)) = 0 := by
  set x := (W.d : ZMod W.N) ^ τ - 1 with hx
  have hzxx : z * x * x = 0 := by
    rw [W.mul_eq_zero_iff, W.v_mul]; omega
  have hzx : z * x ≠ 0 := by
    rw [Ne, W.mul_eq_zero_iff]; omega
  have hpzx : (W.p : ZMod W.N) * (z * x) = 0 := by
    rw [W.mul_eq_zero_iff, W.v_mul, W.v_p]; omega
  have hd : (W.d : ZMod W.N) ^ τ = 1 + x := by rw [hx]; ring
  have hpow : ∀ i : ℕ, z * (W.d : ZMod W.N) ^ (τ * i) = z + (i : ZMod W.N) * (z * x) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, hd]
      push_cast
      linear_combination (i : ZMod W.N) * hzxx
  have hterm : ∀ i ∈ range W.p,
      W.ee (z * (W.d : ZMod W.N) ^ (τ * i)) = W.ee z * W.ee (z * x) ^ i := by
    intro i _
    rw [hpow, W.ee_add, W.ee_natCast_mul]
  rw [sum_congr rfl hterm, ← mul_sum]
  have hζ1 : W.ee (z * x) ≠ 1 := fun h => hzx ((W.ee_eq_one_iff _).mp h)
  have hζp : W.ee (z * x) ^ W.p = 1 := by rw [← W.ee_natCast_mul, hpzx, W.ee_zero]
  have hgeo := mul_geom_sum (W.ee (z * x)) W.p
  rw [hζp, sub_self] at hgeo
  rw [(mul_eq_zero.mp hgeo).resolve_left (sub_ne_zero.mpr hζ1), mul_zero]

/-! ### Periodicity (Lemma 3.2) -/

theorem Cu_periodic_step (hL : W.LTE) (l : ℕ) (θ : ZMod W.N)
    (h : W.w + 1 + W.v θ + W.s ≤ W.a)
    (hin : ∀ t i, W.Cw 1 1 (t + W.L (W.a - (W.v θ + W.s) - 1) * i) l ((W.m : ZMod W.N) * θ) =
      W.Cw 1 1 t l ((W.m : ZMod W.N) * θ)) (t : ℕ) :
    W.Cw 1 1 (t + W.L (W.a - (W.v θ + W.s))) (l + 1) θ = W.Cw 1 1 t (l + 1) θ := by
  have hw := W.one_le_w
  have hb1 : W.w < W.a - (W.v θ + W.s) := by omega
  have hLb : W.L (W.a - (W.v θ + W.s)) = W.L (W.a - (W.v θ + W.s) - 1) * W.p := by
    rw [hL _ hb1 (Nat.sub_le _ _), mul_comm]
  have hτ := W.L_pos (W.a - (W.v θ + W.s) - 1)
  -- the valuation of `d ^ τ - 1` is exactly `b - 1`
  have hx_lo : W.a - (W.v θ + W.s) - 1 ≤
      W.v ((W.d : ZMod W.N) ^ W.L (W.a - (W.v θ + W.s) - 1) - 1) :=
    (W.L_dvd_iff (by omega) _).mp dvd_rfl
  have hx_hi : ¬ W.a - (W.v θ + W.s) ≤
      W.v ((W.d : ZMod W.N) ^ W.L (W.a - (W.v θ + W.s) - 1) - 1) := by
    intro hle
    have hdvd := (W.L_dvd_iff (Nat.sub_le _ _) _).mpr hle
    rw [hLb] at hdvd
    have h1 := Nat.le_of_dvd hτ hdvd
    have h2 := Nat.mul_le_mul_left (W.L (W.a - (W.v θ + W.s) - 1)) W.prime.two_le
    omega
  rw [hLb, W.Cu_add, sum_range_mul, sum_comm]
  have hzero : ∀ σ ∈ range (W.L (W.a - (W.v θ + W.s) - 1)), ∑ i ∈ range W.p,
      W.ee (θ * W.c * (W.d : ZMod W.N) ^ (t + (W.L (W.a - (W.v θ + W.s) - 1) * i + σ))) *
        W.Cw 1 1 (t + (W.L (W.a - (W.v θ + W.s) - 1) * i + σ)) l ((W.m : ZMod W.N) * θ) = 0 := by
    intro σ _
    have hterm : ∀ i ∈ range W.p,
        W.ee (θ * W.c * (W.d : ZMod W.N) ^ (t + (W.L (W.a - (W.v θ + W.s) - 1) * i + σ))) *
          W.Cw 1 1 (t + (W.L (W.a - (W.v θ + W.s) - 1) * i + σ)) l ((W.m : ZMod W.N) * θ) =
        W.Cw 1 1 (t + σ) l ((W.m : ZMod W.N) * θ) *
          W.ee (θ * W.c * (W.d : ZMod W.N) ^ (t + σ) *
            (W.d : ZMod W.N) ^ (W.L (W.a - (W.v θ + W.s) - 1) * i)) := by
      intro i _
      have e1 : t + (W.L (W.a - (W.v θ + W.s) - 1) * i + σ) =
          (t + σ) + W.L (W.a - (W.v θ + W.s) - 1) * i := by ring
      rw [e1, hin, pow_add, mul_comm, mul_assoc (θ * (W.c : ZMod W.N))]
    rw [sum_congr rfl hterm, ← mul_sum]
    have hvz : W.v (θ * W.c * (W.d : ZMod W.N) ^ (t + σ)) = W.v θ + W.s := by
      rw [W.v_mul, W.v_mul, W.v_c, W.v_of_isUnit (W.isUnit_d_pow _)]
      omega
    rw [W.sweep _ _ (by rw [hvz]; omega) (by rw [hvz]; omega) (by rw [hvz]; omega), mul_zero]
  rw [sum_eq_zero hzero, add_zero]

theorem Cu_periodic (hL : W.LTE) : ∀ (l : ℕ) (θ : ZMod W.N),
    W.w + 1 + l * W.e + W.v θ + W.s ≤ W.a →
    ∀ t, W.Cw 1 1 (t + W.L (W.a - (W.v θ + W.s))) (l + 1) θ = W.Cw 1 1 t (l + 1) θ
  | 0, θ, h, t =>
    W.Cu_periodic_step hL 0 θ (by omega)
      (fun t i => by rw [W.Cw_zero_right, W.Cw_zero_right, one_pow, one_pow]) t
  | l + 1, θ, h, t => by
    have he := W.one_le_e
    rw [Nat.succ_mul] at h
    have hv : W.v ((W.m : ZMod W.N) * θ) = W.e + W.v θ := by
      rw [W.v_mul, W.v_m]; omega
    apply W.Cu_periodic_step hL (l + 1) θ (by omega)
    intro t i
    have hdvd : W.L (W.a - (W.v ((W.m : ZMod W.N) * θ) + W.s)) ∣
        W.L (W.a - (W.v θ + W.s) - 1) := W.L_dvd_L (by rw [hv]; omega)
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, mul_assoc]
    exact periodic_mul (f := fun t => W.Cw 1 1 t (l + 1) ((W.m : ZMod W.N) * θ))
      (fun t => Cu_periodic hL l ((W.m : ZMod W.N) * θ) (by rw [hv]; omega) t) (q * i) t

theorem Cw_eq_zero (hL : W.LTE) (ω₀ ω₁ : ℂ) (l : ℕ) (θ : ZMod W.N)
    (h : W.w + 1 + l * W.e + W.v θ + W.s ≤ W.a) {M : ℕ}
    (hM : W.L (W.a - (W.v θ + W.s)) ∣ M) : W.Cw ω₀ ω₁ M (l + 1) θ = 0 := by
  obtain ⟨q, rfl⟩ := hM
  have hper := periodic_mul (f := fun t => W.Cw 1 1 t (l + 1) θ) (W.Cu_periodic hL l θ h) q 0
  rw [zero_add] at hper
  rw [W.Cw_eq, hper]
  simp [Cw]

/-! ### The operators `P_ω^M - ω₀^M` -/

/-- `T_M = P_ω^M - ω₀^M`. For `M = L` this is the operator `D` of the paper. -/
noncomputable def Tw (ω₀ ω₁ : ℂ) (M : ℕ) : Module.End ℂ (ZMod W.N → ℂ) :=
  W.Pw ℂ ω₀ ω₁ ^ M - ω₀ ^ M • 1

theorem Tw_chi (ω₀ ω₁ : ℂ) {M : ℕ} {θ : ZMod W.N} (h : (W.d : ZMod W.N) ^ M * θ = θ) :
    W.Tw ω₀ ω₁ M (W.chi θ) =
      ∑ l ∈ range M, W.Cw ω₀ ω₁ M (l + 1) θ • W.chi ((W.m : ZMod W.N) ^ (l + 1) * θ) := by
  have hexp := W.Pw_pow_chi ω₀ ω₁ M θ
  rw [h, sum_range_succ', W.Cw_zero_right, pow_zero, one_mul] at hexp
  simp only [Tw, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  rw [hexp, add_sub_cancel_right]

theorem Tw_chi_mem (ω₀ ω₁ : ℂ) {M : ℕ} {θ : ZMod W.N} (h : (W.d : ZMod W.N) ^ M * θ = θ) :
    W.Tw ω₀ ω₁ M (W.chi θ) ∈ W.Wv (min W.a (W.v θ + W.e)) := by
  rw [W.Tw_chi ω₀ ω₁ h]
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (W.chi_mem_Wv ?_)
  rw [W.v_m_pow_mul, Nat.succ_mul]
  omega

/-- Level drop (Theorem 3.3) on a character. -/
theorem D_chi_mem (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℂ) (θ : ZMod W.N) :
    W.Tw ω₀ ω₁ W.ord (W.chi θ) ∈
      W.Wv (min W.a (max (W.v θ) (W.a - W.a') + W.e)) := by
  have hd : (W.d : ZMod W.N) ^ W.ord * θ = θ := by rw [W.d_pow_ord, one_mul]
  rw [W.Tw_chi ω₀ ω₁ hd]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hcase : max (W.v θ) (W.a - W.a') + W.e ≤ (l + 1) * W.e + W.v θ
  · refine Submodule.smul_mem _ _ (W.chi_mem_Wv ?_)
    rw [W.v_m_pow_mul]
    omega
  · have h0 : W.Cw ω₀ ω₁ W.ord (l + 1) θ = 0 := by
      unfold a' at hcase
      rw [Nat.succ_mul] at hcase
      rcases hL with hL | hs
      · exact W.Cw_eq_zero hL ω₀ ω₁ l θ (by omega) (W.L_dvd_L (Nat.sub_le _ _))
      · exfalso
        omega
    rw [h0, zero_smul]
    exact Submodule.zero_mem _

end Walk

end AffineWalk
