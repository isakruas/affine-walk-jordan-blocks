/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  The characters of `ℤ / p ^ a`, and the action of the powers of `P` on them.
-/
import AffineWalk.Val

namespace AffineWalk

namespace Walk

open Finset

variable (W : Walk)

/-- `ee z = exp(2πi z / N)`. -/
noncomputable def ee (z : ZMod W.N) : ℂ := ZMod.stdAddChar z

theorem ee_add (x y : ZMod W.N) : W.ee (x + y) = W.ee x * W.ee y :=
  AddChar.map_add_eq_mul _ x y

@[simp] theorem ee_zero : W.ee 0 = 1 := AddChar.map_zero_eq_one _

theorem ee_eq_one_iff (z : ZMod W.N) : W.ee z = 1 ↔ z = 0 := by
  constructor
  · intro h
    apply ZMod.injective_stdAddChar (N := W.N)
    rw [AddChar.map_zero_eq_one]
    exact h
  · rintro rfl
    exact W.ee_zero

theorem ee_natCast_mul (n : ℕ) (z : ZMod W.N) : W.ee ((n : ZMod W.N) * z) = W.ee z ^ n := by
  unfold ee
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

theorem ee_ne_zero (z : ZMod W.N) : W.ee z ≠ 0 := by
  intro h
  have h1 : W.ee (z + -z) = 1 := by rw [add_neg_cancel, ee_zero]
  rw [W.ee_add, h, zero_mul] at h1
  exact zero_ne_one h1

/-- The character `χ_θ(r) = exp(2πi θ r / N)`. -/
noncomputable def chi (θ : ZMod W.N) : ZMod W.N → ℂ := fun r => W.ee (θ * r)

@[simp] theorem chi_apply (θ r : ZMod W.N) : W.chi θ r = W.ee (θ * r) := rfl

theorem chi_zero : W.chi 0 = fun _ => 1 := by
  funext r
  simp

theorem chi_injective : Function.Injective W.chi := by
  intro θ θ' h
  have h1 := congrFun h 1
  simp only [chi_apply, mul_one] at h1
  apply ZMod.injective_stdAddChar (N := W.N)
  exact h1

theorem linearIndependent_chi : LinearIndependent ℂ W.chi := by
  have hinj : Function.Injective
      (fun θ : ZMod W.N => AddChar.mulShift (ZMod.stdAddChar (N := W.N)) θ) := by
    intro θ θ' h
    apply W.chi_injective
    funext r
    have := congrArg (fun ψ : AddChar (ZMod W.N) ℂ => ψ r) h
    simpa [AddChar.mulShift_apply, chi, ee] using this
  have h := (AddChar.linearIndependent (ZMod W.N) ℂ).comp _ hinj
  have heq : W.chi = (DFunLike.coe : AddChar (ZMod W.N) ℂ → ZMod W.N → ℂ) ∘
      (fun θ : ZMod W.N => AddChar.mulShift (ZMod.stdAddChar (N := W.N)) θ) := by
    funext θ r
    simp [AddChar.mulShift_apply, chi, ee]
  rw [heq]
  exact h

/-- The characters form a basis of the functions `ℤ / p ^ a → ℂ`. -/
noncomputable def chiBasis : Module.Basis (ZMod W.N) ℂ (ZMod W.N → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank W.linearIndependent_chi
    (by rw [Module.finrank_fintype_fun_eq_card])

@[simp] theorem chiBasis_apply (θ : ZMod W.N) : W.chiBasis θ = W.chi θ := by
  unfold chiBasis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

/-- `P_ω χ_{dφ} = ω₀ χ_φ + ω₁ e(φ c) χ_{mφ}`. -/
theorem Pw_chi (ω₀ ω₁ : ℂ) (φ : ZMod W.N) :
    W.Pw ℂ ω₀ ω₁ (W.chi ((W.d : ZMod W.N) * φ)) =
      ω₀ • W.chi φ + (ω₁ * W.ee (φ * W.c)) • W.chi ((W.m : ZMod W.N) * φ) := by
  funext r
  have h1 : (W.d : ZMod W.N) * φ * ((W.d : ZMod W.N)⁻¹ * r) = φ * r := by
    rw [show (W.d : ZMod W.N) * φ * ((W.d : ZMod W.N)⁻¹ * r) =
      ((W.d : ZMod W.N) * (W.d : ZMod W.N)⁻¹) * (φ * r) by ring, W.d_mul_inv, one_mul]
  have h2 : (W.d : ZMod W.N) * φ * ((W.d : ZMod W.N)⁻¹ * ((W.m : ZMod W.N) * r + W.c)) =
      φ * W.c + (W.m : ZMod W.N) * φ * r := by
    rw [show (W.d : ZMod W.N) * φ * ((W.d : ZMod W.N)⁻¹ * ((W.m : ZMod W.N) * r + W.c)) =
      ((W.d : ZMod W.N) * (W.d : ZMod W.N)⁻¹) * (φ * W.c + (W.m : ZMod W.N) * φ * r) by ring,
      W.d_mul_inv, one_mul]
  simp only [Pw_apply, chi_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, W.ee_add]
  ring

/-- The coefficient of `χ_{m^l φ}` in `P_ω^t χ_{d^t φ}`. -/
noncomputable def Cw (W : Walk) (ω₀ ω₁ : ℂ) : ℕ → ℕ → ZMod W.N → ℂ
  | 0, 0, _ => 1
  | 0, _ + 1, _ => 0
  | t + 1, 0, θ => ω₀ * Cw W ω₀ ω₁ t 0 θ
  | t + 1, l + 1, θ => ω₀ * Cw W ω₀ ω₁ t (l + 1) θ +
      ω₁ * W.ee (θ * W.c * (W.d : ZMod W.N) ^ t) * Cw W ω₀ ω₁ t l ((W.m : ZMod W.N) * θ)

theorem Cw_succ_succ (ω₀ ω₁ : ℂ) (t l : ℕ) (θ : ZMod W.N) :
    W.Cw ω₀ ω₁ (t + 1) (l + 1) θ = ω₀ * W.Cw ω₀ ω₁ t (l + 1) θ +
      ω₁ * W.ee (θ * W.c * (W.d : ZMod W.N) ^ t) * W.Cw ω₀ ω₁ t l ((W.m : ZMod W.N) * θ) := by
  rw [Cw]

theorem Cw_zero_right (ω₀ ω₁ : ℂ) (t : ℕ) (θ : ZMod W.N) : W.Cw ω₀ ω₁ t 0 θ = ω₀ ^ t := by
  induction t with
  | zero => rw [Cw, pow_zero]
  | succ t ih => rw [Cw, ih, pow_succ, mul_comm]

theorem Cw_of_lt (ω₀ ω₁ : ℂ) : ∀ (t l : ℕ) (θ : ZMod W.N), t < l → W.Cw ω₀ ω₁ t l θ = 0
  | 0, 0, _, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _, _ => by rw [Cw]
  | t + 1, 0, _, h => absurd h (Nat.not_lt_zero _)
  | t + 1, l + 1, θ, h => by
    rw [Cw, Cw_of_lt ω₀ ω₁ t (l + 1) θ (by omega), Cw_of_lt ω₀ ω₁ t l _ (by omega)]
    ring

/-- Expansion of `P_ω^t` on characters:
`P_ω^t χ_{d^t φ} = ∑_{l ≤ t} C(t, l, φ) χ_{m^l φ}`. -/
theorem Pw_pow_chi (ω₀ ω₁ : ℂ) (t : ℕ) (φ : ZMod W.N) :
    (W.Pw ℂ ω₀ ω₁ ^ t) (W.chi ((W.d : ZMod W.N) ^ t * φ)) =
      ∑ l ∈ range (t + 1), W.Cw ω₀ ω₁ t l φ • W.chi ((W.m : ZMod W.N) ^ l * φ) := by
  induction t generalizing φ with
  | zero => simp [Cw]
  | succ t ih =>
    have hd : (W.d : ZMod W.N) ^ (t + 1) * φ = (W.d : ZMod W.N) * ((W.d : ZMod W.N) ^ t * φ) := by
      ring
    have hm : (W.m : ZMod W.N) * ((W.d : ZMod W.N) ^ t * φ) =
        (W.d : ZMod W.N) ^ t * ((W.m : ZMod W.N) * φ) := by ring
    rw [pow_succ, mul_apply_eq_comp, hd, W.Pw_chi, map_add, map_smul, map_smul, hm, ih φ,
      ih ((W.m : ZMod W.N) * φ)]
    -- right-hand side
    rw [sum_range_succ' (fun l => W.Cw ω₀ ω₁ (t + 1) l φ • W.chi ((W.m : ZMod W.N) ^ l * φ))]
    simp only [Cw_succ_succ, add_smul, sum_add_distrib]
    -- left-hand side, first sum
    rw [sum_range_succ' (fun l => W.Cw ω₀ ω₁ t l φ • W.chi ((W.m : ZMod W.N) ^ l * φ))]
    have hlast : ∑ l ∈ range (t + 1),
        (ω₀ * W.Cw ω₀ ω₁ t (l + 1) φ) • W.chi ((W.m : ZMod W.N) ^ (l + 1) * φ) =
        ∑ l ∈ range t,
          (ω₀ * W.Cw ω₀ ω₁ t (l + 1) φ) • W.chi ((W.m : ZMod W.N) ^ (l + 1) * φ) := by
      rw [sum_range_succ, W.Cw_of_lt ω₀ ω₁ t (t + 1) φ (by omega), mul_zero, zero_smul, add_zero]
    rw [hlast]
    have hc : W.Cw ω₀ ω₁ (t + 1) 0 φ = ω₀ * W.Cw ω₀ ω₁ t 0 φ := by rw [Cw]
    have he : (W.d : ZMod W.N) ^ t * φ * W.c = φ * W.c * (W.d : ZMod W.N) ^ t := by ring
    rw [hc, he]
    simp only [smul_add, smul_sum, smul_smul, pow_succ, mul_assoc]
    ring_nf
