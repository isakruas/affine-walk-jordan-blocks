/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  Definitions: the parameters `(p, a, d, m, c)`, the invariants `e`, `s`, `w`, `L_b`, `κ`, and
  the operator `P` of the paper.
-/
import Mathlib

namespace AffineWalk

/-- `min(v_p(x), a)`, with the convention `v_p(0) = ∞`: the largest `j ≤ a` with `p ^ j ∣ x`. -/
def capVal (p a x : ℕ) : ℕ := Nat.findGreatest (fun j => p ^ j ∣ x) a

/-- `L_b = ord_{p^b}(d)`, the multiplicative order of `d` modulo `p ^ b`. -/
noncomputable def ordPow (p d b : ℕ) : ℕ := orderOf (d : ZMod (p ^ b))

/-- The parameters of the walk, with the standing assumptions of the paper:
`p` is prime, `a ≥ 1`, `p ∤ d` and `p ∣ m`. -/
structure Walk where
  /-- the prime -/
  p : ℕ
  /-- the exponent: the walk lives on `ℤ / p ^ a` -/
  a : ℕ
  /-- the divisor (a unit modulo `p`) -/
  d : ℕ
  /-- the multiplier of the contracting branch -/
  m : ℕ
  /-- the shift of the contracting branch -/
  c : ℕ
  prime : p.Prime
  one_le_a : 1 ≤ a
  not_dvd_d : ¬ p ∣ d
  dvd_m : p ∣ m

namespace Walk

variable (W : Walk)

/-- The modulus `N = p ^ a`. -/
abbrev N : ℕ := W.p ^ W.a

/-- `e = min(v_p(m), a)`. -/
def e : ℕ := capVal W.p W.a W.m

/-- `s = min(v_p(c), a)`. -/
def s : ℕ := capVal W.p W.a W.c

/-- `L_b = ord_{p^b}(d)`. -/
noncomputable def L (b : ℕ) : ℕ := ordPow W.p W.d b

/-- `L = L_a = ord_{p^a}(d)`. -/
noncomputable def ord : ℕ := W.L W.a

/-- `min(w, a)`, where `w = v_p(d ^ L_1 - 1)` is the lifting-the-exponent defect of the paper
(`w = ∞` if `d ^ L_1 = 1`). Only `min(w, a)` enters the results. -/
noncomputable def w : ℕ := capVal W.p W.a (W.d ^ W.L 1 - 1)

/-- `a' = min(a, w + s)`. -/
noncomputable def a' : ℕ := min W.a (W.w + W.s)

/-- The index `κ = ⌈min(a, w + s) / e⌉`. -/
noncomputable def kappa : ℕ := (W.a' + W.e - 1) / W.e

instance : Fact W.p.Prime := ⟨W.prime⟩

instance : NeZero W.N := ⟨pow_ne_zero _ W.prime.ne_zero⟩

/-- The weighted operator
`(P_ω f)(r) = ω₀ f(d⁻¹ r) + ω₁ f(d⁻¹ (m r + c))` on functions `ℤ / p ^ a → R`. -/
def Pw (R : Type*) [CommRing R] (ω₀ ω₁ : R) : Module.End R (ZMod W.N → R) where
  toFun f r := ω₀ * f ((W.d : ZMod W.N)⁻¹ * r) +
    ω₁ * f ((W.d : ZMod W.N)⁻¹ * ((W.m : ZMod W.N) * r + (W.c : ZMod W.N)))
  map_add' f g := by
    funext r
    simp only [Pi.add_apply]
    ring
  map_smul' k f := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem Pw_apply (R : Type*) [CommRing R] (ω₀ ω₁ : R) (f : ZMod W.N → R) (r : ZMod W.N) :
    W.Pw R ω₀ ω₁ f r = ω₀ * f ((W.d : ZMod W.N)⁻¹ * r) +
      ω₁ * f ((W.d : ZMod W.N)⁻¹ * ((W.m : ZMod W.N) * r + (W.c : ZMod W.N))) := rfl

/-- The operator `(P f)(r) = f(d⁻¹ r) + f(d⁻¹ (m r + c))` of the paper (`P = 2 Q`, where `Q` is
the transition matrix of the walk). -/
def P (R : Type*) [CommRing R] : Module.End R (ZMod W.N → R) := W.Pw R 1 1

end Walk

end AffineWalk
