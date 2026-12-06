/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  Several contracting branches (Section 6 of the paper): the level drop `D(V_h) ⊆ V_{ν*(h)}`
  under the shift condition (S), and the annihilation `(P - W) D^{k*} = 0` (Proposition 6.1),
  over `ℂ` (Fourier side) and over every commutative ring with arbitrary weights (universal
  ring); the weak bound `D(V_h) ⊆ V_{ν°(h)}` without (S); the specialization to one
  branch; Example 6.2 and the counterexamples showing that (S) cannot be dropped.
-/
import AffineWalk.Upper
import AffineWalk.Spaces
import AffineWalk.Lifting
import AffineWalk.Rings

namespace AffineWalk

open Finset

/-- A sum over the words `u ∈ {0, …, q-1}^l` of length `l ≤ n`, organised by the first letter:
`wordSum n F = F [] + ∑ i, wordSum (n - 1) (fun u => F (i :: u))`. -/
def wordSum {q : ℕ} {M : Type*} [AddCommMonoid M] : ℕ → (List (Fin q) → M) → M
  | 0, F => F []
  | n + 1, F => F [] + ∑ i, wordSum n (fun u => F (i :: u))

theorem wordSum_succ {q : ℕ} {M : Type*} [AddCommMonoid M] (n : ℕ) (F : List (Fin q) → M) :
    wordSum (n + 1) F = F [] + ∑ i, wordSum n (fun u => F (i :: u)) := rfl

theorem wordSum_add {q : ℕ} {M : Type*} [AddCommMonoid M] :
    ∀ (n : ℕ) (F G : List (Fin q) → M), wordSum n (F + G) = wordSum n F + wordSum n G
  | 0, _, _ => rfl
  | n + 1, F, G => by
    rw [wordSum_succ, wordSum_succ, wordSum_succ]
    have h : ∀ i, wordSum n (fun u => (F + G) (i :: u)) =
        wordSum n (fun u => F (i :: u)) + wordSum n (fun u => G (i :: u)) :=
      fun i => wordSum_add n (fun u => F (i :: u)) (fun u => G (i :: u))
    rw [sum_congr rfl fun i _ => h i, sum_add_distrib, Pi.add_apply]
    abel

theorem wordSum_smul {q : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M] (z : ℂ) :
    ∀ (n : ℕ) (F : List (Fin q) → M), wordSum n (z • F) = z • wordSum n F
  | 0, _ => rfl
  | n + 1, F => by
    rw [wordSum_succ, wordSum_succ, smul_add, smul_sum, Pi.smul_apply]
    congr 1
    exact sum_congr rfl fun i _ => wordSum_smul z n (fun u => F (i :: u))

theorem wordSum_eq_nil {q : ℕ} {M : Type*} [AddCommMonoid M] :
    ∀ (n : ℕ) (F : List (Fin q) → M), (∀ i u, F (i :: u) = 0) → wordSum n F = F []
  | 0, _, _ => rfl
  | n + 1, F, h => by
    rw [wordSum_succ]
    have h0 : ∀ i, wordSum n (fun u => F (i :: u)) = 0 := by
      intro i
      rw [wordSum_eq_nil n _ (fun j u => h i (j :: u)), h i []]
    simp [h0]

theorem wordSum_mem {q : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M] (S : Submodule ℂ M) :
    ∀ (n : ℕ) (F : List (Fin q) → M), (∀ u, F u ∈ S) → wordSum n F ∈ S
  | 0, _, h => h []
  | n + 1, F, h => by
    rw [wordSum_succ]
    exact S.add_mem (h []) (S.sum_mem fun i _ => wordSum_mem S n _ fun u => h (i :: u))

/-- Several contracting branches `x ↦ (m_i x + c_i) / d`, `i < q`, on top of the walk `W`
(of which only `p`, `a`, `d` are used; the fields `W.m`, `W.c` play no role). -/
structure Branches (W : Walk) where
  /-- the number of contracting branches -/
  q : ℕ
  /-- the multipliers -/
  m : Fin q → ℕ
  /-- the shifts -/
  c : Fin q → ℕ
  dvd_m : ∀ i, W.p ∣ m i

namespace Branches

variable {W : Walk} (B : Branches W)

/-- `e_i = min(v_p(m_i), a)`. -/
def e (i : Fin B.q) : ℕ := capVal W.p W.a (B.m i)

/-- `s_i = min(v_p(c_i), a)`. -/
def s (i : Fin B.q) : ℕ := capVal W.p W.a (B.c i)

/-- The shift condition `(S)`: `s_i < e_i + s_{i'}` for all `i, i'`. -/
def CondS : Prop := ∀ i i', B.s i < B.e i + B.s i'

/-- The weighted operator
`(P f)(r) = ω₀ f(d⁻¹ r) + ∑_i ω_i f(d⁻¹ (m_i r + c_i))` on functions `ℤ / p ^ a → R`. -/
def Pm (R : Type*) [CommRing R] (ω₀ : R) (ω : Fin B.q → R) :
    Module.End R (ZMod W.N → R) where
  toFun f r := ω₀ * f ((W.d : ZMod W.N)⁻¹ * r) +
    ∑ i, ω i * f ((W.d : ZMod W.N)⁻¹ * ((B.m i : ZMod W.N) * r + (B.c i : ZMod W.N)))
  map_add' f g := by
    funext r
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' k f := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring

@[simp]
theorem Pm_apply (R : Type*) [CommRing R] (ω₀ : R) (ω : Fin B.q → R) (f : ZMod W.N → R)
    (r : ZMod W.N) : B.Pm R ω₀ ω f r = ω₀ * f ((W.d : ZMod W.N)⁻¹ * r) +
      ∑ i, ω i * f ((W.d : ZMod W.N)⁻¹ * ((B.m i : ZMod W.N) * r + (B.c i : ZMod W.N))) := rfl

/-- The total weight `W = ω₀ + ∑_i ω_i`. -/
def Wt {R : Type*} [CommRing R] (ω₀ : R) (ω : Fin B.q → R) : R := ω₀ + ∑ i, ω i

/-- `D = P^L - ω₀^L`. -/
noncomputable def Dm (ω₀ : ℂ) (ω : Fin B.q → ℂ) : Module.End ℂ (ZMod W.N → ℂ) :=
  B.Pm ℂ ω₀ ω ^ W.ord - ω₀ ^ W.ord • 1

/-! ### Valuations -/

theorem v_m (i : Fin B.q) : W.v (B.m i : ZMod W.N) = B.e i := W.v_natCast _

theorem v_c (i : Fin B.q) : W.v (B.c i : ZMod W.N) = B.s i := W.v_natCast _

theorem one_le_e (i : Fin B.q) : 1 ≤ B.e i :=
  (le_capVal_iff W.one_le_a).mpr (by rw [pow_one]; exact B.dvd_m i)

/-- The multiplier `∏ m_i` of a word. -/
def mw (u : List (Fin B.q)) : ZMod W.N := (u.map fun i => (B.m i : ZMod W.N)).prod

@[simp] theorem mw_nil : B.mw [] = 1 := rfl

theorem mw_cons (i : Fin B.q) (u : List (Fin B.q)) :
    B.mw (i :: u) = (B.m i : ZMod W.N) * B.mw u := by
  simp [mw]

/-- `∑ e_i` over the letters of a word. -/
def esum (u : List (Fin B.q)) : ℕ := (u.map B.e).sum

theorem esum_cons (i : Fin B.q) (u : List (Fin B.q)) : B.esum (i :: u) = B.e i + B.esum u := by
  simp [esum]

theorem v_mw_mul : ∀ (u : List (Fin B.q)) (θ : ZMod W.N),
    W.v (B.mw u * θ) = min W.a (B.esum u + W.v θ)
  | [], θ => by simp [esum, min_eq_right (W.v_le θ)]
  | i :: u, θ => by
    rw [B.mw_cons, mul_assoc, W.v_mul, B.v_m, v_mw_mul u θ, B.esum_cons]
    omega

/-! ### Characters -/

/-- `P χ_{dφ} = ω₀ χ_φ + ∑_i ω_i e(φ c_i) χ_{m_i φ}`. -/
theorem Pm_chi (ω₀ : ℂ) (ω : Fin B.q → ℂ) (φ : ZMod W.N) :
    B.Pm ℂ ω₀ ω (W.chi ((W.d : ZMod W.N) * φ)) =
      ω₀ • W.chi φ + ∑ i, (ω i * W.ee (φ * B.c i)) • W.chi ((B.m i : ZMod W.N) * φ) := by
  funext r
  have h1 : (W.d : ZMod W.N) * φ * ((W.d : ZMod W.N)⁻¹ * r) = φ * r := by
    rw [show (W.d : ZMod W.N) * φ * ((W.d : ZMod W.N)⁻¹ * r) =
      ((W.d : ZMod W.N) * (W.d : ZMod W.N)⁻¹) * (φ * r) by ring, W.d_mul_inv, one_mul]
  have h2 : ∀ i, (W.d : ZMod W.N) * φ *
      ((W.d : ZMod W.N)⁻¹ * ((B.m i : ZMod W.N) * r + B.c i)) =
      φ * B.c i + (B.m i : ZMod W.N) * φ * r := by
    intro i
    rw [show (W.d : ZMod W.N) * φ * ((W.d : ZMod W.N)⁻¹ * ((B.m i : ZMod W.N) * r + B.c i)) =
      ((W.d : ZMod W.N) * (W.d : ZMod W.N)⁻¹) * (φ * B.c i + (B.m i : ZMod W.N) * φ * r) by
        ring, W.d_mul_inv, one_mul]
  simp only [Pm_apply, Walk.chi_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2,
    W.ee_add, Finset.sum_apply]
  congr 1
  exact sum_congr rfl fun i _ => by ring


/-! ### Coefficients of words -/

/-- The coefficient of the word `u` in `P^t χ_{d^t θ}`; the head of `u` is the letter applied
first (the deepest one). -/
noncomputable def Cm (ω₀ : ℂ) (ω : Fin B.q → ℂ) : ℕ → List (Fin B.q) → ZMod W.N → ℂ
  | 0, [], _ => 1
  | 0, _ :: _, _ => 0
  | t + 1, [], θ => ω₀ * Cm ω₀ ω t [] θ
  | t + 1, i :: u, θ => ω₀ * Cm ω₀ ω t (i :: u) θ +
      ω i * W.ee (θ * B.c i * (W.d : ZMod W.N) ^ t) * Cm ω₀ ω t u ((B.m i : ZMod W.N) * θ)

theorem Cm_succ_cons (ω₀ : ℂ) (ω : Fin B.q → ℂ) (t : ℕ) (i : Fin B.q) (u : List (Fin B.q))
    (θ : ZMod W.N) : B.Cm ω₀ ω (t + 1) (i :: u) θ = ω₀ * B.Cm ω₀ ω t (i :: u) θ +
      ω i * W.ee (θ * B.c i * (W.d : ZMod W.N) ^ t) * B.Cm ω₀ ω t u ((B.m i : ZMod W.N) * θ) := by
  rw [Cm]

theorem Cm_nil (ω₀ : ℂ) (ω : Fin B.q → ℂ) (t : ℕ) (θ : ZMod W.N) :
    B.Cm ω₀ ω t [] θ = ω₀ ^ t := by
  induction t with
  | zero => rw [Cm, pow_zero]
  | succ t ih => rw [Cm, ih, pow_succ, mul_comm]

theorem Cm_of_lt (ω₀ : ℂ) (ω : Fin B.q → ℂ) :
    ∀ (t : ℕ) (u : List (Fin B.q)) (θ : ZMod W.N), t < u.length → B.Cm ω₀ ω t u θ = 0
  | 0, [], _, h => absurd h (lt_irrefl 0)
  | 0, _ :: _, _, _ => by rw [Cm]
  | t + 1, [], _, h => absurd h (Nat.not_lt_zero _)
  | t + 1, i :: u, θ, h => by
    rw [Cm, Cm_of_lt ω₀ ω t (i :: u) θ (by simp at h ⊢; omega),
      Cm_of_lt ω₀ ω t u _ (by simp at h; omega)]
    ring

/-- Expansion of `P^t` on characters over words:
`P^t χ_{d^t φ} = ∑_u C(t, u, φ) χ_{m_u φ}` (words of length at most `T`, for any `T ≥ t`). -/
theorem Pm_pow_chi (ω₀ : ℂ) (ω : Fin B.q → ℂ) : ∀ (t T : ℕ), t ≤ T → ∀ φ : ZMod W.N,
    (B.Pm ℂ ω₀ ω ^ t) (W.chi ((W.d : ZMod W.N) ^ t * φ)) =
      wordSum T (fun u => B.Cm ω₀ ω t u φ • W.chi (B.mw u * φ))
  | 0, T, _, φ => by
    rw [wordSum_eq_nil T _ (fun i u => by rw [Cm, zero_smul])]
    simp [Cm]
  | t + 1, T + 1, h, φ => by
    have hd : (W.d : ZMod W.N) ^ (t + 1) * φ =
        (W.d : ZMod W.N) * ((W.d : ZMod W.N) ^ t * φ) := by ring
    have hm : ∀ i, (B.m i : ZMod W.N) * ((W.d : ZMod W.N) ^ t * φ) =
        (W.d : ZMod W.N) ^ t * ((B.m i : ZMod W.N) * φ) := fun i => by ring
    rw [pow_succ, mul_apply_eq_comp, hd, B.Pm_chi, map_add, map_smul, map_sum]
    simp only [map_smul, hm]
    rw [Pm_pow_chi ω₀ ω t (T + 1) (by omega) φ]
    simp only [fun i => Pm_pow_chi ω₀ ω t T (by omega) ((B.m i : ZMod W.N) * φ)]
    rw [wordSum_succ, wordSum_succ]
    have hcons : ∀ i, (fun u => B.Cm ω₀ ω (t + 1) (i :: u) φ • W.chi (B.mw (i :: u) * φ)) =
        ω₀ • (fun u => B.Cm ω₀ ω t (i :: u) φ • W.chi (B.mw (i :: u) * φ)) +
        (ω i * W.ee ((W.d : ZMod W.N) ^ t * φ * B.c i)) •
          (fun u => B.Cm ω₀ ω t u ((B.m i : ZMod W.N) * φ) •
            W.chi (B.mw u * ((B.m i : ZMod W.N) * φ))) := by
      intro i
      funext u
      have he : (W.d : ZMod W.N) ^ t * φ * B.c i = φ * B.c i * (W.d : ZMod W.N) ^ t := by ring
      have hmw : B.mw u * ((B.m i : ZMod W.N) * φ) = B.mw (i :: u) * φ := by
        rw [B.mw_cons]; ring
      simp only [Pi.add_apply, Pi.smul_apply, smul_smul, B.Cm_succ_cons, he, hmw, add_smul]
    rw [sum_congr rfl fun i _ => congrArg (wordSum T) (hcons i)]
    simp only [wordSum_add, wordSum_smul, smul_add, smul_sum, sum_add_distrib,
      B.Cm_nil, smul_smul, pow_succ]
    rw [mul_comm ω₀ (ω₀ ^ t), add_assoc]

/-! ### Unweighted coefficients and periodicity -/


theorem Cm_eq (ω₀ : ℂ) (ω : Fin B.q → ℂ) : ∀ (t : ℕ) (u : List (Fin B.q)) (θ : ZMod W.N),
    B.Cm ω₀ ω t u θ = ω₀ ^ (t - u.length) * (u.map ω).prod * B.Cm 1 1 t u θ
  | t, [], θ => by simp [B.Cm_nil]
  | 0, i :: u, θ => by simp [Cm]
  | t + 1, i :: u, θ => by
    rw [B.Cm_succ_cons, B.Cm_succ_cons, Cm_eq ω₀ ω t (i :: u) θ, Cm_eq ω₀ ω t u _]
    simp only [List.length_cons, List.map_cons, List.prod_cons, Nat.add_sub_add_right,
      Pi.one_apply]
    rcases Nat.lt_or_ge t (u.length + 1) with h | h
    · rw [B.Cm_of_lt 1 1 t (i :: u) θ (by simpa using h)]
      ring
    · have h1 : t - u.length = (t - (u.length + 1)) + 1 := by omega
      rw [h1, pow_succ]
      ring

theorem Cu_succ (t : ℕ) (i : Fin B.q) (u : List (Fin B.q)) (θ : ZMod W.N) :
    B.Cm 1 1 (t + 1) (i :: u) θ = B.Cm 1 1 t (i :: u) θ +
      W.ee (θ * B.c i * (W.d : ZMod W.N) ^ t) * B.Cm 1 1 t u ((B.m i : ZMod W.N) * θ) := by
  rw [B.Cm_succ_cons, Pi.one_apply, one_mul, one_mul]

theorem Cu_add (t : ℕ) (i : Fin B.q) (u : List (Fin B.q)) (θ : ZMod W.N) (n : ℕ) :
    B.Cm 1 1 (t + n) (i :: u) θ = B.Cm 1 1 t (i :: u) θ +
      ∑ j ∈ range n, W.ee (θ * B.c i * (W.d : ZMod W.N) ^ (t + j)) *
        B.Cm 1 1 (t + j) u ((B.m i : ZMod W.N) * θ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, B.Cu_succ, ih, sum_range_succ]; ring

/-- The periodicity step (Lemma 3.2 for the branch `i`): if the word `u` has period
`L_{b-1}` at `m_i θ`, where `b = a - v(θ) - s_i ≥ w + 1` is the depth of the letter `i`, then
`i :: u` has period `L_b` at `θ`. -/
theorem Cu_periodic_step (hL : W.LTE) (i : Fin B.q) (u : List (Fin B.q)) (θ : ZMod W.N)
    (h : W.w + 1 + W.v θ + B.s i ≤ W.a)
    (hin : ∀ t j, B.Cm 1 1 (t + W.L (W.a - (W.v θ + B.s i) - 1) * j) u ((B.m i : ZMod W.N) * θ) =
      B.Cm 1 1 t u ((B.m i : ZMod W.N) * θ)) (t : ℕ) :
    B.Cm 1 1 (t + W.L (W.a - (W.v θ + B.s i))) (i :: u) θ = B.Cm 1 1 t (i :: u) θ := by
  have hw := W.one_le_w
  set b := W.a - (W.v θ + B.s i) with hb
  have hb1 : W.w < b := by omega
  have hLb : W.L b = W.L (b - 1) * W.p := by
    rw [hL _ hb1 (Nat.sub_le _ _), mul_comm]
  have hτ := W.L_pos (b - 1)
  have hx_lo : b - 1 ≤ W.v ((W.d : ZMod W.N) ^ W.L (b - 1) - 1) :=
    (W.L_dvd_iff (by omega) _).mp dvd_rfl
  have hx_hi : ¬ b ≤ W.v ((W.d : ZMod W.N) ^ W.L (b - 1) - 1) := by
    intro hle
    have hdvd := (W.L_dvd_iff (Nat.sub_le _ _) _).mpr hle
    rw [hLb] at hdvd
    have h1 := Nat.le_of_dvd hτ hdvd
    have h2 := Nat.mul_le_mul_left (W.L (b - 1)) W.prime.two_le
    omega
  rw [hLb, B.Cu_add, sum_range_mul, sum_comm]
  have hzero : ∀ σ ∈ range (W.L (b - 1)), ∑ j ∈ range W.p,
      W.ee (θ * B.c i * (W.d : ZMod W.N) ^ (t + (W.L (b - 1) * j + σ))) *
        B.Cm 1 1 (t + (W.L (b - 1) * j + σ)) u ((B.m i : ZMod W.N) * θ) = 0 := by
    intro σ _
    have hterm : ∀ j ∈ range W.p,
        W.ee (θ * B.c i * (W.d : ZMod W.N) ^ (t + (W.L (b - 1) * j + σ))) *
          B.Cm 1 1 (t + (W.L (b - 1) * j + σ)) u ((B.m i : ZMod W.N) * θ) =
        B.Cm 1 1 (t + σ) u ((B.m i : ZMod W.N) * θ) *
          W.ee (θ * B.c i * (W.d : ZMod W.N) ^ (t + σ) *
            (W.d : ZMod W.N) ^ (W.L (b - 1) * j)) := by
      intro j _
      have e1 : t + (W.L (b - 1) * j + σ) = (t + σ) + W.L (b - 1) * j := by ring
      rw [e1, hin, pow_add, mul_comm, mul_assoc (θ * (B.c i : ZMod W.N))]
    rw [sum_congr rfl hterm, ← mul_sum]
    have hvz : W.v (θ * B.c i * (W.d : ZMod W.N) ^ (t + σ)) = W.v θ + B.s i := by
      rw [W.v_mul, W.v_mul, B.v_c, W.v_of_isUnit (W.isUnit_d_pow _)]
      omega
    rw [W.sweep _ _ (by rw [hvz]; omega) (by rw [hvz]; omega) (by rw [hvz]; omega), mul_zero]
  rw [sum_eq_zero hzero, add_zero]

/-- A word is *good* at valuation `k` (i.e. on the level `a - k`) if all its letters act at
depth at least `w + 1`: letter `i` acting on valuation `k` has depth `a - k - s_i`. -/
def Good : List (Fin B.q) → ℕ → Prop
  | [], _ => True
  | i :: u, k => W.w + 1 + k + B.s i ≤ W.a ∧ Good u (k + B.e i)

/-- Periodicity along a good word (the paragraph "Periodicity" of the proof of
Proposition 6.1); this is where (S) is used. -/
theorem Cu_periodic (hL : W.LTE) (hS : B.CondS) : ∀ (u : List (Fin B.q)) (i : Fin B.q)
    (θ : ZMod W.N), B.Good (i :: u) (W.v θ) →
    ∀ t, B.Cm 1 1 (t + W.L (W.a - (W.v θ + B.s i))) (i :: u) θ = B.Cm 1 1 t (i :: u) θ
  | [], i, θ, h, t =>
    B.Cu_periodic_step hL i [] θ h.1
      (fun t j => by rw [B.Cm_nil, B.Cm_nil, one_pow, one_pow]) t
  | j :: u, i, θ, h, t => by
    have hi := B.one_le_e i
    obtain ⟨h1, h2, h3⟩ := h
    have hv : W.v ((B.m i : ZMod W.N) * θ) = W.v θ + B.e i := by
      rw [W.v_mul, B.v_m]; omega
    apply B.Cu_periodic_step hL i (j :: u) θ h1
    intro t k
    have hSij := hS i j
    have hdvd : W.L (W.a - (W.v ((B.m i : ZMod W.N) * θ) + B.s j)) ∣
        W.L (W.a - (W.v θ + B.s i) - 1) := W.L_dvd_L (by rw [hv]; omega)
    obtain ⟨r, hr⟩ := hdvd
    rw [hr, mul_assoc]
    have hg : B.Good (j :: u) (W.v ((B.m i : ZMod W.N) * θ)) := by
      rw [hv]; exact ⟨h2, h3⟩
    exact periodic_mul (f := fun t => B.Cm 1 1 t (j :: u) ((B.m i : ZMod W.N) * θ))
      (fun t => Cu_periodic hL hS u j _ hg t) (r * k) t

/-- A good word has vanishing coefficient at every multiple of the period, in particular at
`t = L`. -/
theorem Cm_eq_zero (hL : W.LTE ∨ ∀ i, B.s i = W.a) (hS : B.CondS) (ω₀ : ℂ)
    (ω : Fin B.q → ℂ) (i : Fin B.q) (u : List (Fin B.q)) (θ : ZMod W.N)
    (h : B.Good (i :: u) (W.v θ)) {M : ℕ} (hM : W.L (W.a - (W.v θ + B.s i)) ∣ M) :
    B.Cm ω₀ ω M (i :: u) θ = 0 := by
  rcases hL with hL | hs
  · obtain ⟨r, rfl⟩ := hM
    have hper :=
      periodic_mul (f := fun t => B.Cm 1 1 t (i :: u) θ) (B.Cu_periodic hL hS u i θ h) r 0
    rw [zero_add] at hper
    rw [B.Cm_eq, hper]
    simp [Cm]
  · exfalso
    have := h.1
    rw [hs i] at this
    omega

/-! ### The level map `ν*` and the level drop -/

/-- The level map `ν*(h) = max(0, max_i (min(h, w + s_i) - e_i))` (truncated subtraction). Here
`w` is the capped value `min(w, a)` of `Walk.w`; since `h ≤ a` on the levels, this does not
change `ν*`. -/
noncomputable def nuStar (h : ℕ) : ℕ := Finset.univ.sup fun i => min h (W.w + B.s i) - B.e i

theorem le_nuStar (h : ℕ) (i : Fin B.q) : min h (W.w + B.s i) - B.e i ≤ B.nuStar h :=
  Finset.le_sup (f := fun i => min h (W.w + B.s i) - B.e i) (mem_univ i)

theorem nuStar_mono {h h' : ℕ} (hh : h ≤ h') : B.nuStar h ≤ B.nuStar h' :=
  Finset.sup_mono_fun fun i _ => by omega

theorem nuStar_le (h : ℕ) : B.nuStar h ≤ h :=
  Finset.sup_le fun i _ => by omega

/-- `ν*(h) < h` for `h ≥ 1`, since every `e_i ≥ 1`. -/
theorem nuStar_lt {h : ℕ} (hh : 1 ≤ h) : B.nuStar h < h :=
  (Finset.sup_lt_iff (show (⊥ : ℕ) < h from hh)).mpr fun i _ => by
    have := B.one_le_e i
    omega

/-- A word which is not good ends at valuation at least `a - ν*(a - k)` ("Conclusion" in the
proof of Proposition 6.1). -/
theorem le_of_not_good : ∀ (u : List (Fin B.q)) (k : ℕ), ¬ B.Good u k →
    W.a ≤ k + B.esum u + B.nuStar (W.a - k)
  | [], _, h => absurd trivial h
  | i :: u, k, h => by
    rw [B.esum_cons]
    by_cases h1 : W.w + 1 + k + B.s i ≤ W.a
    · have h2 : ¬ B.Good u (k + B.e i) := fun hg => h ⟨h1, hg⟩
      by_cases hk : W.a ≤ k + B.e i
      · omega
      · have ih := le_of_not_good u (k + B.e i) h2
        have hm := B.nuStar_mono (show W.a - (k + B.e i) ≤ W.a - k by omega)
        omega
    · have := B.le_nuStar (W.a - k) i
      omega

/-- The level drop on a character: `D χ_θ` lies in `V_{ν*(a - v(θ))}`. -/
theorem Dm_chi_mem (hL : W.LTE ∨ ∀ i, B.s i = W.a) (hS : B.CondS) (ω₀ : ℂ)
    (ω : Fin B.q → ℂ) (θ : ZMod W.N) :
    B.Dm ω₀ ω (W.chi θ) ∈ W.Wv (W.a - B.nuStar (W.a - W.v θ)) := by
  obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (W.L_pos W.a).ne'
  have hexp := B.Pm_pow_chi ω₀ ω W.ord (L' + 1) (by unfold Walk.ord; omega) θ
  rw [W.d_pow_ord, one_mul, wordSum_succ, B.Cm_nil, B.mw_nil, one_mul] at hexp
  simp only [Dm, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  rw [hexp, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun i _ => wordSum_mem _ _ _ fun u => ?_
  by_cases hg : B.Good (i :: u) (W.v θ)
  · rw [B.Cm_eq_zero hL hS ω₀ ω i u θ hg
      (M := W.ord) (W.L_dvd_L (Nat.sub_le _ _)), zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ (W.chi_mem_Wv ?_)
    have := B.le_of_not_good (i :: u) (W.v θ) hg
    rw [B.v_mw_mul]
    omega

/-- The level drop in Fourier indexing: `f ∈ V_{a-k} ⟹ D f ∈ V_{ν*(a-k)}`. -/
theorem Dm_mem_Wv (hL : W.LTE ∨ ∀ i, B.s i = W.a) (hS : B.CondS) (ω₀ : ℂ)
    (ω : Fin B.q → ℂ) {k : ℕ} {f : ZMod W.N → ℂ} (hf : f ∈ W.Wv k) :
    B.Dm ω₀ ω f ∈ W.Wv (W.a - B.nuStar (W.a - k)) := by
  refine W.map_Wv _ (fun θ hθ => W.Wv_anti ?_ (B.Dm_chi_mem hL hS ω₀ ω θ)) hf
  have := B.nuStar_mono (show W.a - W.v θ ≤ W.a - k by omega)
  omega

/-- **Proposition 6.1 (several contracting branches), level drop.** Under (S),
`D(V_h ⊗ ℂ) ⊆ V_{ν*(h)} ⊗ ℂ` for `0 ≤ h ≤ a`, where `V_h ⊗ ℂ = W.Wv (a - h)`. -/
theorem level_drop (hL : W.LTE ∨ ∀ i, B.s i = W.a) (hS : B.CondS) (ω₀ : ℂ)
    (ω : Fin B.q → ℂ) {h : ℕ} (hh : h ≤ W.a) {f : ZMod W.N → ℂ} (hf : f ∈ W.Wv (W.a - h)) :
    B.Dm ω₀ ω f ∈ W.Wv (W.a - B.nuStar h) := by
  have := B.Dm_mem_Wv hL hS ω₀ ω hf
  rwa [Nat.sub_sub_self hh] at this

/-! ### Annihilation -/

theorem Dm_pow_mem (hL : W.LTE ∨ ∀ i, B.s i = W.a) (hS : B.CondS) (ω₀ : ℂ)
    (ω : Fin B.q → ℂ) (f : ZMod W.N → ℂ) :
    ∀ k : ℕ, (B.Dm ω₀ ω ^ k) f ∈ W.Wv (W.a - B.nuStar^[k] W.a)
  | 0 => by
    rw [pow_zero, one_apply_eq_self, Function.iterate_zero_apply, Nat.sub_self, W.Wv_zero]
    exact Submodule.mem_top
  | k + 1 => by
    have hk : B.nuStar^[k] W.a ≤ W.a := by
      clear hL hS
      induction k with
      | zero => exact le_rfl
      | succ k ih => rw [Function.iterate_succ_apply']; exact (B.nuStar_le _).trans ih
    have := B.level_drop hL hS ω₀ ω hk (Dm_pow_mem hL hS ω₀ ω f k)
    rwa [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply']

theorem Pm_const (ω₀ : ℂ) (ω : Fin B.q → ℂ) (z : ℂ) :
    B.Pm ℂ ω₀ ω (fun _ => z) = B.Wt ω₀ ω • (fun _ : ZMod W.N => z) := by
  funext r
  simp [Wt, add_mul, sum_mul]

/-- **Proposition 6.1 (several contracting branches), annihilation.** Under (S),
`(P - W) D^k = 0` as soon as the `k`-fold iterate of `ν*` sends `a` to `0`. -/
theorem annihilate (hL : W.LTE ∨ ∀ i, B.s i = W.a) (hS : B.CondS) (ω₀ : ℂ)
    (ω : Fin B.q → ℂ) {k : ℕ} (hk : B.nuStar^[k] W.a = 0) :
    (B.Pm ℂ ω₀ ω - B.Wt ω₀ ω • 1) * B.Dm ω₀ ω ^ k = 0 := by
  refine LinearMap.ext fun f => ?_
  have hmem := B.Dm_pow_mem hL hS ω₀ ω f k
  rw [hk, Nat.sub_zero] at hmem
  obtain ⟨z, hz⟩ := (W.mem_Wv_a_iff _).mp hmem
  rw [mul_apply_eq_comp, hz]
  simp [B.Pm_const]

theorem iterate_nuStar_le (j : ℕ) : B.nuStar^[j] W.a ≤ W.a - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.eq_zero_or_pos (B.nuStar^[j] W.a) with h0 | hpos
    · rw [h0]
      have := B.nuStar_le 0
      omega
    · have := B.nuStar_lt hpos
      omega

theorem exists_iterate_nuStar : ∃ k, 1 ≤ k ∧ B.nuStar^[k] W.a = 0 :=
  ⟨W.a, W.one_le_a, by have := B.iterate_nuStar_le W.a; omega⟩

open Classical in
/-- `k*`: the least `k ≥ 1` such that the `k`-fold iterate of `ν*` sends `a` to `0`. -/
noncomputable def kStar : ℕ := Nat.find B.exists_iterate_nuStar

theorem kStar_spec : 1 ≤ B.kStar ∧ B.nuStar^[B.kStar] W.a = 0 := by
  classical
  exact Nat.find_spec B.exists_iterate_nuStar

theorem kStar_min {k : ℕ} (hk1 : 1 ≤ k) (hk : B.nuStar^[k] W.a = 0) : B.kStar ≤ k := by
  classical
  exact Nat.find_min' B.exists_iterate_nuStar ⟨hk1, hk⟩

theorem kStar_le_a : B.kStar ≤ W.a :=
  B.kStar_min W.one_le_a (by have := B.iterate_nuStar_le W.a; omega)

/-- **Proposition 6.1 (several contracting branches).** Under (S), `(P - W) D^{k*} = 0`. -/
theorem annihilate_kStar (hL : W.LTE ∨ ∀ i, B.s i = W.a) (hS : B.CondS) (ω₀ : ℂ)
    (ω : Fin B.q → ℂ) : (B.Pm ℂ ω₀ ω - B.Wt ω₀ ω • 1) * B.Dm ω₀ ω ^ B.kStar = 0 :=
  B.annihilate hL hS ω₀ ω B.kStar_spec.2

/-! ### One contracting branch -/

section OneBranch

variable (W)

/-- The walk `W` itself, as a single contracting branch `(m, c)`. -/
def ofWalk : Branches W := ⟨1, fun _ => W.m, fun _ => W.c, fun _ => W.dvd_m⟩

theorem Pm_ofWalk (R : Type*) [CommRing R] (ω₀ ω₁ : R) :
    (ofWalk W).Pm R ω₀ (fun _ => ω₁) = W.Pw R ω₀ ω₁ := by
  refine LinearMap.ext fun f => funext fun r => ?_
  simp [ofWalk]

theorem Wt_ofWalk (ω₀ ω₁ : ℂ) : (ofWalk W).Wt ω₀ (fun _ => ω₁) = ω₀ + ω₁ := by
  show ω₀ + ∑ _i : Fin 1, ω₁ = ω₀ + ω₁
  simp

theorem Dm_ofWalk (ω₀ ω₁ : ℂ) : (ofWalk W).Dm ω₀ (fun _ => ω₁) = W.Tw ω₀ ω₁ W.ord := by
  rw [Dm, Pm_ofWalk]
  rfl

theorem condS_ofWalk : (ofWalk W).CondS := fun i i' => by
  have := (ofWalk W).one_le_e i
  have h : (ofWalk W).s i = (ofWalk W).s i' := rfl
  omega

/-- For one branch, `ν*` is the level map `ν(h) = max(0, min(h, w + s) - e)` of Theorem 3.3. -/
theorem nuStar_ofWalk (h : ℕ) : (ofWalk W).nuStar h = min h (W.w + W.s) - W.e := by
  show (Finset.univ : Finset (Fin 1)).sup (fun _ => min h (W.w + W.s) - W.e) = _
  rw [Finset.univ_unique, Finset.sup_singleton]

theorem iterate_nuStar_ofWalk : ∀ k : ℕ, 1 ≤ k →
    (ofWalk W).nuStar^[k] W.a = W.a' - k * W.e
  | 0, h => absurd h (by omega)
  | 1, _ => by
    rw [Function.iterate_one, nuStar_ofWalk, one_mul]
    rfl
  | k + 2, _ => by
    rw [Function.iterate_succ_apply', iterate_nuStar_ofWalk (k + 1) (by omega), nuStar_ofWalk]
    have : W.a' ≤ W.w + W.s := min_le_right _ _
    rw [min_eq_left (by omega)]
    rw [Nat.sub_sub, ← Nat.succ_mul]

/-- For one branch, `k* = κ = ⌈min(a, w + s) / e⌉`. -/
theorem kStar_ofWalk : (ofWalk W).kStar = W.kappa := by
  apply le_antisymm
  · refine (ofWalk W).kStar_min W.one_le_kappa ?_
    rw [iterate_nuStar_ofWalk W _ W.one_le_kappa]
    have := W.le_kappa_mul
    omega
  · obtain ⟨h1, h2⟩ := (ofWalk W).kStar_spec
    rw [iterate_nuStar_ofWalk W _ h1] at h2
    exact (W.kappa_le_iff _).mpr (by omega)

/-- Proposition 6.1 for one branch recovers the upper bound `(P_ω - W) D^κ = 0` of
Theorem 1.1. -/
theorem annihilate_ofWalk (hL : W.LTE ∨ W.s = W.a) (ω₀ ω₁ : ℂ) :
    (W.Pw ℂ ω₀ ω₁ - (ω₀ + ω₁) • 1) * W.Tw ω₀ ω₁ W.ord ^ W.kappa = 0 := by
  have h := (ofWalk W).annihilate_kStar (hL.imp id fun h _ => h) (condS_ofWalk W) ω₀
    (fun _ => ω₁)
  rwa [Pm_ofWalk, Wt_ofWalk, Dm_ofWalk, kStar_ofWalk] at h

end OneBranch


/-! ### Without (S): the weak level drop

A word `i_1 … i_l` of length `l ≥ 2` lowers the level by
`e_{i_1} + … + e_{i_l} ≥ e_{i_1} + e_{i_2}`, and a one-letter word acting at depth at least
`w + 1` vanishes at `t = L` without any use of (S). Hence, for arbitrary shifts,
`D(V_h) ⊆ V_{ν°(h)}` with `ν°(h) = max(ν*(h), max_{i,i'} (h - e_i - e_{i'}))`
(Section 6, the weak bound without (S)). -/

/-- One-letter words acting at depth `≥ w + 1` have vanishing coefficient at multiples of the
period (no hypothesis (S)). -/
theorem Cm_single_eq_zero (hL : W.LTE ∨ ∀ i, B.s i = W.a) (ω₀ : ℂ) (ω : Fin B.q → ℂ)
    (i : Fin B.q) (θ : ZMod W.N) (h : W.w + 1 + W.v θ + B.s i ≤ W.a) {M : ℕ}
    (hM : W.L (W.a - (W.v θ + B.s i)) ∣ M) : B.Cm ω₀ ω M [i] θ = 0 := by
  rcases hL with hL | hs
  · obtain ⟨r, rfl⟩ := hM
    have hper := periodic_mul (f := fun t => B.Cm 1 1 t [i] θ)
      (fun t => B.Cu_periodic_step hL i [] θ h
        (fun t j => by rw [B.Cm_nil, B.Cm_nil, one_pow, one_pow]) t) r 0
    rw [zero_add] at hper
    rw [B.Cm_eq, hper]
    simp [Cm]
  · exfalso
    have := hs i
    omega

/-- The weak level map `ν°(h) = max(ν*(h), max_{i,i'} (h - e_i - e_{i'}))` (truncated
subtraction; the maximum over pairs, `i = i'` allowed, is `0` for `q = 0`), valid without (S). -/
noncomputable def nuWeak (h : ℕ) : ℕ :=
  max (B.nuStar h) (Finset.univ.sup fun ij : Fin B.q × Fin B.q => h - B.e ij.1 - B.e ij.2)

theorem le_nuWeak_pair (h : ℕ) (i j : Fin B.q) : h - B.e i - B.e j ≤ B.nuWeak h :=
  le_max_of_le_right
    (Finset.le_sup (f := fun ij : Fin B.q × Fin B.q => h - B.e ij.1 - B.e ij.2) (mem_univ (i, j)))

theorem nuWeak_mono {h h' : ℕ} (hh : h ≤ h') : B.nuWeak h ≤ B.nuWeak h' :=
  max_le_max (B.nuStar_mono hh) (Finset.sup_mono_fun fun _ _ => by omega)

theorem nuWeak_le (h : ℕ) : B.nuWeak h ≤ h :=
  max_le (B.nuStar_le h) (Finset.sup_le fun _ _ => by omega)

/-- If every `e_i = 1` and `q ≥ 1`, then `ν°(h) = max(ν*(h), h - 2)`. -/
theorem nuWeak_of_e_one (hq : 0 < B.q) (he : ∀ i, B.e i = 1) (h : ℕ) :
    B.nuWeak h = max (B.nuStar h) (h - 1 - 1) := by
  have : Nonempty (Fin B.q) := ⟨⟨0, hq⟩⟩
  simp only [nuWeak, he]
  rw [Finset.sup_const Finset.univ_nonempty]

theorem Dm_chi_mem_weak (hL : W.LTE ∨ ∀ i, B.s i = W.a) (ω₀ : ℂ) (ω : Fin B.q → ℂ)
    (θ : ZMod W.N) : B.Dm ω₀ ω (W.chi θ) ∈ W.Wv (W.a - B.nuWeak (W.a - W.v θ)) := by
  obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (W.L_pos W.a).ne'
  have hexp := B.Pm_pow_chi ω₀ ω W.ord (L' + 1) (by unfold Walk.ord; omega) θ
  rw [W.d_pow_ord, one_mul, wordSum_succ, B.Cm_nil, B.mw_nil, one_mul] at hexp
  simp only [Dm, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  rw [hexp, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun i _ => wordSum_mem _ _ _ fun u => ?_
  have hvθ := W.v_le θ
  have hn1 : B.nuStar (W.a - W.v θ) ≤ B.nuWeak (W.a - W.v θ) := le_max_left _ _
  rcases u with _ | ⟨j, u⟩
  · by_cases hg : W.w + 1 + W.v θ + B.s i ≤ W.a
    · rw [B.Cm_single_eq_zero hL ω₀ ω i θ hg (M := W.ord) (W.L_dvd_L (Nat.sub_le _ _)),
        zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (W.chi_mem_Wv ?_)
      have := B.le_of_not_good [i] (W.v θ) (fun h => hg h.1)
      rw [B.v_mw_mul]
      omega
  · refine Submodule.smul_mem _ _ (W.chi_mem_Wv ?_)
    have hn2 := B.le_nuWeak_pair (W.a - W.v θ) i j
    have h2 : B.e i + B.e j ≤ B.esum (i :: j :: u) := by
      rw [B.esum_cons, B.esum_cons]
      omega
    rw [B.v_mw_mul]
    omega

theorem Dm_mem_Wv_weak (hL : W.LTE ∨ ∀ i, B.s i = W.a) (ω₀ : ℂ) (ω : Fin B.q → ℂ) {k : ℕ}
    {f : ZMod W.N → ℂ} (hf : f ∈ W.Wv k) : B.Dm ω₀ ω f ∈ W.Wv (W.a - B.nuWeak (W.a - k)) := by
  refine W.map_Wv _ (fun θ hθ => W.Wv_anti ?_ (B.Dm_chi_mem_weak hL ω₀ ω θ)) hf
  have := B.nuWeak_mono (show W.a - W.v θ ≤ W.a - k by omega)
  omega

/-! ### Function side: `V_h` -/

/-- Proposition 6.1, level drop, on the function side over `ℂ`: `D(V_h) ⊆ V_{ν*(h)}`. -/
theorem Dm_mem_V (hL : W.LTE ∨ ∀ i, B.s i = W.a) (hS : B.CondS) (ω₀ : ℂ) (ω : Fin B.q → ℂ)
    {h : ℕ} (hh : h ≤ W.a) {f : ZMod W.N → ℂ} (hf : f ∈ W.V ℂ h) :
    B.Dm ω₀ ω f ∈ W.V ℂ (B.nuStar h) := by
  rw [W.V_eq_Wv hh] at hf
  rw [W.V_eq_Wv ((B.nuStar_le h).trans hh)]
  exact B.level_drop hL hS ω₀ ω hh hf

/-- **Section 6, the weak bound without (S)**, over `ℂ`: for arbitrary branches,
`D(V_h) ⊆ V_{ν°(h)}` with `ν°(h) = max(ν*(h), max_{i,i'} (h - e_i - e_{i'}))`. -/
theorem Dm_mem_V_weak (hL : W.LTE ∨ ∀ i, B.s i = W.a) (ω₀ : ℂ) (ω : Fin B.q → ℂ)
    {h : ℕ} (hh : h ≤ W.a) {f : ZMod W.N → ℂ} (hf : f ∈ W.V ℂ h) :
    B.Dm ω₀ ω f ∈ W.V ℂ (B.nuWeak h) := by
  rw [W.V_eq_Wv hh] at hf
  rw [W.V_eq_Wv ((B.nuWeak_le h).trans hh)]
  have := B.Dm_mem_Wv_weak hL ω₀ ω hf
  rwa [Nat.sub_sub_self hh] at this

/-! ### Arbitrary commutative rings -/

section Rings

/-- `D = P^L - ω₀^L` over any commutative ring. -/
noncomputable def Dr (R : Type*) [CommRing R] (ω₀ : R) (ω : Fin B.q → R) :
    Module.End R (ZMod W.N → R) :=
  B.Pm R ω₀ ω ^ W.ord - ω₀ ^ W.ord • 1

theorem Dr_complex (ω₀ : ℂ) (ω : Fin B.q → ℂ) : B.Dr ℂ ω₀ ω = B.Dm ω₀ ω := rfl

theorem Pm_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ω₀ : R)
    (ω : Fin B.q → R) (f : ZMod W.N → R) :
    B.Pm S (φ ω₀) (φ ∘ ω) (φ ∘ f) = φ ∘ B.Pm R ω₀ ω f := by
  funext r
  simp [map_sum]

theorem intertwines_Dr {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ω₀ : R)
    (ω : Fin B.q → R) : Intertwines φ (B.Dr R ω₀ ω) (B.Dr S (φ ω₀) (φ ∘ ω)) := by
  have hP : Intertwines φ (B.Pm R ω₀ ω) (B.Pm S (φ ω₀) (φ ∘ ω)) := B.Pm_map φ ω₀ ω
  have h2 := (Intertwines.one (φ := φ) (ι := ZMod W.N)).smul (ω₀ ^ W.ord)
  rw [map_pow] at h2
  exact (hP.pow W.ord).sub h2

theorem Pm_const_ring {R : Type*} [CommRing R] (ω₀ : R) (ω : Fin B.q → R) (z : R) :
    B.Pm R ω₀ ω (fun _ => z) = B.Wt ω₀ ω • (fun _ : ZMod W.N => z) := by
  funext r
  simp [Wt, add_mul, sum_mul]

omit B in
theorem comp_mem_V {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {h : ℕ}
    {f : ZMod W.N → R} (hf : f ∈ W.V R h) : φ ∘ f ∈ W.V S h :=
  (W.mem_V S).mpr fun r t => by simp only [Function.comp_apply, (W.mem_V R).mp hf r t]

omit B in
theorem eq_mod_of_mem_V {R : Type*} [CommRing R] {h : ℕ} {f : ZMod W.N → R}
    (hf : f ∈ W.V R h) (r : ZMod W.N) : f r = f ((r.val % W.p ^ h : ℕ) : ZMod W.N) := by
  have e : r = ((r.val % W.p ^ h : ℕ) : ZMod W.N) +
      (W.p : ZMod W.N) ^ h * ((r.val / W.p ^ h : ℕ) : ZMod W.N) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val r, ← Nat.mod_add_div r.val (W.p ^ h)]
    push_cast
    ring
  conv_lhs => rw [e]
  exact (W.mem_V R).mp hf _ _

/-- Transfer of a level drop from `ℂ` (all weights) to every commutative ring (all weights),
by the universal ring `ℤ[ω₀, ω_i, f(x mod p^h)]`: the paper's reduction "test on the indicator
functions of the classes modulo `p^h` and take indeterminate weights". -/
theorem Dr_mem_V_of_complex {h g : ℕ} (hh : h ≤ W.a)
    (hC : ∀ (ω₀ : ℂ) (ω : Fin B.q → ℂ) (f : ZMod W.N → ℂ), f ∈ W.V ℂ h →
      B.Dr ℂ ω₀ ω f ∈ W.V ℂ g)
    (R : Type*) [CommRing R] (ω₀ : R) (ω : Fin B.q → R) {f : ZMod W.N → R}
    (hf : f ∈ W.V R h) : B.Dr R ω₀ ω f ∈ W.V R g := by
  classical
  have hdvd : W.p ^ h ∣ W.N := pow_dvd_pow _ hh
  have : NeZero (W.p ^ h) := ⟨pow_ne_zero _ W.prime.ne_zero⟩
  let σ := Option (Fin B.q) ⊕ ZMod (W.p ^ h)
  let π : ZMod W.N →+* ZMod (W.p ^ h) := ZMod.castHom hdvd _
  let fA : ZMod W.N → MvPolynomial σ ℤ := fun r => MvPolynomial.X (Sum.inr (π r))
  let w0A : MvPolynomial σ ℤ := MvPolynomial.X (Sum.inl none)
  let wA : Fin B.q → MvPolynomial σ ℤ := fun i => MvPolynomial.X (Sum.inl (some i))
  have hfA : fA ∈ W.V (MvPolynomial σ ℤ) h := by
    refine (W.mem_V _).mpr fun r t => ?_
    simp only [fA, map_add, map_mul, map_pow, map_natCast]
    rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]
  -- the universal identity
  have hA : B.Dr _ w0A wA fA ∈ W.V (MvPolynomial σ ℤ) g := by
    refine (W.mem_V _).mpr fun r t => ?_
    apply MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    refine MvPolynomial.funext fun v => ?_
    rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
    let φ := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) v
    have hI := B.intertwines_Dr φ w0A wA fA
    have hm := hC (φ w0A) (φ ∘ wA) (φ ∘ fA) (comp_mem_V φ hfA)
    rw [hI] at hm
    have := (W.mem_V ℂ).mp hm r t
    simpa [φ] using this
  -- specialize
  let vR : σ → R := Sum.elim (fun o => o.elim ω₀ ω) (fun j => f ((j.val : ℕ) : ZMod W.N))
  let φR := MvPolynomial.eval₂Hom (Int.castRingHom R) vR
  have e0 : φR w0A = ω₀ := by simp [φR, w0A, vR]
  have e1 : φR ∘ wA = ω := by funext i; simp [φR, wA, vR]
  have ef : φR ∘ fA = f := by
    funext r
    simp only [Function.comp_apply, φR, fA, vR, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_X, Sum.elim_inr, π, ZMod.castHom_apply, ZMod.cast_eq_val,
      ZMod.val_natCast]
    exact (eq_mod_of_mem_V hf r).symm
  have hI := B.intertwines_Dr φR w0A wA fA
  rw [e0, e1, ef] at hI
  rw [hI]
  exact comp_mem_V φR hA

/-- Annihilation over every commutative ring from a level map established over `ℂ`. -/
theorem annihilate_of_levels (μ : ℕ → ℕ) (hμ : ∀ h, μ h ≤ h)
    (hC : ∀ h, h ≤ W.a → ∀ (ω₀ : ℂ) (ω : Fin B.q → ℂ) (f : ZMod W.N → ℂ), f ∈ W.V ℂ h →
      B.Dr ℂ ω₀ ω f ∈ W.V ℂ (μ h))
    {k : ℕ} (hk : μ^[k] W.a = 0) (R : Type*) [CommRing R] (ω₀ : R) (ω : Fin B.q → R) :
    (B.Pm R ω₀ ω - B.Wt ω₀ ω • 1) * B.Dr R ω₀ ω ^ k = 0 := by
  have hle : ∀ j, μ^[j] W.a ≤ W.a := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [Function.iterate_succ_apply']; exact (hμ _).trans ih
  have hmem : ∀ (j : ℕ) (f : ZMod W.N → R), (B.Dr R ω₀ ω ^ j) f ∈ W.V R (μ^[j] W.a) := by
    intro j f
    induction j with
    | zero => rw [Function.iterate_zero_apply, W.V_a]; exact Submodule.mem_top
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply']
      exact B.Dr_mem_V_of_complex (hle j) (hC _ (hle j)) R ω₀ ω ih
  refine LinearMap.ext fun f => ?_
  have h0 := hmem k f
  rw [hk] at h0
  obtain ⟨z, hz⟩ := (W.mem_V_zero R).mp h0
  rw [mul_apply_eq_comp, hz]
  simp [B.Pm_const_ring]

/-- **Proposition 6.1, level drop, over every commutative ring and all weights.** Under (S),
if `f : ℤ/p^a → R` is a function of `r mod p^h` (`h ≤ a`), then so is
`D f = (P^L - ω₀^L) f` with `ν*(h)` in place of `h`. -/
theorem level_drop_ring (hL : W.LTE ∨ ∀ i, B.s i = W.a) (hS : B.CondS) (R : Type*)
    [CommRing R] (ω₀ : R) (ω : Fin B.q → R) {h : ℕ} (hh : h ≤ W.a) {f : ZMod W.N → R}
    (hf : f ∈ W.V R h) : (B.Pm R ω₀ ω ^ W.ord - ω₀ ^ W.ord • 1) f ∈ W.V R (B.nuStar h) :=
  B.Dr_mem_V_of_complex hh (fun ω₀ ω _ hf => B.Dm_mem_V hL hS ω₀ ω hh hf) R ω₀ ω hf

/-- **Proposition 6.1, annihilation, over every commutative ring and all weights.** Under (S),
`(P - W)(P^L - ω₀^L)^k = 0` whenever `ν*^[k](a) = 0`, in particular for `k = k*`. -/
theorem annihilate_ring (hL : W.LTE ∨ ∀ i, B.s i = W.a) (hS : B.CondS) (R : Type*)
    [CommRing R] (ω₀ : R) (ω : Fin B.q → R) {k : ℕ} (hk : B.nuStar^[k] W.a = 0) :
    (B.Pm R ω₀ ω - B.Wt ω₀ ω • 1) * (B.Pm R ω₀ ω ^ W.ord - ω₀ ^ W.ord • 1) ^ k = 0 :=
  B.annihilate_of_levels B.nuStar B.nuStar_le
    (fun _ hh ω₀ ω _ hf => B.Dm_mem_V hL hS ω₀ ω hh hf) hk R ω₀ ω

/-- **Section 6, the weak bound without (S), level drop**, over every commutative ring and all
weights: if `f` is a function of `r mod p^h` (`h ≤ a`), then `D f` is a function of
`r mod p^{ν°(h)}`, `ν°(h) = max(ν*(h), max_{i,i'} (h - e_i - e_{i'}))`. -/
theorem level_drop_weak_ring (hL : W.LTE ∨ ∀ i, B.s i = W.a) (R : Type*) [CommRing R]
    (ω₀ : R) (ω : Fin B.q → R) {h : ℕ} (hh : h ≤ W.a) {f : ZMod W.N → R} (hf : f ∈ W.V R h) :
    (B.Pm R ω₀ ω ^ W.ord - ω₀ ^ W.ord • 1) f ∈ W.V R (B.nuWeak h) :=
  B.Dr_mem_V_of_complex hh (fun ω₀ ω _ hf => B.Dm_mem_V_weak hL ω₀ ω hh hf) R ω₀ ω hf

/-- **Section 6, the weak bound without (S)**: for arbitrary branches,
`(P - W)(P^L - ω₀^L)^k = 0` as soon as the `k`-fold iterate of `ν°` sends `a` to `0`, over
every commutative ring and all weights. -/
theorem annihilate_weak_ring (hL : W.LTE ∨ ∀ i, B.s i = W.a) (R : Type*) [CommRing R]
    (ω₀ : R) (ω : Fin B.q → R) {k : ℕ} (hk : B.nuWeak^[k] W.a = 0) :
    (B.Pm R ω₀ ω - B.Wt ω₀ ω • 1) * (B.Pm R ω₀ ω ^ W.ord - ω₀ ^ W.ord • 1) ^ k = 0 :=
  B.annihilate_of_levels B.nuWeak B.nuWeak_le
    (fun _ hh ω₀ ω _ hf => B.Dm_mem_V_weak hL ω₀ ω hh hf) hk R ω₀ ω

/-! #### Odd `p` -/

/-- **Section 6, the weak bound without (S), for odd `p`** (any commutative ring, all weights):
`D(V_h) ⊆ V_{ν°(h)}`. -/
theorem level_drop_weak_odd (hp : W.p ≠ 2) (R : Type*) [CommRing R] (ω₀ : R)
    (ω : Fin B.q → R) {h : ℕ} (hh : h ≤ W.a) {f : ZMod W.N → R} (hf : f ∈ W.V R h) :
    (B.Pm R ω₀ ω ^ W.ord - ω₀ ^ W.ord • 1) f ∈ W.V R (B.nuWeak h) :=
  B.level_drop_weak_ring (Or.inl (W.LTE_of_odd hp)) R ω₀ ω hh hf

/-- **Section 6, the weak bound without (S), for odd `p`** (any commutative ring, all weights):
`(P - W)(P^L - ω₀^L)^k = 0` as soon as `ν°^[k](a) = 0`. -/
theorem annihilate_weak_odd (hp : W.p ≠ 2) (R : Type*) [CommRing R] (ω₀ : R)
    (ω : Fin B.q → R) {k : ℕ} (hk : B.nuWeak^[k] W.a = 0) :
    (B.Pm R ω₀ ω - B.Wt ω₀ ω • 1) * (B.Pm R ω₀ ω ^ W.ord - ω₀ ^ W.ord • 1) ^ k = 0 :=
  B.annihilate_weak_ring (Or.inl (W.LTE_of_odd hp)) R ω₀ ω hk

/-- **Proposition 6.1 for odd `p`, level drop** (any commutative ring, all weights). -/
theorem level_drop_odd (hp : W.p ≠ 2) (hS : B.CondS) (R : Type*) [CommRing R] (ω₀ : R)
    (ω : Fin B.q → R) {h : ℕ} (hh : h ≤ W.a) {f : ZMod W.N → R} (hf : f ∈ W.V R h) :
    (B.Pm R ω₀ ω ^ W.ord - ω₀ ^ W.ord • 1) f ∈ W.V R (B.nuStar h) :=
  B.level_drop_ring (Or.inl (W.LTE_of_odd hp)) hS R ω₀ ω hh hf

/-- **Proposition 6.1 for odd `p`** (any commutative ring, all weights):
`(P - W)(P^L - ω₀^L)^{k*} = 0`. -/
theorem annihilate_kStar_odd (hp : W.p ≠ 2) (hS : B.CondS) (R : Type*) [CommRing R]
    (ω₀ : R) (ω : Fin B.q → R) :
    (B.Pm R ω₀ ω - B.Wt ω₀ ω • 1) * (B.Pm R ω₀ ω ^ W.ord - ω₀ ^ W.ord • 1) ^ B.kStar = 0 :=
  B.annihilate_ring (Or.inl (W.LTE_of_odd hp)) hS R ω₀ ω B.kStar_spec.2

end Rings


/-! ### Generalized Collatz maps (Section 6)

A generalized Collatz map with divisor `d`, `x ↦ (m_i x + c_i) / d` for `x ≡ i (mod d)`
(`m_0 = 1`, `c_0 = 0`), whose branches `i ≠ 0` all have `p ∣ m_i`, has residue chain `P / d`
modulo `p ^ a` with `q = d - 1` and all weights `1`. The branch `i ∈ {1, …, d - 1}` is the
branch `i - 1` of `B`. -/

section GenMap

/-- The branch of the class `k mod d`: none for `k = 0`, branch `k - 1` for `1 ≤ k ≤ q`. -/
def cls (k : ℕ) : Option (Fin B.q) :=
  if h : k ≠ 0 ∧ k - 1 < B.q then some ⟨k - 1, h.2⟩ else none

/-- The generalized Collatz map `T x = (m_{x mod d} x + c_{x mod d}) / d` (`m_0 = 1`,
`c_0 = 0`). -/
def genMap (x : ℕ) : ℕ :=
  match B.cls (x % W.d) with
  | none => x / W.d
  | some i => (B.m i * x + B.c i) / W.d

omit B in
theorem cast_div_d {y : ℕ} (hy : W.d ∣ y) :
    ((y / W.d : ℕ) : ZMod W.N) = (W.d : ZMod W.N)⁻¹ * (y : ZMod W.N) := by
  obtain ⟨z, rfl⟩ := hy
  rw [Nat.mul_div_cancel_left _ W.d_pos, Nat.cast_mul, ← mul_assoc, W.inv_mul_d, one_mul]

/-- The value of `T x mod p ^ a` given the class `k = x mod d` and `ρ = x mod p ^ a`. -/
noncomputable def genVal (k : ℕ) (ρ : ZMod W.N) : ZMod W.N :=
  match B.cls k with
  | none => (W.d : ZMod W.N)⁻¹ * ρ
  | some i => (W.d : ZMod W.N)⁻¹ * ((B.m i : ZMod W.N) * ρ + (B.c i : ZMod W.N))

theorem cast_genMap (hq : B.q + 1 = W.d)
    (hdiv : ∀ i : Fin B.q, W.d ∣ B.m i * (i.val + 1) + B.c i) (x : ℕ) :
    ((B.genMap x : ℕ) : ZMod W.N) = B.genVal (x % W.d) (x : ZMod W.N) := by
  by_cases h : x % W.d ≠ 0 ∧ x % W.d - 1 < B.q
  · have hc : B.cls (x % W.d) = some ⟨x % W.d - 1, h.2⟩ := by simp [cls, h]
    unfold genMap genVal
    rw [hc]
    have hd : W.d ∣ B.m ⟨x % W.d - 1, h.2⟩ * x + B.c ⟨x % W.d - 1, h.2⟩ := by
      have h1 := hdiv ⟨x % W.d - 1, h.2⟩
      have hk : x % W.d - 1 + 1 = x % W.d := by omega
      simp only [hk] at h1
      have hm : B.m ⟨x % W.d - 1, h.2⟩ * x + B.c ⟨x % W.d - 1, h.2⟩ ≡
          B.m ⟨x % W.d - 1, h.2⟩ * (x % W.d) + B.c ⟨x % W.d - 1, h.2⟩ [MOD W.d] :=
        Nat.ModEq.add_right _ (Nat.ModEq.mul_left _ (Nat.mod_modEq x W.d).symm)
      exact (Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr h1)))
    rw [cast_div_d hd]
    push_cast
    rfl
  · have hlt : x % W.d < W.d := Nat.mod_lt x W.d_pos
    have h0 : x % W.d = 0 := by
      by_contra h0
      exact h ⟨h0, by omega⟩
    have hc : B.cls (x % W.d) = none := by simp [cls, h0]
    unfold genMap genVal
    rw [hc]
    exact cast_div_d (Nat.dvd_of_mod_eq_zero h0)

/-- **Section 6 (generalized Collatz maps).** For the generalized Collatz map `T` with divisor
`d` (`d ∣ m_i i + c_i` for `1 ≤ i ≤ d - 1`, branch `i` being `B`'s branch `i - 1`), all weights
`1`: the entry `P[r][s] = (P 1_s)(r)` is the number of `x ∈ [0, d p ^ a)` with `x ≡ r` and
`T(x) ≡ s (mod p ^ a)`. So `P / d` is the matrix of the residue chain of `T` modulo `p ^ a`. -/
theorem Pm_single_eq_card (hq : B.q + 1 = W.d)
    (hdiv : ∀ i : Fin B.q, W.d ∣ B.m i * (i.val + 1) + B.c i) (r s : ZMod W.N) :
    B.Pm ℤ 1 1 (Pi.single s 1) r =
      (#{x ∈ range (W.d * W.N) | ((x : ℕ) : ZMod W.N) = r ∧
        ((B.genMap x : ℕ) : ZMod W.N) = s} : ℤ) := by
  have co := W.d_coprime
  have hd0 : W.d ≠ 0 := by have := W.d_pos; omega
  have hN0 : W.N ≠ 0 := NeZero.ne _
  have hcard : #{x ∈ range (W.d * W.N) | ((x : ℕ) : ZMod W.N) = r ∧
      ((B.genMap x : ℕ) : ZMod W.N) = s} = #{k ∈ range W.d | B.genVal k r = s} := by
    refine Finset.card_bij (fun x _ => x % W.d) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
      (fun k hk => ?_)
    · simp only [mem_filter, mem_range] at hx ⊢
      refine ⟨Nat.mod_lt x W.d_pos, ?_⟩
      rw [← hx.2.1, ← B.cast_genMap hq hdiv]
      exact hx.2.2
    · simp only [mem_filter, mem_range] at hx hx'
      have h1 : x ≡ x' [MOD W.N] := by
        have := hx.2.1.trans hx'.2.1.symm
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp this
      have h2 : x ≡ x [MOD W.d * W.N] ∧ x ≡ x' [MOD W.d * W.N] :=
        ⟨rfl, (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨he, h1⟩⟩
      have := h2.2
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hx'.1] at this
    · simp only [mem_filter, mem_range] at hk ⊢
      let x := Nat.chineseRemainder co k r.val
      have hx1 : (x : ℕ) ≡ k [MOD W.d] := x.prop.1
      have hx2 : (x : ℕ) ≡ r.val [MOD W.N] := x.prop.2
      have hxk : (x : ℕ) % W.d = k := by
        unfold Nat.ModEq at hx1; rw [hx1, Nat.mod_eq_of_lt hk.1]
      have hxr : (((x : ℕ) : ℕ) : ZMod W.N) = r := by
        rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mpr hx2, ZMod.natCast_zmod_val]
      refine ⟨x, ⟨Nat.chineseRemainder_lt_mul co _ _ hd0 hN0, hxr, ?_⟩, hxk⟩
      rw [B.cast_genMap hq hdiv, hxk, hxr]
      exact hk.2
  rw [hcard, card_filter, ← hq, sum_range_succ']
  have hclsi : ∀ i : Fin B.q, B.cls (i.val + 1) = some i := by
    intro i
    simp [cls]
  simp only [Pm_apply, Pi.one_apply, one_mul, Pi.single_apply, Nat.cast_add, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [add_comm, ← Fin.sum_univ_eq_sum_range (fun i => if B.genVal (i + 1) r = s then (1 : ℤ)
    else 0)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [genVal, hclsi i]

end GenMap

/-! ### Explicit computation with all weights `1`

Functions `ℤ / N → R` are encoded by lists of naturals (`listFun`), and the operator `P` with
all weights `1` by the list map `stepL`, which the kernel evaluates. -/

/-- One application of `P` (all weights `1`) to a list of length `N`, with `dinv = d⁻¹ mod N`. -/
def stepL (N dinv : ℕ) {q : ℕ} (m c : Fin q → ℕ) (l : List ℕ) : List ℕ :=
  (List.range N).map fun r => l.getD (dinv * r % N) 0 +
    (List.ofFn fun i => l.getD (dinv * (m i * r + c i) % N) 0).sum

/-- The indicator list of `j` of length `N`. -/
def basisL (N j : ℕ) : List ℕ := (List.range N).map fun r => if r = j then 1 else 0

/-- The function `ℤ / N → R` encoded by a list. -/
def listFun {N : ℕ} (R : Type*) [CommRing R] (l : List ℕ) : ZMod N → R :=
  fun r => ((l.getD r.val 0 : ℕ) : R)

theorem getD_map_range {N : ℕ} (g : ℕ → ℕ) {r : ℕ} (hr : r < N) :
    ((List.range N).map g).getD r 0 = g r := by
  simp [List.getD_eq_getElem?_getD, hr]

theorem Pm_listFun (R : Type*) [CommRing R] {dinv : ℕ}
    (hinv : (W.d : ZMod W.N)⁻¹ = (dinv : ZMod W.N)) (l : List ℕ) :
    B.Pm R 1 1 (listFun R l) = listFun R (stepL W.N dinv B.m B.c l) := by
  funext r
  have hr : r = ((r.val : ℕ) : ZMod W.N) := (ZMod.natCast_zmod_val r).symm
  have h1 : ((W.d : ZMod W.N)⁻¹ * r).val = dinv * r.val % W.N := by
    rw [hinv, ← ZMod.val_natCast, Nat.cast_mul, ← hr]
  have h2 : ∀ i, ((W.d : ZMod W.N)⁻¹ * ((B.m i : ZMod W.N) * r + (B.c i : ZMod W.N))).val =
      dinv * (B.m i * r.val + B.c i) % W.N := by
    intro i
    rw [hinv, ← ZMod.val_natCast]
    push_cast
    rw [← hr]
  simp only [Pm_apply, listFun, Pi.one_apply, one_mul, h1, h2, stepL,
    getD_map_range _ (ZMod.val_lt r), Nat.cast_add, List.sum_ofFn, Nat.cast_sum]

theorem Pm_pow_listFun (R : Type*) [CommRing R] {dinv : ℕ}
    (hinv : (W.d : ZMod W.N)⁻¹ = (dinv : ZMod W.N)) (n : ℕ) (l : List ℕ) :
    (B.Pm R 1 1 ^ n) (listFun R l) = listFun R ((stepL W.N dinv B.m B.c)^[n] l) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, B.Pm_listFun R hinv, ih]; rfl

theorem single_eq_listFun (R : Type*) [CommRing R] (j : ZMod W.N) :
    Pi.single j (1 : R) = listFun R (basisL W.N j.val) := by
  funext r
  simp only [listFun, basisL, getD_map_range _ (ZMod.val_lt r)]
  by_cases h : r = j
  · subst h; simp
  · have h' : r.val ≠ j.val := fun h' => h (ZMod.val_injective _ h')
    rw [Pi.single_eq_of_ne h]
    simp [h']

theorem ext_single {R : Type*} [CommRing R] {T : Module.End R (ZMod W.N → R)}
    (h : ∀ j, T (Pi.single j 1) = 0) : T = 0 :=
  LinearMap.pi_ext' fun j => LinearMap.ext_ring (by simpa using h j)


/-- The entry at `r` of `P^n` applied to the indicator of `j`, in the list encoding. -/
abbrev entryL (N dinv : ℕ) {q : ℕ} (m c : Fin q → ℕ) (j n r : ℕ) : ℕ :=
  ((stepL N dinv m c)^[n] (basisL N j)).getD r 0

/-- `(P - c)(P^L - 1)^2` on an indicator function, all weights `1`, in terms of the list
iterates. -/
theorem apply_sq (R : Type*) [CommRing R] {dinv : ℕ}
    (hinv : (W.d : ZMod W.N)⁻¹ = (dinv : ZMod W.N)) (c L : ℕ) (j r : ZMod W.N) :
    ((B.Pm R 1 1 - (c : R) • 1) * (B.Pm R 1 1 ^ L - 1) ^ 2 : Module.End R _)
      (Pi.single j 1) r =
      ((entryL W.N dinv B.m B.c j.val (2 * L + 1) r.val : ℕ) : R) +
        2 * c * (entryL W.N dinv B.m B.c j.val L r.val : ℕ) +
        (entryL W.N dinv B.m B.c j.val 1 r.val : ℕ) -
      (c * (entryL W.N dinv B.m B.c j.val (2 * L) r.val : ℕ) +
        2 * (entryL W.N dinv B.m B.c j.val (L + 1) r.val : ℕ) +
        c * (entryL W.N dinv B.m B.c j.val 0 r.val : ℕ)) := by
  have hc : ∀ (a b : ℕ) (y : ZMod W.N → R),
      (B.Pm R 1 1 ^ a) ((B.Pm R 1 1 ^ b) y) = (B.Pm R 1 1 ^ (a + b)) y :=
    fun a b y => by rw [← mul_apply_eq_comp, ← pow_add]
  have h1 : ∀ y, B.Pm R 1 1 y = (B.Pm R 1 1 ^ 1) y := fun y => by rw [pow_one]
  rw [single_eq_listFun, mul_apply_eq_comp, pow_two, mul_apply_eq_comp]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub]
  simp only [h1]
  simp only [hc]
  simp only [B.Pm_pow_listFun R hinv]
  simp only [listFun, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, entryL,
    Function.iterate_zero_apply]
  rw [show 1 + (L + L) = 2 * L + 1 by ring, show L + L = 2 * L by ring, add_comm 1 L]
  ring


theorem inv_d_eq {dinv : ℕ} (h : (W.d : ZMod W.N) * (dinv : ZMod W.N) = 1) :
    (W.d : ZMod W.N)⁻¹ = (dinv : ZMod W.N) :=
  calc (W.d : ZMod W.N)⁻¹ = (W.d : ZMod W.N)⁻¹ * ((W.d : ZMod W.N) * (dinv : ZMod W.N)) := by
        rw [h, mul_one]
    _ = (dinv : ZMod W.N) := by rw [← mul_assoc, W.inv_mul_d, one_mul]

theorem Wt_one : B.Wt (1 : ℂ) 1 = B.q + 1 := by
  simp only [Wt, Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  ring

theorem Dm_one : B.Dm 1 1 = B.Pm ℂ 1 1 ^ W.ord - 1 := by
  rw [Dm, one_pow, one_smul]

theorem kStar_eq_two (h1 : B.nuStar W.a ≠ 0) (h2 : B.nuStar (B.nuStar W.a) = 0) :
    B.kStar = 2 := by
  apply le_antisymm (B.kStar_min (by norm_num) (by simpa using h2))
  obtain ⟨hk1, hk⟩ := B.kStar_spec
  by_contra hlt
  have hk1 : B.kStar = 1 := by omega
  rw [hk1, Function.iterate_one] at hk
  exact h1 hk

/-- A witness that `(P - c)(P^L - 1)^2 ≠ 0` (all weights `1`). -/
theorem apply_sq_ne_zero (R : Type*) [CommRing R] [CharZero R] {dinv : ℕ}
    (hinv : (W.d : ZMod W.N)⁻¹ = (dinv : ZMod W.N)) (c L : ℕ)
    (hw : entryL W.N dinv B.m B.c 0 (2 * L + 1) 0 + 2 * c * entryL W.N dinv B.m B.c 0 L 0 +
        entryL W.N dinv B.m B.c 0 1 0 ≠
      c * entryL W.N dinv B.m B.c 0 (2 * L) 0 + 2 * entryL W.N dinv B.m B.c 0 (L + 1) 0 +
        c * entryL W.N dinv B.m B.c 0 0 0) :
    (B.Pm R 1 1 - (c : R) • 1) * (B.Pm R 1 1 ^ L - 1) ^ 2 ≠ 0 := by
  intro h
  have h1 := B.apply_sq R hinv c L 0 0
  rw [h, LinearMap.zero_apply, Pi.zero_apply, ZMod.val_zero] at h1
  exact hw (by exact_mod_cast eq_of_sub_eq_zero h1.symm)

/-! ### Example 6.2 (shift dependence) -/

section Example

/-- The walk of Example 6.2: `p = 3`, `a = 3`, `d = 10` (the fields `m`, `c` are not used). -/
def exWalk : Walk where
  p := 3
  a := 3
  d := 10
  m := 3
  c := 1
  prime := Nat.prime_three
  one_le_a := by norm_num
  not_dvd_d := by decide
  dvd_m := dvd_rfl

/-- The nine branches `x ↦ (3x + c_i)/10` with `(c_i) = (7,4,1,8,5,2,19,16,13)`. Since
`3i + c_i ≡ 0 (mod 10)`, this is the residue chain of
the map `x ↦ x/10` (`x ≡ 0`), `x ↦ (3x + c_i)/10` (`x ≡ i mod 10`). -/
def exGenuine : Branches exWalk :=
  ⟨9, fun _ => 3, ![7, 4, 1, 8, 5, 2, 19, 16, 13], fun _ => dvd_rfl⟩

/-- The nine branches `x ↦ (3x + c_i)/10` with `(c_i) = (19,7,2,11,11,13,4,16,11)`. -/
def exOther : Branches exWalk :=
  ⟨9, fun _ => 3, ![19, 7, 2, 11, 11, 13, 4, 16, 11], fun _ => dvd_rfl⟩

theorem exWalk_inv : (exWalk.d : ZMod exWalk.N)⁻¹ = ((19 : ℕ) : ZMod exWalk.N) :=
  inv_d_eq (by decide)

/-- `P` on the list encodings, for branches on top of `exWalk`. -/
theorem exPow (B : Branches exWalk) (R : Type*) [CommRing R] (n : ℕ) (l : List ℕ) :
    (B.Pm R 1 1 ^ n) (listFun R l) = listFun R ((stepL exWalk.N 19 B.m B.c)^[n] l) :=
  B.Pm_pow_listFun R exWalk_inv n l

/-- The entry at `r` of `P^n` applied to the indicator of `j` (list encoding). -/
abbrev exVal (B : Branches exWalk) (j n r : ℕ) : ℕ :=
  ((stepL exWalk.N 19 B.m B.c)^[n] (basisL exWalk.N j)).getD r 0

theorem exApply1 (B : Branches exWalk) (R : Type*) [CommRing R] (j r : ZMod exWalk.N) :
    ((B.Pm R 1 1 - (10 : R) • 1) * (B.Pm R 1 1 ^ 3 - 1) : Module.End R _) (Pi.single j 1) r =
      ((B.exVal j.val 4 r.val : ℕ) : R) + 10 * (B.exVal j.val 0 r.val : ℕ) -
        (10 * (B.exVal j.val 3 r.val : ℕ) + (B.exVal j.val 1 r.val : ℕ)) := by
  have hc : ∀ (a b : ℕ) (y : ZMod exWalk.N → R),
      (B.Pm R 1 1 ^ a) ((B.Pm R 1 1 ^ b) y) = (B.Pm R 1 1 ^ (a + b)) y :=
    fun a b y => by rw [← mul_apply_eq_comp, ← pow_add]
  have h1 : ∀ y, B.Pm R 1 1 y = (B.Pm R 1 1 ^ 1) y := fun y => by rw [pow_one]
  rw [single_eq_listFun, mul_apply_eq_comp]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub]
  simp only [h1]
  simp only [hc, Nat.reduceAdd]
  simp only [exPow]
  simp only [listFun, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, exVal,
    Function.iterate_zero_apply]
  ring

theorem exApply2 (B : Branches exWalk) (R : Type*) [CommRing R] (j r : ZMod exWalk.N) :
    ((B.Pm R 1 1 - (10 : R) • 1) * (B.Pm R 1 1 ^ 3 - 1) ^ 2 : Module.End R _)
      (Pi.single j 1) r =
      ((B.exVal j.val 7 r.val : ℕ) : R) + 20 * (B.exVal j.val 3 r.val : ℕ) +
        (B.exVal j.val 1 r.val : ℕ) -
      (10 * (B.exVal j.val 6 r.val : ℕ) + 2 * (B.exVal j.val 4 r.val : ℕ) +
        10 * (B.exVal j.val 0 r.val : ℕ)) := by
  have hc : ∀ (a b : ℕ) (y : ZMod exWalk.N → R),
      (B.Pm R 1 1 ^ a) ((B.Pm R 1 1 ^ b) y) = (B.Pm R 1 1 ^ (a + b)) y :=
    fun a b y => by rw [← mul_apply_eq_comp, ← pow_add]
  have h1 : ∀ y, B.Pm R 1 1 y = (B.Pm R 1 1 ^ 1) y := fun y => by rw [pow_one]
  rw [single_eq_listFun, mul_apply_eq_comp, pow_two, mul_apply_eq_comp]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub]
  simp only [h1]
  simp only [hc, Nat.reduceAdd]
  simp only [exPow]
  simp only [listFun, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, exVal,
    Function.iterate_zero_apply]
  ring

/-- The check `P^4 e + 10 e = 10 P^3 e + P e` on the indicator list of `j`, i.e.
`(P - 10)(P^3 - 1) e_j = 0`. -/
def exCheck1 (B : Branches exWalk) (j : ℕ) : Bool :=
  (List.range exWalk.N).all fun r =>
    B.exVal j 4 r + 10 * B.exVal j 0 r == 10 * B.exVal j 3 r + B.exVal j 1 r

/-- The check `P^7 e + 20 P^3 e + P e = 10 P^6 e + 2 P^4 e + 10 e` on the indicator list of `j`,
i.e. `(P - 10)(P^3 - 1)^2 e_j = 0`. -/
def exCheck2 (B : Branches exWalk) (j : ℕ) : Bool :=
  (List.range exWalk.N).all fun r =>
    B.exVal j 7 r + 20 * B.exVal j 3 r + B.exVal j 1 r ==
      10 * B.exVal j 6 r + 2 * B.exVal j 4 r + 10 * B.exVal j 0 r

theorem index_one_of_check (B : Branches exWalk) (R : Type*) [CommRing R]
    (h : (List.range exWalk.N).all B.exCheck1 = true) :
    (B.Pm R 1 1 - (10 : R) • 1) * (B.Pm R 1 1 ^ 3 - 1) = 0 := by
  refine ext_single fun j => funext fun r => ?_
  have hj := List.all_eq_true.mp h j.val (List.mem_range.mpr (ZMod.val_lt j))
  simp only [exCheck1, List.all_eq_true, List.mem_range, beq_iff_eq] at hj
  have := congrArg (Nat.cast : ℕ → R) (hj r.val (ZMod.val_lt r))
  push_cast at this
  rw [B.exApply1, Pi.zero_apply]
  linear_combination this

theorem index_two_of_check (B : Branches exWalk) (R : Type*) [CommRing R]
    (h : (List.range exWalk.N).all B.exCheck2 = true) :
    (B.Pm R 1 1 - (10 : R) • 1) * (B.Pm R 1 1 ^ 3 - 1) ^ 2 = 0 := by
  refine ext_single fun j => funext fun r => ?_
  have hj := List.all_eq_true.mp h j.val (List.mem_range.mpr (ZMod.val_lt j))
  simp only [exCheck2, List.all_eq_true, List.mem_range, beq_iff_eq] at hj
  have := congrArg (Nat.cast : ℕ → R) (hj r.val (ZMod.val_lt r))
  push_cast at this
  rw [B.exApply2, Pi.zero_apply]
  linear_combination this

theorem exGenuine_check : (List.range exWalk.N).all exGenuine.exCheck1 = true := by
  decide +kernel

theorem exOther_check : (List.range exWalk.N).all exOther.exCheck2 = true := by
  decide +kernel

theorem exOther_witness :
    exOther.exVal 1 4 0 + 10 * exOther.exVal 1 0 0 ≠
      10 * exOther.exVal 1 3 0 + exOther.exVal 1 1 0 := by
  decide

theorem exGenuine_index_one (R : Type*) [CommRing R] :
    (exGenuine.Pm R 1 1 - (10 : R) • 1) * (exGenuine.Pm R 1 1 ^ 3 - 1) = 0 :=
  exGenuine.index_one_of_check R exGenuine_check

theorem exOther_index_two (R : Type*) [CommRing R] :
    (exOther.Pm R 1 1 - (10 : R) • 1) * (exOther.Pm R 1 1 ^ 3 - 1) ^ 2 = 0 :=
  exOther.index_two_of_check R exOther_check

theorem exOther_ne (R : Type*) [CommRing R] [CharZero R] :
    (exOther.Pm R 1 1 - (10 : R) • 1) * (exOther.Pm R 1 1 ^ 3 - 1) ≠ 0 := by
  intro h
  have h1 := exOther.exApply1 R 1 0
  rw [h, LinearMap.zero_apply, Pi.zero_apply] at h1
  have hv1 : (1 : ZMod exWalk.N).val = 1 := rfl
  have hv0 : (0 : ZMod exWalk.N).val = 0 := rfl
  rw [hv1, hv0] at h1
  have h2 := eq_of_sub_eq_zero h1.symm
  exact exOther_witness (by exact_mod_cast h2)

theorem exGenuine_ne (R : Type*) [CommRing R] [CharZero R] :
    exGenuine.Pm R 1 1 - (10 : R) • 1 ≠ 0 := by
  intro h
  have h1 := congrFun (congrArg (fun T : Module.End R _ => T (Pi.single 0 1)) h) 0
  simp only [LinearMap.zero_apply, Pi.zero_apply] at h1
  rw [single_eq_listFun, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    ← pow_one (exGenuine.Pm R 1 1), exPow] at h1
  have hw : exGenuine.exVal 0 1 0 ≠ 10 * exGenuine.exVal 0 0 0 := by decide
  apply hw
  have h2 := eq_of_sub_eq_zero h1
  simp only [listFun, Pi.smul_apply, smul_eq_mul, ZMod.val_zero] at h2
  exact_mod_cast h2

/-! The invariants of Example 6.2: `L = 3`, `w = 2`, `e_i = 1`, `s_i = 0`, (S) and `k* = 2`. -/

theorem exWalk_ord : exWalk.ord = 3 := by
  show orderOf ((10 : ℕ) : ZMod (3 ^ 3)) = 3
  exact orderOf_eq_prime (by decide) (by decide)

theorem exWalk_L_one : exWalk.L 1 = 1 := by
  show orderOf ((10 : ℕ) : ZMod (3 ^ 1)) = 1
  exact orderOf_eq_one_iff.mpr (by decide)

theorem exWalk_L_two : exWalk.L 2 = 1 := by
  show orderOf ((10 : ℕ) : ZMod (3 ^ 2)) = 1
  exact orderOf_eq_one_iff.mpr (by decide)

theorem exWalk_w : exWalk.w = 2 := by
  rw [Walk.w, exWalk_L_one]
  decide

theorem exWalk_LTE : exWalk.LTE := by
  intro b hb hba
  rw [exWalk_w] at hb
  have hb3 : b = 3 := by change b ≤ 3 at hba; omega
  subst hb3
  rw [show exWalk.L 3 = exWalk.ord from rfl, exWalk_ord, show 3 - 1 = 2 from rfl, exWalk_L_two]
  rfl

theorem exGenuine_e (i : Fin exGenuine.q) : exGenuine.e i = 1 := by revert i; decide

theorem exGenuine_s (i : Fin exGenuine.q) : exGenuine.s i = 0 := by revert i; decide

theorem exOther_e (i : Fin exOther.q) : exOther.e i = 1 := by revert i; decide

theorem exOther_s (i : Fin exOther.q) : exOther.s i = 0 := by revert i; decide

theorem condS_of_ex (B : Branches exWalk) (he : ∀ i, B.e i = 1) (hs : ∀ i, B.s i = 0) :
    B.CondS := fun i i' => by rw [he, hs, hs]; omega

theorem kStar_of_ex (B : Branches exWalk) (hq : 0 < B.q) (he : ∀ i, B.e i = 1)
    (hs : ∀ i, B.s i = 0) : B.kStar = 2 := by
  have hnu : ∀ h, B.nuStar h = min h 2 - 1 := by
    intro h
    have : Nonempty (Fin B.q) := ⟨⟨0, hq⟩⟩
    simp only [nuStar, he, hs, exWalk_w, add_zero]
    exact Finset.sup_const Finset.univ_nonempty _
  have h3 : exWalk.a = 3 := rfl
  have h2 : B.nuStar^[2] exWalk.a = 0 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hnu, h3]
    norm_num
  apply le_antisymm (B.kStar_min (by norm_num) h2)
  obtain ⟨h1, hk⟩ := B.kStar_spec
  by_contra hlt
  have hk1 : B.kStar = 1 := by omega
  rw [hk1, Function.iterate_one, hnu, h3] at hk
  exact absurd hk (by norm_num)

theorem Wt_ex (B : Branches exWalk) (hq : B.q = 9) : B.Wt (1 : ℂ) 1 = 10 := by
  simp only [Wt, Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hq]
  norm_num

theorem Dm_ex (B : Branches exWalk) : B.Dm 1 1 = B.Pm ℂ 1 1 ^ 3 - 1 := by
  rw [Dm, exWalk_ord, one_pow, one_smul]

/-- **Example 6.2 (shift dependence), genuine map.** For `p = 3`, `a = 3`, `d = 10` and the
shifts `(7,4,1,8,5,2,19,16,13)` (all weights `1`), (S) holds, `k* = 2`, and the index is `1`:
`P - W ≠ 0` and `(P - W) D = 0`, with `W = 10`, `D = P^3 - 1`. -/
theorem example_genuine :
    exGenuine.CondS ∧ exGenuine.kStar = 2 ∧ exWalk.ord = 3 ∧ exWalk.w = 2 ∧
      exGenuine.Wt (1 : ℂ) 1 = 10 ∧
      exGenuine.Pm ℂ 1 1 - exGenuine.Wt (1 : ℂ) 1 • 1 ≠ 0 ∧
      (exGenuine.Pm ℂ 1 1 - exGenuine.Wt (1 : ℂ) 1 • 1) * exGenuine.Dm 1 1 = 0 := by
  refine ⟨condS_of_ex _ exGenuine_e exGenuine_s, kStar_of_ex _ (by decide) exGenuine_e exGenuine_s,
    exWalk_ord, exWalk_w, Wt_ex _ rfl, ?_, ?_⟩
  · rw [Wt_ex _ rfl]
    exact exGenuine_ne ℂ
  · rw [Wt_ex _ rfl, Dm_ex]
    exact exGenuine_index_one ℂ

/-- **Example 6.2 (shift dependence), other shifts.** For the shifts
`(19,7,2,11,11,13,4,16,11)`, (S) holds, `k* = 2`, and the index is `2 = k*`:
`(P - W) D ≠ 0` and `(P - W) D^2 = 0`. -/
theorem example_other :
    exOther.CondS ∧ exOther.kStar = 2 ∧
      (exOther.Pm ℂ 1 1 - exOther.Wt (1 : ℂ) 1 • 1) * exOther.Dm 1 1 ≠ 0 ∧
      (exOther.Pm ℂ 1 1 - exOther.Wt (1 : ℂ) 1 • 1) * exOther.Dm 1 1 ^ 2 = 0 := by
  refine ⟨condS_of_ex _ exOther_e exOther_s, kStar_of_ex _ (by decide) exOther_e exOther_s,
    ?_, ?_⟩
  · rw [Wt_ex _ rfl, Dm_ex]
    exact exOther_ne ℂ
  · rw [Wt_ex _ rfl, Dm_ex]
    exact exOther_index_two ℂ

/-- Example 6.2, genuine shifts: `3 i + c_i ≡ 0 (mod 10)` for `i = 1, …, 9` (the branch
`exGenuine.c ⟨i - 1, _⟩` is assigned to the class `i mod 10`). -/
theorem exGenuine_dvd : ∀ i : Fin exGenuine.q, 10 ∣ 3 * (i.val + 1) + exGenuine.c i := by
  decide

/-- Example 6.2, other shifts: three of them (`c_4 = c_5 = c_9 = 11`) are `≡ 1 (mod 10)`. -/
theorem exOther_three_ones :
    exOther.c ⟨3, by decide⟩ % 10 = 1 ∧ exOther.c ⟨4, by decide⟩ % 10 = 1 ∧
      exOther.c ⟨8, by decide⟩ % 10 = 1 := by
  decide

/-- Example 6.2, other shifts: no assignment of the shifts to the classes `1, …, 9` modulo `10`
gives a generalized Collatz map, i.e. there is no injective `σ` from the branches to
`{1, …, 9}` with `10 ∣ 3 σ(i) + c_i` for all `i`. (Two shifts `≡ 1 (mod 10)` force the same
class `3`.) -/
theorem exOther_no_assignment :
    ¬ ∃ σ : Fin exOther.q → ℕ, Function.Injective σ ∧ (∀ i, 1 ≤ σ i ∧ σ i ≤ 9) ∧
      ∀ i, 10 ∣ 3 * σ i + exOther.c i := by
  rintro ⟨σ, hinj, hr, hdvd⟩
  let i3 : Fin exOther.q := ⟨3, by decide⟩
  let i4 : Fin exOther.q := ⟨4, by decide⟩
  have hc3 : exOther.c i3 = 11 := rfl
  have hc4 : exOther.c i4 = 11 := rfl
  have h3 := hdvd i3
  have h4 := hdvd i4
  rw [hc3] at h3
  rw [hc4] at h4
  have r3 := hr i3
  have r4 := hr i4
  have he : σ i3 = σ i4 := by omega
  exact absurd (hinj he) (by decide)

/-- In Example 6.2, the upper bound of Proposition 6.1 also follows abstractly:
`(P - W) D^{k*} = 0` with `k* = 2`, for every weight vector. -/
theorem example_other_prop (ω₀ : ℂ) (ω : Fin exOther.q → ℂ) :
    (exOther.Pm ℂ ω₀ ω - exOther.Wt ω₀ ω • 1) * exOther.Dm ω₀ ω ^ 2 = 0 := by
  have h := exOther.annihilate_kStar (Or.inl exWalk_LTE) (condS_of_ex _ exOther_e exOther_s) ω₀ ω
  rwa [kStar_of_ex _ (by decide) exOther_e exOther_s] at h

end Example

/-! ### Condition (S) cannot be dropped

For `p = 3`, `a = 4`, `d ∈ {4, 5, 7}` and the branches `(m_i, c_i) = (6,3), (3,1)` or
`(3,3), (3,2)` (all weights `1`), (S) fails, `k* = 2`, but `(P - W) D^2 ≠ 0`. -/

section Counterexample

theorem cex_hd4 : ¬ 3 ∣ 4 := by decide

theorem cex_hd5 : ¬ 3 ∣ 5 := by decide

theorem cex_hd7 : ¬ 3 ∣ 7 := by decide

/-- The walk on `ℤ / 81` with divisor `d` (the fields `m`, `c` are not used). -/
def cexWalk (d : ℕ) (hd : ¬ 3 ∣ d) : Walk where
  p := 3
  a := 4
  d := d
  m := 3
  c := 1
  prime := Nat.prime_three
  one_le_a := by norm_num
  not_dvd_d := hd
  dvd_m := dvd_rfl

/-- The branches `(6, 3), (3, 1)`. -/
def cexA (d : ℕ) (hd : ¬ 3 ∣ d) : Branches (cexWalk d hd) :=
  ⟨2, ![6, 3], ![3, 1], by change ∀ i : Fin 2, 3 ∣ ![6, 3] i; decide⟩

/-- The branches `(3, 3), (3, 2)`. -/
def cexB (d : ℕ) (hd : ¬ 3 ∣ d) : Branches (cexWalk d hd) :=
  ⟨2, ![3, 3], ![3, 2], by change ∀ i : Fin 2, 3 ∣ ![3, 3] i; decide⟩

theorem not_condS_cexA (d : ℕ) (hd : ¬ 3 ∣ d) : ¬ (cexA d hd).CondS := fun h =>
  absurd (h ⟨0, show 0 < 2 by norm_num⟩ ⟨1, show 1 < 2 by norm_num⟩)
    (by change ¬ capVal 3 4 3 < capVal 3 4 6 + capVal 3 4 1; decide)

theorem not_condS_cexB (d : ℕ) (hd : ¬ 3 ∣ d) : ¬ (cexB d hd).CondS := fun h =>
  absurd (h ⟨0, show 0 < 2 by norm_num⟩ ⟨1, show 1 < 2 by norm_num⟩)
    (by change ¬ capVal 3 4 3 < capVal 3 4 3 + capVal 3 4 2; decide)

/-- `ν*(h) = min(h, 2) - 1` for both branch sets when `w = 1`. -/
theorem nuStar_cex {d : ℕ} {hd : ¬ 3 ∣ d} (B : Branches (cexWalk d hd)) (hq : B.q = 2)
    (hw : (cexWalk d hd).w = 1) (he : ∀ i, B.e i = 1) (hs : ∀ i, B.s i ≤ 1)
    (hs0 : B.s ⟨0, by omega⟩ = 1) (h : ℕ) : B.nuStar h = min h 2 - 1 := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by have := hs i; rw [he, hw]; omega
  · have := B.le_nuStar h ⟨0, by omega⟩
    rw [he, hs0, hw] at this
    exact this

theorem kStar_cex {d : ℕ} {hd : ¬ 3 ∣ d} (B : Branches (cexWalk d hd)) (hq : B.q = 2)
    (hw : (cexWalk d hd).w = 1) (he : ∀ i, B.e i = 1) (hs : ∀ i, B.s i ≤ 1)
    (hs0 : B.s ⟨0, by omega⟩ = 1) : B.kStar = 2 := by
  have h := B.nuStar_cex hq hw he hs hs0
  apply B.kStar_eq_two
  · rw [h]; change min 4 2 - 1 ≠ 0; decide
  · rw [h, h]; change min (min 4 2 - 1) 2 - 1 = 0; decide

theorem cexA_e (d : ℕ) (hd : ¬ 3 ∣ d) (i : Fin (cexA d hd).q) : (cexA d hd).e i = 1 := by
  revert i; change ∀ i : Fin 2, capVal 3 4 (![6, 3] i) = 1; decide

theorem cexB_e (d : ℕ) (hd : ¬ 3 ∣ d) (i : Fin (cexB d hd).q) : (cexB d hd).e i = 1 := by
  revert i; change ∀ i : Fin 2, capVal 3 4 (![3, 3] i) = 1; decide

theorem cexA_s (d : ℕ) (hd : ¬ 3 ∣ d) (i : Fin (cexA d hd).q) : (cexA d hd).s i ≤ 1 := by
  revert i; change ∀ i : Fin 2, capVal 3 4 (![3, 1] i) ≤ 1; decide

theorem cexB_s (d : ℕ) (hd : ¬ 3 ∣ d) (i : Fin (cexB d hd).q) : (cexB d hd).s i ≤ 1 := by
  revert i; change ∀ i : Fin 2, capVal 3 4 (![3, 2] i) ≤ 1; decide

theorem cexWalk_w_of_one (d : ℕ) (hd : ¬ 3 ∣ d) (h1 : ((d : ℕ) : ZMod (3 ^ 1)) = 1)
    (hv : capVal 3 4 (d - 1) = 1) : (cexWalk d hd).w = 1 := by
  have hL : (cexWalk d hd).L 1 = 1 := orderOf_eq_one_iff.mpr h1
  rw [Walk.w, hL, pow_one]
  exact hv

theorem cexWalk_w_five : (cexWalk 5 cex_hd5).w = 1 := by
  have hL : (cexWalk 5 cex_hd5).L 1 = 2 := by
    show orderOf ((5 : ℕ) : ZMod (3 ^ 1)) = 2
    exact orderOf_eq_prime (by decide) (by decide)
  rw [Walk.w, hL]
  decide

theorem cexWalk_ord_four : (cexWalk 4 cex_hd4).ord = 27 := by
  show orderOf ((4 : ℕ) : ZMod (3 ^ 4)) = 3 ^ 3
  exact orderOf_eq_prime_pow (by decide) (by decide)

theorem cexWalk_ord_seven : (cexWalk 7 cex_hd7).ord = 27 := by
  show orderOf ((7 : ℕ) : ZMod (3 ^ 4)) = 3 ^ 3
  exact orderOf_eq_prime_pow (by decide) (by decide)

theorem cexWalk_ord_five : (cexWalk 5 cex_hd5).ord = 54 := by
  show orderOf ((5 : ℕ) : ZMod (3 ^ 4)) = 54
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩

/-- The witness inequality for `not_index_two` (entry `0` of the indicator of `0`). -/
abbrev CexWitness {d : ℕ} {hd : ¬ 3 ∣ d} (B : Branches (cexWalk d hd)) (dinv L : ℕ) : Prop :=
  entryL (cexWalk d hd).N dinv B.m B.c 0 (2 * L + 1) 0 +
      2 * 3 * entryL (cexWalk d hd).N dinv B.m B.c 0 L 0 +
      entryL (cexWalk d hd).N dinv B.m B.c 0 1 0 ≠
    3 * entryL (cexWalk d hd).N dinv B.m B.c 0 (2 * L) 0 +
      2 * entryL (cexWalk d hd).N dinv B.m B.c 0 (L + 1) 0 +
      3 * entryL (cexWalk d hd).N dinv B.m B.c 0 0 0

theorem not_index_two {d : ℕ} {hd : ¬ 3 ∣ d} (B : Branches (cexWalk d hd)) (hq : B.q = 2)
    {dinv L : ℕ} (hinv : ((cexWalk d hd).d : ZMod (cexWalk d hd).N) * (dinv : ZMod _) = 1)
    (hL : (cexWalk d hd).ord = L)
    (hw : CexWitness B dinv L) :
    (B.Pm ℂ 1 1 - B.Wt (1 : ℂ) 1 • 1) * B.Dm 1 1 ^ 2 ≠ 0 := by
  rw [Wt_one, Dm_one, hL]
  have hq' : (B.q : ℂ) + 1 = ((3 : ℕ) : ℂ) := by rw [hq]; norm_num
  rw [hq']
  exact B.apply_sq_ne_zero ℂ (inv_d_eq hinv) 3 L hw

/-- The statement of the counterexample for one branch set `B`. -/
def CexStatement {d : ℕ} {hd : ¬ 3 ∣ d} (B : Branches (cexWalk d hd)) : Prop :=
  ¬ B.CondS ∧ B.kStar = 2 ∧ (B.Pm ℂ 1 1 - B.Wt (1 : ℂ) 1 • 1) * B.Dm 1 1 ^ 2 ≠ 0 ∧
    (B.Pm ℂ 1 1 - B.Wt (1 : ℂ) 1 • 1) * B.Dm 1 1 ^ 3 = 0

/-- The index is at most `3`, by the weak bound `D(V_h) ⊆ V_{ν°(h)}` of Section 6
(`ν°` sends `4 ↦ 2 ↦ 1 ↦ 0`), for all weights and every commutative ring. -/
theorem index_three_cex {d : ℕ} {hd : ¬ 3 ∣ d} (B : Branches (cexWalk d hd)) (hq : B.q = 2)
    (hw : (cexWalk d hd).w = 1) (he : ∀ i, B.e i = 1) (hs : ∀ i, B.s i ≤ 1)
    (hs0 : B.s ⟨0, by omega⟩ = 1) (R : Type*) [CommRing R] (ω₀ : R) (ω : Fin B.q → R) :
    (B.Pm R ω₀ ω - B.Wt ω₀ ω • 1) *
      (B.Pm R ω₀ ω ^ (cexWalk d hd).ord - ω₀ ^ (cexWalk d hd).ord • 1) ^ 3 = 0 := by
  have hnu := B.nuStar_cex hq hw he hs hs0
  have hw' := B.nuWeak_of_e_one (by omega) he
  refine B.annihilate_weak_odd (show (3 : ℕ) ≠ 2 by decide) R ω₀ ω ?_
  have ha : (cexWalk d hd).a = 4 := rfl
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hw', hnu, ha]
  decide

theorem cex_witness_4A : CexWitness (cexA 4 cex_hd4) 61 27 := by decide +kernel

theorem cex_witness_4B : CexWitness (cexB 4 cex_hd4) 61 27 := by decide +kernel

theorem cex_witness_5A : CexWitness (cexA 5 cex_hd5) 65 54 := by decide +kernel

theorem cex_witness_5B : CexWitness (cexB 5 cex_hd5) 65 54 := by decide +kernel

theorem cex_witness_7A : CexWitness (cexA 7 cex_hd7) 58 27 := by decide +kernel

theorem cex_witness_7B : CexWitness (cexB 7 cex_hd7) 58 27 := by decide +kernel

/-- **Remark after Proposition 6.1 ((S) cannot be dropped).** For `p = 3`, `a = 4`,
`d ∈ {4, 5, 7}` and the branches `(6,3), (3,1)` or `(3,3), (3,2)` (all weights `1`), (S) fails
and `k* = 2`, but the index is exactly `3`: `(P - W) D^2 ≠ 0` and `(P - W) D^3 = 0`. -/
theorem counterexamples :
    CexStatement (cexA 4 cex_hd4) ∧ CexStatement (cexB 4 cex_hd4) ∧
    CexStatement (cexA 5 cex_hd5) ∧ CexStatement (cexB 5 cex_hd5) ∧
    CexStatement (cexA 7 cex_hd7) ∧ CexStatement (cexB 7 cex_hd7) := by
  have hw4 := cexWalk_w_of_one 4 cex_hd4 (by decide) (by decide)
  have hw5 := cexWalk_w_five
  have hw7 := cexWalk_w_of_one 7 cex_hd7 (by decide) (by decide)
  have hinv4 : ((4 : ℕ) : ZMod (3 ^ 4)) * ((61 : ℕ) : ZMod (3 ^ 4)) = 1 := by decide
  have hinv5 : ((5 : ℕ) : ZMod (3 ^ 4)) * ((65 : ℕ) : ZMod (3 ^ 4)) = 1 := by decide
  have hinv7 : ((7 : ℕ) : ZMod (3 ^ 4)) * ((58 : ℕ) : ZMod (3 ^ 4)) = 1 := by decide
  exact ⟨⟨not_condS_cexA _ _, kStar_cex _ rfl hw4 (cexA_e _ _) (cexA_s _ _) (by decide),
      not_index_two _ rfl hinv4 cexWalk_ord_four cex_witness_4A,
      index_three_cex _ rfl hw4 (cexA_e _ _) (cexA_s _ _) (by decide) ℂ 1 1⟩,
    ⟨not_condS_cexB _ _, kStar_cex _ rfl hw4 (cexB_e _ _) (cexB_s _ _) (by decide),
      not_index_two _ rfl hinv4 cexWalk_ord_four cex_witness_4B,
      index_three_cex _ rfl hw4 (cexB_e _ _) (cexB_s _ _) (by decide) ℂ 1 1⟩,
    ⟨not_condS_cexA _ _, kStar_cex _ rfl hw5 (cexA_e _ _) (cexA_s _ _) (by decide),
      not_index_two _ rfl hinv5 cexWalk_ord_five cex_witness_5A,
      index_three_cex _ rfl hw5 (cexA_e _ _) (cexA_s _ _) (by decide) ℂ 1 1⟩,
    ⟨not_condS_cexB _ _, kStar_cex _ rfl hw5 (cexB_e _ _) (cexB_s _ _) (by decide),
      not_index_two _ rfl hinv5 cexWalk_ord_five cex_witness_5B,
      index_three_cex _ rfl hw5 (cexB_e _ _) (cexB_s _ _) (by decide) ℂ 1 1⟩,
    ⟨not_condS_cexA _ _, kStar_cex _ rfl hw7 (cexA_e _ _) (cexA_s _ _) (by decide),
      not_index_two _ rfl hinv7 cexWalk_ord_seven cex_witness_7A,
      index_three_cex _ rfl hw7 (cexA_e _ _) (cexA_s _ _) (by decide) ℂ 1 1⟩,
    ⟨not_condS_cexB _ _, kStar_cex _ rfl hw7 (cexB_e _ _) (cexB_s _ _) (by decide),
      not_index_two _ rfl hinv7 cexWalk_ord_seven cex_witness_7B,
      index_three_cex _ rfl hw7 (cexB_e _ _) (cexB_s _ _) (by decide) ℂ 1 1⟩⟩

end Counterexample

end Branches

end AffineWalk
