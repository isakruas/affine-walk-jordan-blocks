/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  Section 4 of the paper, the explicit witnesses of the lower bound: the leading term (4) of
  `D^K` on `V_{a'}`, Lemma 4.1 (digits), Theorem 4.2 (explicit integer-valued witness),
  Proposition 4.3 (the case `c ≡ 0`) and Remark 4.6 (character and real witnesses).
-/
import AffineWalk.Spaces
import AffineWalk.Rings
import AffineWalk.Lifting

namespace AffineWalk

namespace Walk

open Finset

variable (W : Walk)

/-! ### The leading term, eq. (4) -/

section Ring

variable (R : Type*) [CommRing R]

/-- The one-letter part `D_1 = Ψ_1(L)` of `D = ∑_{j ≥ 1} D_j`, `D_j = Ψ_j(L)`. -/
noncomputable def D1 : Module.End R (ZMod W.N → R) := W.Psi R 1 W.ord

theorem Psi_one_apply (t : ℕ) (f : ZMod W.N → R) (r : ZMod W.N) :
    W.Psi R 1 t f r =
      ∑ t' ∈ range t, f ((W.m : ZMod W.N) * r + (W.d : ZMod W.N) ^ t' * W.c) := by
  induction t with
  | zero => rw [W.Psi_succ_zero]; simp
  | succ t ih =>
    rw [W.Psi_succ_succ, LinearMap.add_apply, Pi.add_apply, ih, W.Psi_zero_left, one_mul,
      sum_range_succ, Xg_apply]

/-- `D_1 f (r) = ∑_{t < L} f(m r + d^t c)`. -/
theorem D1_apply (f : ZMod W.N → R) (r : ZMod W.N) :
    W.D1 R f r = ∑ t ∈ range W.ord, f ((W.m : ZMod W.N) * r + (W.d : ZMod W.N) ^ t * W.c) :=
  W.Psi_one_apply R W.ord f r

/-- The closed form of `D_1^K`, second half of eq. (4):
`D_1^K f (r) = ∑_{t ∈ {0,…,L-1}^K} f(m^K r + c ∑_{i<K} m^i d^{t_i})`. (The paper sums over
`y ∈ Δ^K`, `Δ = ⟨d⟩`; `t ↦ d^t` is a bijection `{0,…,L-1} → Δ`.) -/
theorem D1_pow_apply (K : ℕ) (f : ZMod W.N → R) (r : ZMod W.N) :
    (W.D1 R ^ K) f r = ∑ t : Fin K → Fin W.ord,
      f ((W.m : ZMod W.N) ^ K * r +
        (W.c : ZMod W.N) * ∑ i : Fin K, (W.m : ZMod W.N) ^ (i : ℕ) *
          (W.d : ZMod W.N) ^ (t i : ℕ)) := by
  induction K generalizing f with
  | zero => simp
  | succ K ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    simp only [D1_apply]
    simp only [Finset.sum_range]
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin W.ord)
      (fun x => f ((W.m : ZMod W.N) ^ (K + 1) * r + (W.c : ZMod W.N) *
        ∑ i : Fin (K + 1), (W.m : ZMod W.N) ^ (i : ℕ) *
          (W.d : ZMod W.N) ^ ((Fin.consEquiv (fun _ => Fin W.ord) x) i : ℕ))) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, one_mul]
    congr 1
    simp only [pow_succ, mul_sum, mul_add]
    have : ∀ i : Fin K, (W.m : ZMod W.N) * ((W.c : ZMod W.N) * ((W.m : ZMod W.N) ^ (i : ℕ) *
        (W.d : ZMod W.N) ^ (u i : ℕ))) = (W.c : ZMod W.N) * ((W.m : ZMod W.N) ^ (i : ℕ) *
        (W.m : ZMod W.N) * (W.d : ZMod W.N) ^ (u i : ℕ)) := fun i => by ring
    simp only [this]
    ring

theorem D1_pow_mem_V : ∀ (k : ℕ) {h : ℕ} {f : ZMod W.N → R}, f ∈ W.V R h →
    (W.D1 R ^ k) f ∈ W.V R (h - k * W.e)
  | 0, h, f, hf => by simpa using hf
  | k + 1, h, f, hf => by
    rw [pow_succ', mul_apply_eq_comp]
    have h1 := W.Psi_mem_V R 1 W.ord (h - k * W.e) (D1_pow_mem_V k hf)
    rwa [one_mul, Nat.sub_sub, ← Nat.succ_mul] at h1

/-- `D - D_1 = ∑_{j ≥ 2} D_j` maps `V_h` into `V_{h - 2e}`. -/
theorem D_sub_D1_mem_V {h : ℕ} {f : ZMod W.N → R} (hf : f ∈ W.V R h) :
    (W.D R - W.D1 R) f ∈ W.V R (h - 2 * W.e) := by
  obtain ⟨L', hL'⟩ : ∃ L', W.ord = L' + 1 := ⟨W.ord - 1, by have := W.L_pos W.a; unfold ord; omega⟩
  rw [W.D_eq_sum_Psi, D1, hL', sum_range_succ', zero_add, add_sub_cancel_right,
    LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => W.V_mono R ?_ (W.Psi_mem_V R (j + 1 + 1) _ h hf)
  have : 2 * W.e ≤ (j + 1 + 1) * W.e := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Eq. (4), first half, in the general form `D^k f - D_1^k f ∈ V_{h - (k+1) e}` for
`f ∈ V_h`: every word of `D^k` other than `D_1^k` has total degree `≥ k + 1`. -/
theorem D_pow_sub_D1_pow_mem_V : ∀ (k : ℕ) {h : ℕ} {f : ZMod W.N → R}, f ∈ W.V R h →
    (W.D R ^ k) f - (W.D1 R ^ k) f ∈ W.V R (h - (k + 1) * W.e)
  | 0, h, f, _ => by simp
  | k + 1, h, f, hf => by
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    have heq : W.D R ((W.D R ^ k) f) - W.D1 R ((W.D1 R ^ k) f) =
        W.D R ((W.D R ^ k) f - (W.D1 R ^ k) f) + (W.D R - W.D1 R) ((W.D1 R ^ k) f) := by
      rw [map_sub, LinearMap.sub_apply]
      abel
    rw [heq]
    have h1 := W.D_mem_V R (D_pow_sub_D1_pow_mem_V k hf)
    have h2 := W.D_sub_D1_mem_V R (W.D1_pow_mem_V R k hf)
    have e1 : h - (k + 1) * W.e - W.e = h - (k + 1 + 1) * W.e := by
      rw [Nat.sub_sub, ← Nat.succ_mul]
    have e2 : h - k * W.e - 2 * W.e = h - (k + 1 + 1) * W.e := by
      rw [Nat.sub_sub]
      congr 1
      ring
    rw [e1] at h1
    rw [e2] at h2
    exact Submodule.add_mem _ h1 h2

/-- Eq. (4): for `f ∈ V_{a'}` and `K = κ - 1`, `D^K f - D_1^K f ∈ V_{a' - (K+1) e} = V_0`, i.e.
`D^K f = D_1^K f + const` (over every commutative ring). -/
theorem eq_leading {f : ZMod W.N → R} (hf : f ∈ W.V R W.a') :
    ∃ z : R, (W.D R ^ (W.kappa - 1)) f = (W.D1 R ^ (W.kappa - 1)) f + fun _ => z := by
  have h := W.D_pow_sub_D1_pow_mem_V R (W.kappa - 1) hf
  have hk : W.kappa - 1 + 1 = W.kappa := Nat.sub_add_cancel W.one_le_kappa
  rw [hk, Nat.sub_eq_zero_of_le W.le_kappa_mul] at h
  obtain ⟨z, hz⟩ := (W.mem_V_zero R).mp h
  exact ⟨z, by rw [← hz]; abel⟩

end Ring

/-! ### Characters, Gauss periods and non-constancy -/

/-- The Gauss period `G_M(z) = ∑_{t<M} exp(2πi z d^t / N)`. -/
noncomputable def gaussPeriod (M : ℕ) (z : ZMod W.N) : ℂ :=
  ∑ t ∈ range M, W.ee (z * (W.d : ZMod W.N) ^ t)

theorem gaussPeriod_zero (M : ℕ) : W.gaussPeriod M 0 = M := by
  simp [gaussPeriod]

private theorem ee_sum_witness {ι : Type*} (s : Finset ι) (g : ι → ZMod W.N) :
    W.ee (∑ i ∈ s, g i) = ∏ i ∈ s, W.ee (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, W.ee_add, ih]

/-- Eq. (4) on a character: `D_1^K χ_ξ = (∏_{i<K} G_L(m^i ξ c)) χ_{m^K ξ}`. -/
theorem D1_pow_chi (K : ℕ) (ξ : ZMod W.N) :
    (W.D1 ℂ ^ K) (W.chi ξ) = (∏ i ∈ range K,
      W.gaussPeriod W.ord ((W.m : ZMod W.N) ^ i * ξ * W.c)) • W.chi ((W.m : ZMod W.N) ^ K * ξ) := by
  funext r
  rw [W.D1_pow_apply, Pi.smul_apply, smul_eq_mul]
  have key : ∀ t : Fin K → Fin W.ord, W.chi ξ ((W.m : ZMod W.N) ^ K * r + (W.c : ZMod W.N) *
      ∑ i : Fin K, (W.m : ZMod W.N) ^ (i : ℕ) * (W.d : ZMod W.N) ^ (t i : ℕ)) =
      W.chi ((W.m : ZMod W.N) ^ K * ξ) r * ∏ i : Fin K,
        W.ee ((W.m : ZMod W.N) ^ (i : ℕ) * ξ * W.c * (W.d : ZMod W.N) ^ (t i : ℕ)) := by
    intro t
    rw [chi_apply, chi_apply, ← ee_sum_witness, ← W.ee_add]
    congr 1
    rw [mul_add, mul_sum, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring
  simp only [key, ← mul_sum]
  rw [mul_comm]
  congr 1
  rw [← Fintype.prod_sum (fun (i : Fin K) (u : Fin W.ord) =>
    W.ee ((W.m : ZMod W.N) ^ (i : ℕ) * ξ * W.c * (W.d : ZMod W.N) ^ (u : ℕ))), prod_range]
  refine prod_congr rfl fun i _ => ?_
  rw [gaussPeriod, sum_range]

/-- A non-zero multiple of a non-trivial character is not constant. -/
theorem smul_chi_not_const {θ : ZMod W.N} (hθ : θ ≠ 0) {α : ℂ} (hα : α ≠ 0) :
    ¬ ∃ z : ℂ, α • W.chi θ = fun _ => z := by
  rintro ⟨z, hz⟩
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  simp only [Pi.smul_apply, chi_apply, mul_zero, ee_zero, smul_eq_mul, mul_one] at h0 h1
  rw [← h0] at h1
  exact hθ ((W.ee_eq_one_iff θ).mp (mul_left_cancel₀ hα (h1.trans (mul_one α).symm)))

private theorem repr_chi_witness (φ : ZMod W.N) :
    W.chiBasis.repr (W.chi φ) = Finsupp.single φ 1 := by
  rw [← W.chiBasis_apply, Module.Basis.repr_self]

/-- The real part of `α χ_θ` is not constant if `θ ≠ 0`, `α ≠ 0`, and `-θ ≠ θ` or `Re α ≠ 0`
(the characters `χ_θ`, `χ_{-θ}`, `χ_0` are linearly independent). -/
theorem re_smul_chi_not_const {θ : ZMod W.N} (hθ : θ ≠ 0) {α : ℂ} (hα : α ≠ 0)
    (h : -θ ≠ θ ∨ α.re ≠ 0) : ¬ ∃ z : ℝ, ∀ r, (α * W.chi θ r).re = z := by
  rintro ⟨z, hz⟩
  have key : α • W.chi θ + (starRingEnd ℂ α) • W.chi (-θ) = ((2 * z : ℝ) : ℂ) • W.chi 0 := by
    funext r
    have hconj : W.chi (-θ) r = starRingEnd ℂ (W.chi θ r) := by
      rw [chi_apply, chi_apply, neg_mul]
      exact AddChar.map_neg_eq_conj _ _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hconj, ← map_mul, Complex.add_conj]
    rw [hz r, chi_apply, zero_mul, ee_zero, mul_one]
  have hc := congrArg (fun g => W.chiBasis.repr g θ) key
  simp only [map_add, map_smul, repr_chi_witness, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, Ne.symm hθ, ↓reduceIte, mul_zero, mul_one] at hc
  by_cases hneg : -θ = θ
  · simp only [hneg, ↓reduceIte, mul_one, Complex.add_conj] at hc
    have h2 : α.re = 0 :=
      (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp hc)).resolve_left two_ne_zero
    rcases h with h | h
    · exact h hneg
    · exact h h2
  · simp only [hneg, ↓reduceIte, mul_zero, add_zero] at hc
    exact hα hc

theorem chi_not_const {θ : ZMod W.N} (hθ : θ ≠ 0) : ¬ ∃ z : ℂ, W.chi θ = fun _ => z := by
  rintro ⟨z, hz⟩
  exact W.smul_chi_not_const hθ one_ne_zero ⟨z, by rw [one_smul, hz]⟩

/-- For odd `p`, `Re (α χ_θ)` is not constant for `θ ≠ 0` and `α ≠ 0` (Remark 4.6): `χ_θ` and
`χ_{-θ}` are distinct non-trivial characters, as `2θ ≠ 0`. -/
theorem re_smul_chi_not_const_of_odd (hp : W.p ≠ 2) {θ : ZMod W.N} (hθ : θ ≠ 0) {α : ℂ}
    (hα : α ≠ 0) : ¬ ∃ z : ℝ, ∀ r, (α * W.chi θ r).re = z := by
  refine W.re_smul_chi_not_const hθ hα (Or.inl fun h => hθ ?_)
  have h2 : IsUnit ((2 : ℕ) : ZMod W.N) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two W.prime).mpr (Ne.symm hp))
  have h3 : ((2 : ℕ) : ZMod W.N) * θ = 0 := by
    push_cast
    rw [two_mul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel θ
  exact (h2.mul_right_eq_zero).mp h3

private theorem P_sub_two_apply_eq_zero_iff_witness {R : Type*} [CommRing R] (φ : R →+* ℂ)
    (hφ : Function.Injective φ) (g : ZMod W.N → R) :
    (W.P R - 2) g = 0 ↔ ∃ z : R, g = fun _ => z := by
  rw [← W.P_eq_two_smul_iff_of_injective φ hφ, LinearMap.sub_apply, sub_eq_zero,
    show (2 : Module.End R (ZMod W.N → R)) = (2 : R) • 1 by rw [two_smul, one_add_one_eq_two],
    LinearMap.smul_apply, one_apply_eq_self]

/-- Real parts commute with `D_1^K`. -/
theorem D1_pow_re (K : ℕ) (f : ZMod W.N → ℂ) :
    (W.D1 ℝ ^ K) (fun r => (f r).re) = fun r => ((W.D1 ℂ ^ K) f r).re := by
  funext r
  rw [W.D1_pow_apply, W.D1_pow_apply, Complex.re_sum]

/-- Eq. (4) on a character `χ_ξ ∈ V_{a'}`:
`D^K χ_ξ = (∏_{i<K} G_L(m^i ξ c)) χ_{m^K ξ} + const`, `K = κ - 1`. -/
theorem D_pow_chi {ξ : ZMod W.N} (hξ : W.a - W.a' ≤ W.v ξ) :
    ∃ z : ℂ, (W.D ℂ ^ (W.kappa - 1)) (W.chi ξ) = (∏ i ∈ range (W.kappa - 1),
      W.gaussPeriod W.ord ((W.m : ZMod W.N) ^ i * ξ * W.c)) •
        W.chi ((W.m : ZMod W.N) ^ (W.kappa - 1) * ξ) + fun _ => z := by
  obtain ⟨z, hz⟩ := W.eq_leading ℂ ((W.chi_mem_V_iff W.a'_le ξ).mpr hξ)
  exact ⟨z, by rw [hz, W.D1_pow_chi]⟩

/-- If `v(ξ) = a - a'`, then `m^K ξ ≠ 0` for `K = κ - 1`, as `K e < a'`. -/
theorem m_pow_mul_ne_zero {ξ : ZMod W.N} (hξ : W.v ξ = W.a - W.a') :
    (W.m : ZMod W.N) ^ (W.kappa - 1) * ξ ≠ 0 := by
  intro h
  have h1 := (W.lt_kappa_iff (W.kappa - 1)).mp (by have := W.one_le_kappa; omega)
  have h2 := (W.v_eq_a_iff _).mpr h
  rw [W.v_m_pow_mul, hξ] at h2
  have := W.a'_le
  omega

/-- A character witness gives `(P - 2) D^K ≠ 0` over `ℂ`. -/
private theorem complex_witness {ξ : ZMod W.N} (hξ : W.v ξ = W.a - W.a')
    (hG : ∏ i ∈ range (W.kappa - 1), W.gaussPeriod W.ord ((W.m : ZMod W.N) ^ i * ξ * W.c) ≠ 0) :
    (W.P ℂ - 2) * W.D ℂ ^ (W.kappa - 1) ≠ 0 := by
  intro h
  obtain ⟨z0, hz0⟩ := (W.P_sub_two_mul_eq_zero_iff (RingHom.id ℂ) Function.injective_id _).mp h
    (W.chi ξ)
  obtain ⟨z1, hz1⟩ := W.D_pow_chi (le_of_eq hξ.symm)
  refine W.smul_chi_not_const (W.m_pow_mul_ne_zero hξ) hG ⟨z0 - z1, ?_⟩
  rw [hz1] at hz0
  funext r
  have := congrFun hz0 r
  simp only [Pi.add_apply] at this
  rw [← this]
  ring

/-- A real-part witness gives `(P - 2) D^K (Re χ_ξ) ≠ 0` over `ℝ`. -/
private theorem real_witness {ξ : ZMod W.N} (hξ : W.a - W.a' ≤ W.v ξ)
    (h : ¬ ∃ z : ℝ, ∀ r, ((∏ i ∈ range (W.kappa - 1),
      W.gaussPeriod W.ord ((W.m : ZMod W.N) ^ i * ξ * W.c)) *
        W.chi ((W.m : ZMod W.N) ^ (W.kappa - 1) * ξ) r).re = z) :
    (W.P ℝ - 2) ((W.D ℝ ^ (W.kappa - 1)) fun r => (W.chi ξ r).re) ≠ 0 := by
  intro h0
  obtain ⟨z0, hz0⟩ := (W.P_sub_two_apply_eq_zero_iff_witness Complex.ofRealHom
    Complex.ofReal_injective _).mp h0
  have hmem : (fun r => (W.chi ξ r).re) ∈ W.V ℝ W.a' := by
    have hc := (W.chi_mem_V_iff W.a'_le ξ).mpr hξ
    intro r t
    show (W.chi ξ _).re = (W.chi ξ r).re
    rw [hc r t]
  obtain ⟨z1, hz1⟩ := W.eq_leading ℝ hmem
  refine h ⟨z0 - z1, fun r => ?_⟩
  rw [hz1, W.D1_pow_re, W.D1_pow_chi] at hz0
  have := congrFun hz0 r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [← this]
  ring

/-! ### Proposition 4.3 (the case `c ≡ 0`) -/

/-- If `s = a` then `c ≡ 0 (mod N)`. -/
theorem c_eq_zero_of_s_eq_a (hs : W.s = W.a) : (W.c : ZMod W.N) = 0 :=
  (W.v_eq_a_iff _).mp (by rw [W.v_c, hs])

/-- If `s = a`, then `a' = a`, so `κ = ⌈a/e⌉`. -/
theorem kappa_of_s_eq_a (hs : W.s = W.a) : W.kappa = (W.a + W.e - 1) / W.e := by
  have : W.a' = W.a := by
    unfold a'
    rw [hs]
    exact min_eq_left (Nat.le_add_left _ _)
  rw [kappa, this]

/-- If `s = a` and `e < a`, then `κ ≥ 2`. -/
theorem two_le_kappa_of_s_eq_a (hs : W.s = W.a) (he : W.e < W.a) : 2 ≤ W.kappa := by
  have : W.a' = W.a := by
    unfold a'
    rw [hs]
    exact min_eq_left (Nat.le_add_left _ _)
  have := (W.lt_kappa_iff 1).mpr (by rw [one_mul, this]; exact he)
  omega

/-- Proposition 4.3, first claim (valid for every `ξ`): if `s = a` then
`D^K χ_ξ = L^K χ_{m^K ξ} + const`, `K = κ - 1`. -/
theorem czero_D_pow_chi (hs : W.s = W.a) (ξ : ZMod W.N) :
    ∃ z : ℂ, (W.D ℂ ^ (W.kappa - 1)) (W.chi ξ) =
      ((W.ord : ℂ) ^ (W.kappa - 1)) • W.chi ((W.m : ZMod W.N) ^ (W.kappa - 1) * ξ) +
        fun _ => z := by
  have ha : W.a - W.a' ≤ W.v ξ := by have := W.a'_le; unfold a'; rw [hs]; omega
  obtain ⟨z, hz⟩ := W.D_pow_chi ha
  refine ⟨z, ?_⟩
  rw [hz, W.c_eq_zero_of_s_eq_a hs]
  simp only [mul_zero, gaussPeriod_zero, prod_const, card_range]

theorem v_of_s_eq_a_of_isUnit (hs : W.s = W.a) {ξ : ZMod W.N} (hξ : IsUnit ξ) :
    W.v ξ = W.a - W.a' := by
  rw [W.v_of_isUnit hξ]
  unfold a'
  rw [hs]
  omega

/-- Proposition 4.3, second claim: if `s = a`, `e < a` and `ξ` is a unit, `χ_{m^K ξ}` is not
constant. -/
theorem czero_chi_not_const (hs : W.s = W.a) {ξ : ZMod W.N} (hξ : IsUnit ξ) :
    ¬ ∃ z : ℂ, W.chi ((W.m : ZMod W.N) ^ (W.kappa - 1) * ξ) = fun _ => z :=
  W.chi_not_const (W.m_pow_mul_ne_zero (W.v_of_s_eq_a_of_isUnit hs hξ))

private theorem ord_pow_ne_zero (K : ℕ) : ((W.ord : ℂ) ^ K) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (W.L_pos W.a).ne')

/-- Proposition 4.3, third claim: if `s = a` then `(P - 2) D^K ≠ 0` (over `ℂ`, every prime). -/
theorem czero_P_sub_two_mul_D_pow_ne_zero (hs : W.s = W.a) :
    (W.P ℂ - 2) * W.D ℂ ^ (W.kappa - 1) ≠ 0 := by
  have hξ := W.v_of_s_eq_a_of_isUnit hs isUnit_one
  refine W.complex_witness hξ ?_
  rw [W.c_eq_zero_of_s_eq_a hs]
  simp only [mul_zero, gaussPeriod_zero, prod_const, card_range]
  exact W.ord_pow_ne_zero _

/-- Proposition 4.3, last claim: if `s = a` and `ξ` is a unit, the real part of `χ_ξ`,
`r ↦ cos(2π ξ r / N)`, is a real witness: `(P - 2) D^K (Re χ_ξ) ≠ 0` over `ℝ` (every prime). -/
theorem czero_real_witness (hs : W.s = W.a) {ξ : ZMod W.N} (hξ : IsUnit ξ) :
    (W.P ℝ - 2) ((W.D ℝ ^ (W.kappa - 1)) fun r => (W.chi ξ r).re) ≠ 0 := by
  have hv := W.v_of_s_eq_a_of_isUnit hs hξ
  refine W.real_witness (le_of_eq hv.symm) ?_
  rw [W.c_eq_zero_of_s_eq_a hs]
  simp only [mul_zero, gaussPeriod_zero, prod_const, card_range]
  refine W.re_smul_chi_not_const (W.m_pow_mul_ne_zero hv) (W.ord_pow_ne_zero _) (Or.inr ?_)
  rw [← Nat.cast_pow, Complex.natCast_re]
  exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (W.L_pos W.a).ne')

/-- Proposition 4.3 (the case `c ≡ 0`), all claims together: let `p` be any prime, `s = a` and
`e < a`, so `κ = ⌈a/e⌉ ≥ 2`, and `K = κ - 1`. For a unit `ξ`,
`D^K χ_ξ = L^K χ_{m^K ξ} + const`, `χ_{m^K ξ}` is not constant, `(P - 2) D^K ≠ 0`, and the real
part of `χ_ξ` is a real witness. -/
theorem prop_czero (hs : W.s = W.a) (he : W.e < W.a) {ξ : ZMod W.N} (hξ : IsUnit ξ) :
    W.kappa = (W.a + W.e - 1) / W.e ∧ 2 ≤ W.kappa ∧
    (∃ z : ℂ, (W.D ℂ ^ (W.kappa - 1)) (W.chi ξ) =
      ((W.ord : ℂ) ^ (W.kappa - 1)) • W.chi ((W.m : ZMod W.N) ^ (W.kappa - 1) * ξ) +
        fun _ => z) ∧
    (¬ ∃ z : ℂ, W.chi ((W.m : ZMod W.N) ^ (W.kappa - 1) * ξ) = fun _ => z) ∧
    (W.P ℂ - 2) * W.D ℂ ^ (W.kappa - 1) ≠ 0 ∧
    (W.P ℝ - 2) ((W.D ℝ ^ (W.kappa - 1)) fun r => (W.chi ξ r).re) ≠ 0 :=
  ⟨W.kappa_of_s_eq_a hs, W.two_le_kappa_of_s_eq_a hs he, W.czero_D_pow_chi hs ξ,
    W.czero_chi_not_const hs hξ, W.czero_P_sub_two_mul_D_pow_ne_zero hs,
    W.czero_real_witness hs hξ⟩

/-! ### Remark 4.6 (character witnesses) -/

/-- The factors of the leading coefficient in Remark 4.6 do not vanish: for `v(ξ) = a - a'`,
`G_L(m^i ξ c) ≠ 0` (Lemma 4.4). -/
theorem gaussPeriod_ne_zero_of_v {ξ : ZMod W.N} (hξ : W.v ξ = W.a - W.a') (i : ℕ) :
    W.gaussPeriod W.ord ((W.m : ZMod W.N) ^ i * ξ * W.c) ≠ 0 := by
  refine W.gauss_sum_ne_zero _ (W.L_pos W.a) (W.L_dvd_L W.one_le_a) ?_
  rw [W.v_mul, W.v_m_pow_mul, W.v_c, hξ]
  have h1 := W.a'_le
  have h2 : W.a' ≤ W.w + W.s := min_le_right _ _
  omega

theorem prod_gaussPeriod_ne_zero {ξ : ZMod W.N} (hξ : W.v ξ = W.a - W.a') (K : ℕ) :
    ∏ i ∈ range K, W.gaussPeriod W.ord ((W.m : ZMod W.N) ^ i * ξ * W.c) ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => W.gaussPeriod_ne_zero_of_v hξ i

/-- Remark 4.6 (second proof of the lower bound). Let `v(ξ) = a - a'` and `K = κ - 1`. Then
`D^K χ_ξ = (∏_{i<K} G_L(m^i ξ c)) χ_{m^K ξ} + const`, every factor `G_L(m^i ξ c)` is non-zero,
`χ_{m^K ξ}` is not constant, and hence `(P - 2) D^K ≠ 0` (over `ℂ`). The remark assumes `s < a`;
the argument, and this statement, need no assumption on `s` (nor on `p`). -/
theorem rem_gauss {ξ : ZMod W.N} (hξ : W.v ξ = W.a - W.a') :
    (∃ z : ℂ, (W.D ℂ ^ (W.kappa - 1)) (W.chi ξ) = (∏ i ∈ range (W.kappa - 1),
      W.gaussPeriod W.ord ((W.m : ZMod W.N) ^ i * ξ * W.c)) •
        W.chi ((W.m : ZMod W.N) ^ (W.kappa - 1) * ξ) + fun _ => z) ∧
    (∀ i, W.gaussPeriod W.ord ((W.m : ZMod W.N) ^ i * ξ * W.c) ≠ 0) ∧
    (¬ ∃ z : ℂ, W.chi ((W.m : ZMod W.N) ^ (W.kappa - 1) * ξ) = fun _ => z) ∧
    (W.P ℂ - 2) * W.D ℂ ^ (W.kappa - 1) ≠ 0 :=
  ⟨W.D_pow_chi (le_of_eq hξ.symm), W.gaussPeriod_ne_zero_of_v hξ,
    W.chi_not_const (W.m_pow_mul_ne_zero hξ),
    W.complex_witness hξ (W.prod_gaussPeriod_ne_zero hξ _)⟩

/-- Remark 4.6, odd `p`: for `v(ξ) = a - a'` and every `α ≠ 0`, `Re (α χ_{m^K ξ})` is not
constant. -/
theorem rem_gauss_re_not_const (hp : W.p ≠ 2) {ξ : ZMod W.N} (hξ : W.v ξ = W.a - W.a') {α : ℂ}
    (hα : α ≠ 0) :
    ¬ ∃ z : ℝ, ∀ r, (α * W.chi ((W.m : ZMod W.N) ^ (W.kappa - 1) * ξ) r).re = z :=
  W.re_smul_chi_not_const_of_odd hp (W.m_pow_mul_ne_zero hξ) hα

/-- Remark 4.6, odd `p`: for `v(ξ) = a - a'`, `Re χ_ξ` is a real witness:
`(P - 2) D^K (Re χ_ξ) ≠ 0` over `ℝ`. -/
theorem rem_gauss_real_witness (hp : W.p ≠ 2) {ξ : ZMod W.N} (hξ : W.v ξ = W.a - W.a') :
    (W.P ℝ - 2) ((W.D ℝ ^ (W.kappa - 1)) fun r => (W.chi ξ r).re) ≠ 0 :=
  W.real_witness (le_of_eq hξ.symm)
    (W.rem_gauss_re_not_const hp hξ (W.prod_gaussPeriod_ne_zero hξ _))

/-- `Re χ_{p^(a-a')}(r) = cos(2π p^(a-a') r / p^a)`. -/
theorem re_chi_xi (r : ZMod W.N) :
    (W.chi W.xi r).re =
      Real.cos (2 * Real.pi * ((W.p : ℝ) ^ (W.a - W.a') * r.val) / (W.p : ℝ) ^ W.a) := by
  have hr : W.xi * r = (((W.p ^ (W.a - W.a') * r.val : ℕ) : ℤ) : ZMod W.N) := by
    rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_pow, xi]
  rw [chi_apply, hr, ee, ZMod.stdAddChar_coe]
  have : 2 * (Real.pi : ℂ) * Complex.I * (((W.p ^ (W.a - W.a') * r.val : ℕ) : ℤ) : ℂ) /
      ((W.N : ℕ) : ℂ) = ((2 * Real.pi * ((W.p : ℝ) ^ (W.a - W.a') * r.val) /
        (W.p : ℝ) ^ W.a : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.exp_ofReal_mul_I_re]

/-- Remark 4.6, odd `p`: the real witness `r ↦ cos(2π p^(a-a') r / p^a)`:
`(P - 2) D^K` applied to it is non-zero (over `ℝ`). -/
theorem rem_gauss_cos_witness (hp : W.p ≠ 2) :
    (W.P ℝ - 2) ((W.D ℝ ^ (W.kappa - 1)) fun r =>
      Real.cos (2 * Real.pi * ((W.p : ℝ) ^ (W.a - W.a') * r.val) / (W.p : ℝ) ^ W.a)) ≠ 0 := by
  have h := W.rem_gauss_real_witness hp W.v_xi
  simp only [re_chi_xi] at h
  exact h

/-! ### Lemma 4.1 (digits) -/

/-- If `capVal p a x < a`, then `x = p^(capVal p a x) u` with `p ∤ u`. -/
private theorem capVal_split {p a x : ℕ} (h : capVal p a x < a) :
    ∃ u : ℕ, x = p ^ capVal p a x * u ∧ ¬ p ∣ u := by
  obtain ⟨u, hu⟩ := pow_capVal_dvd p a x
  refine ⟨u, hu, fun hpu => ?_⟩
  have h1 : ¬ p ^ (capVal p a x + 1) ∣ x := by
    unfold capVal at h ⊢
    exact Nat.findGreatest_is_greatest (P := fun j => p ^ j ∣ x) (Nat.lt_succ_self _) h
  obtain ⟨v, hv⟩ := hpu
  exact h1 ⟨v, by rw [pow_succ, mul_assoc, ← hv]; exact hu⟩

/-- The digit argument behind Lemma 4.1, in `ℤ`. Let `m = p^e u` with `e ≥ 1` and `p ∤ u`, and
let the exponents `deg i` be distinct, and assume that `p ∣ δ_i` implies `p^k ∣ δ_i` (this is
where Lemma 2.2 enters). If `p^k ∣ ∑_i m^(deg i) δ_i`, then `p ∣ δ_i` for every `i` with
`deg i ⬝ e < k`. -/
theorem digits_int {ι : Type*} [Fintype ι] {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) {u : ℤ}
    (hu : ¬ (p : ℤ) ∣ u) (deg : ι → ℕ) (hdeg : Function.Injective deg) (δ : ι → ℤ) {k : ℕ}
    (hlift : ∀ i, (p : ℤ) ∣ δ i → (p : ℤ) ^ k ∣ δ i)
    (h : (p : ℤ) ^ k ∣ ∑ i, ((p : ℤ) ^ e * u) ^ deg i * δ i) :
    ∀ i, deg i * e < k → (p : ℤ) ∣ δ i := by
  classical
  have hterm : ∀ j, ((p : ℤ) ^ e * u) ^ deg j * δ j =
      (p : ℤ) ^ (deg j * e) * (u ^ deg j * δ j) := by
    intro j
    rw [mul_pow, ← pow_mul, mul_comm e]
    ring
  suffices H : ∀ n i, deg i = n → deg i * e < k → (p : ℤ) ∣ δ i from fun i => H _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i hi hik
  subst hi
  have hq : (p : ℤ) ^ (deg i * e + 1) ∣
      ∑ j ∈ univ.erase i, ((p : ℤ) ^ e * u) ^ deg j * δ j := by
    refine dvd_sum fun j hj => ?_
    have hd : deg j ≠ deg i := fun h => ne_of_mem_erase hj (hdeg h)
    rw [hterm]
    rcases lt_or_gt_of_ne hd with hlt | hlt
    · have h1 := Nat.mul_le_mul_right e (show deg j + 1 ≤ deg i from hlt)
      rw [Nat.succ_mul] at h1
      have hjk : deg j * e < k := by omega
      have hpj := hlift j (ih (deg j) hlt j rfl hjk)
      exact ((pow_dvd_pow _ (by omega)).trans hpj).mul_left _ |>.mul_left _
    · have h1 := Nat.mul_le_mul_right e (show deg i + 1 ≤ deg j from hlt)
      rw [Nat.succ_mul] at h1
      exact (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)
  have htot : (p : ℤ) ^ (deg i * e + 1) ∣ ∑ j, ((p : ℤ) ^ e * u) ^ deg j * δ j :=
    (pow_dvd_pow _ (by omega)).trans h
  rw [← add_sum_erase _ _ (mem_univ i)] at htot
  have hi := (dvd_add_left hq).mp htot
  rw [hterm, pow_succ] at hi
  have hi2 := (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))).mp hi
  rcases Int.Prime.dvd_mul' hp hi2 with h3 | h3
  · exact absurd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h3) hu
  · exact h3

/-- `a'' = a' - s = min(a - s, w)`. -/
noncomputable def a'' : ℕ := W.a' - W.s

theorem one_le_a'' (hs : W.s < W.a) : 1 ≤ W.a'' := by
  have := W.one_le_w
  unfold a'' a'
  omega

theorem a''_le_w : W.a'' ≤ W.w := by
  unfold a'' a'
  omega

theorem a'_eq_s_add_a'' (hs : W.s < W.a) : W.a' = W.s + W.a'' := by
  have := W.one_le_w
  unfold a'' a'
  omega

theorem e_lt_a_of_one_le_K (hK : 1 ≤ W.kappa - 1) : W.e < W.a := by
  have h := (W.lt_kappa_iff 1).mp (by omega)
  have := W.a'_le
  omega

theorem m_eq_p_pow_e_mul (he : W.e < W.a) : ∃ u : ℕ, W.m = W.p ^ W.e * u ∧ ¬ W.p ∣ u :=
  capVal_split he

theorem c_eq_p_pow_s_mul (hs : W.s < W.a) : ∃ u : ℕ, W.c = W.p ^ W.s * u ∧ ¬ W.p ∣ u :=
  capVal_split hs

/-- Lemma 2.2, consequence: `L_1 ≤ p - 1`. -/
theorem L_one_le_p_sub_one : W.L 1 ≤ W.p - 1 :=
  Nat.le_of_dvd (Nat.sub_pos_of_lt W.prime.one_lt) W.L_one_dvd

/-- The index set `𝓘 = {0 ≤ i < K : i e < a''}` of Lemma 4.1, `K = κ - 1`. -/
noncomputable def digitIdx : Finset ℕ := (range (W.kappa - 1)).filter fun i => i * W.e < W.a''

/-- `Σ(y) = ∑_{i ∈ 𝓘} m^i y_i ∈ ℤ/p^{a''}` for `y ∈ (Δ'')^𝓘`, `Δ'' = ⟨d mod p^{a''}⟩`. -/
noncomputable def digitSum (y : W.digitIdx → Submonoid.powers (W.d : ZMod (W.p ^ W.a''))) :
    ZMod (W.p ^ W.a'') :=
  ∑ i : W.digitIdx, (W.m : ZMod (W.p ^ W.a'')) ^ (i : ℕ) * (y i : ZMod (W.p ^ W.a''))

private theorem sum_eq_intCast_witness {ι : Type*} [Fintype ι] (b : ℕ) (deg : ι → ℕ)
    (x : ι → ZMod (W.p ^ b)) :
    ∑ i, (W.m : ZMod (W.p ^ b)) ^ deg i * x i =
      ((∑ i, (W.m : ℤ) ^ deg i * ((x i).val : ℤ) : ℤ) : ZMod (W.p ^ b)) := by
  have : NeZero (W.p ^ b) := ⟨pow_ne_zero _ W.prime.ne_zero⟩
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id]

private theorem castHom_eq_of_dvd_witness {b : ℕ} (x x' : ZMod (W.p ^ b)) (hb : b ≠ 0)
    (h : (W.p : ℤ) ∣ ((x'.val : ℤ) - x.val)) :
    ZMod.castHom (dvd_pow_self W.p hb) (ZMod W.p) x =
      ZMod.castHom (dvd_pow_self W.p hb) (ZMod W.p) x' := by
  have : NeZero (W.p ^ b) := ⟨pow_ne_zero _ W.prime.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val x', map_natCast, map_natCast,
    ← Int.cast_natCast, ← Int.cast_natCast (R := ZMod W.p) x'.val,
    ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact h

/-- The differences `δ_i = y'_i - y_i` of two digit tuples satisfy the lifting hypothesis of
`digits_int` (Lemma 2.2: reduction mod `p` is injective on `Δ''`, as `a'' ≤ w`). -/
private theorem digit_eq_of_dvd (hs : W.s < W.a) {x x' : ZMod (W.p ^ W.a'')}
    (hx : x ∈ Submonoid.powers (W.d : ZMod (W.p ^ W.a'')))
    (hx' : x' ∈ Submonoid.powers (W.d : ZMod (W.p ^ W.a'')))
    (h : (W.p : ℤ) ∣ ((x'.val : ℤ) - x.val)) : x = x' :=
  W.injOn_castHom (W.one_le_a'' hs) W.a''_le_w hx hx'
    (W.castHom_eq_of_dvd_witness _ _ (by have := W.one_le_a'' hs; omega) h)

/-- The congruence `Σ(y) ≡ Σ(y') (mod p^k)`, `k ≤ a''`, in `ℤ`. -/
private theorem digitSum_dvd_of_castHom_eq (y y' : W.digitIdx →
    Submonoid.powers (W.d : ZMod (W.p ^ W.a''))) {k : ℕ} (hk : k ≤ W.a'') {u : ℕ}
    (hu : W.m = W.p ^ W.e * u)
    (h : ZMod.castHom (pow_dvd_pow W.p hk) (ZMod (W.p ^ k)) (W.digitSum y) =
      ZMod.castHom (pow_dvd_pow W.p hk) (ZMod (W.p ^ k)) (W.digitSum y')) :
    (W.p : ℤ) ^ k ∣ ∑ i : W.digitIdx, ((W.p : ℤ) ^ W.e * (u : ℤ)) ^ (i : ℕ) *
      (((y' i : ZMod (W.p ^ W.a'')).val : ℤ) - ((y i : ZMod (W.p ^ W.a'')).val : ℤ)) := by
  unfold digitSum at h
  rw [W.sum_eq_intCast_witness, W.sum_eq_intCast_witness, map_intCast, map_intCast,
    ZMod.intCast_eq_intCast_iff_dvd_sub, ← sum_sub_distrib] at h
  have hm : (W.m : ℤ) = (W.p : ℤ) ^ W.e * u := by exact_mod_cast hu
  simp only [← mul_sub, hm, Nat.cast_pow] at h
  exact h

/-- Lemma 4.1 (digits), first claim. Assume `s < a` and `K = κ - 1 ≥ 1`. Then
`Σ : (Δ'')^𝓘 → ℤ/p^{a''}`, `Σ(y) = ∑_{i∈𝓘} m^i y_i`, is injective. (Every prime `p`.) -/
theorem digitSum_injective (hs : W.s < W.a) (hK : 1 ≤ W.kappa - 1) :
    Function.Injective W.digitSum := by
  intro y y' hyy
  obtain ⟨u, hu, hpu⟩ := W.m_eq_p_pow_e_mul (W.e_lt_a_of_one_le_K hK)
  have hsum := W.digitSum_dvd_of_castHom_eq y y' le_rfl hu (congrArg _ hyy)
  have hall := digits_int W.prime W.one_le_e (by exact_mod_cast hpu : ¬ (W.p : ℤ) ∣ (u : ℤ))
    (fun i : W.digitIdx => (i : ℕ)) Subtype.val_injective _ (fun i hi => by
      rw [W.digit_eq_of_dvd hs (y i).2 (y' i).2 hi, sub_self]
      exact dvd_zero _) hsum
  funext i
  exact Subtype.ext (W.digit_eq_of_dvd hs (y i).2 (y' i).2 (hall i (mem_filter.mp i.2).2))

/-- The largest index `i* = min(K - 1, ⌊(a'' - 1)/e⌋)` of `𝓘`. -/
private theorem digitIdx_max (hs : W.s < W.a) (hK : 1 ≤ W.kappa - 1) :
    ∃ i₀ : ℕ, i₀ < W.kappa - 1 ∧ i₀ * W.e < W.a'' ∧
      ∀ i, i < W.kappa - 1 → i * W.e < W.a'' → i ≠ i₀ → i * W.e < W.a'' - 1 := by
  have he := W.one_le_e
  have hn := W.one_le_a'' hs
  refine ⟨min (W.kappa - 1 - 1) ((W.a'' - 1) / W.e), by omega, ?_, ?_⟩
  · have h1 := Nat.mul_le_mul_right W.e (min_le_right (W.kappa - 1 - 1) ((W.a'' - 1) / W.e))
    have h2 := Nat.div_mul_le_self (W.a'' - 1) W.e
    omega
  · intro i hi hie hne
    have h3 : i ≤ (W.a'' - 1) / W.e := (Nat.le_div_iff_mul_le he).mpr (by omega)
    have h4 : i + 1 ≤ min (W.kappa - 1 - 1) ((W.a'' - 1) / W.e) := by omega
    have h1 := Nat.mul_le_mul_right W.e h4
    have h2 := Nat.mul_le_mul_right W.e (min_le_right (W.kappa - 1 - 1) ((W.a'' - 1) / W.e))
    have h5 := Nat.div_mul_le_self (W.a'' - 1) W.e
    rw [Nat.succ_mul] at h1
    omega

/-- `|Δ''| ≤ L_1`: `Δ'' = ⟨d mod p^{a''}⟩` has `L_{a''} = L_1` elements (Lemma 2.2). -/
private theorem ncard_powers_le (hs : W.s < W.a) :
    (Submonoid.powers (W.d : ZMod (W.p ^ W.a'')) : Set (ZMod (W.p ^ W.a''))).ncard ≤ W.L 1 := by
  have hsub : (Submonoid.powers (W.d : ZMod (W.p ^ W.a'')) : Set (ZMod (W.p ^ W.a''))) ⊆
      ((range (W.L 1)).image fun t => (W.d : ZMod (W.p ^ W.a'')) ^ t : Finset _) := by
    rintro _ ⟨t, rfl⟩
    refine mem_image.mpr ⟨t % W.L 1, mem_range.mpr (Nat.mod_lt _ (W.L_pos 1)), ?_⟩
    rw [← W.L_eq_L_one (W.one_le_a'' hs) W.a''_le_w]
    exact pow_mod_orderOf _ _
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_image_le.trans (card_range _).le

/-- Lemma 4.1 (digits), second claim. Assume `s < a` and `K = κ - 1 ≥ 1`. The image `𝓣` of `Σ`
meets each fibre of `ℤ/p^{a''} → ℤ/p^{a''-1}` in at most `L_1` points (and `L_1 ≤ p - 1`,
`L_one_le_p_sub_one`). (Every prime `p`.) -/
theorem digitSum_fibre (hs : W.s < W.a) (hK : 1 ≤ W.kappa - 1) (z : ZMod (W.p ^ (W.a'' - 1))) :
    {x | x ∈ Set.range W.digitSum ∧
      ZMod.castHom (pow_dvd_pow W.p (Nat.sub_le W.a'' 1)) (ZMod (W.p ^ (W.a'' - 1))) x = z}.ncard
      ≤ W.L 1 := by
  obtain ⟨u, hu, hpu⟩ := W.m_eq_p_pow_e_mul (W.e_lt_a_of_one_le_K hK)
  obtain ⟨i₀, hi₀K, hi₀e, hi₀⟩ := W.digitIdx_max hs hK
  have hmem : i₀ ∈ W.digitIdx := mem_filter.mpr ⟨mem_range.mpr hi₀K, hi₀e⟩
  let j₀ : W.digitIdx := ⟨i₀, hmem⟩
  refine (Set.ncard_le_ncard_of_injOn
    (fun x => (Function.invFun W.digitSum x j₀ : ZMod (W.p ^ W.a'')))
    (t := (Submonoid.powers (W.d : ZMod (W.p ^ W.a'')) : Set (ZMod (W.p ^ W.a''))))
    (fun x _ => (Function.invFun W.digitSum x j₀).2) ?_ (Set.toFinite _)).trans
    (W.ncard_powers_le hs)
  rintro x ⟨hx, hxz⟩ x' ⟨hx', hxz'⟩ hxx'
  have ex := Function.invFun_eq hx
  have ex' := Function.invFun_eq hx'
  set y := Function.invFun W.digitSum x
  set y' := Function.invFun W.digitSum x'
  rw [← ex, ← ex']
  congr 1
  have hsum := W.digitSum_dvd_of_castHom_eq y y' (Nat.sub_le W.a'' 1) hu
    (by rw [ex, ex', hxz, hxz'])
  have hall := digits_int W.prime W.one_le_e (by exact_mod_cast hpu : ¬ (W.p : ℤ) ∣ (u : ℤ))
    (fun i : W.digitIdx => (i : ℕ)) Subtype.val_injective _ (fun i hi => by
      rw [W.digit_eq_of_dvd hs (y i).2 (y' i).2 hi, sub_self]
      exact dvd_zero _) hsum
  funext i
  apply Subtype.ext
  by_cases hi : (i : ℕ) = i₀
  · have : i = j₀ := Subtype.ext hi
    rw [this]
    exact hxx'
  · have hi' := mem_filter.mp i.2
    exact W.digit_eq_of_dvd hs (y i).2 (y' i).2
      (hall i (hi₀ i (mem_range.mp hi'.1) hi'.2 hi))

/-- Lemma 4.1 (digits), all claims together. Assume `s < a` and `K = κ - 1 ≥ 1`. Then
`Σ : (Δ'')^𝓘 → ℤ/p^{a''}` is injective, its image meets each fibre of `ℤ/p^{a''} → ℤ/p^{a''-1}`
in at most `L_1` points, and `L_1 ≤ p - 1`. (Every prime `p`.) -/
theorem digits (hs : W.s < W.a) (hK : 1 ≤ W.kappa - 1) :
    Function.Injective W.digitSum ∧
    (∀ z : ZMod (W.p ^ (W.a'' - 1)), {x | x ∈ Set.range W.digitSum ∧
      ZMod.castHom (pow_dvd_pow W.p (Nat.sub_le W.a'' 1)) (ZMod (W.p ^ (W.a'' - 1))) x = z}.ncard
        ≤ W.L 1) ∧
    W.L 1 ≤ W.p - 1 :=
  ⟨W.digitSum_injective hs hK, W.digitSum_fibre hs hK, W.L_one_le_p_sub_one⟩

/-! ### Theorem 4.2 (explicit witness) -/

/-- Lemma 2.2, lifting form (every prime): for `1 ≤ b ≤ w`, `p ∣ d^x - d^y` implies
`p^b ∣ d^x - d^y`. -/
theorem pow_dvd_d_pow_sub_of_dvd {b : ℕ} (hb : 1 ≤ b) (hbw : b ≤ W.w) (x y : ℕ)
    (h : (W.p : ℤ) ∣ (W.d : ℤ) ^ x - (W.d : ℤ) ^ y) :
    (W.p : ℤ) ^ b ∣ (W.d : ℤ) ^ x - (W.d : ℤ) ^ y := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  push_cast at h
  have h2 := W.pow_eq_pow_of_le_w hb hbw h
  have h3 : (((W.d : ℤ) ^ y : ℤ) : ZMod (W.p ^ b)) = (((W.d : ℤ) ^ x : ℤ) : ZMod (W.p ^ b)) := by
    push_cast
    exact h2
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow] at h3
  exact h3

theorem orderOf_d_mod_p : orderOf (W.d : ZMod W.p) = W.L 1 := by
  have key : ∀ n, n = W.p → orderOf ((W.d : ℕ) : ZMod n) = orderOf (W.d : ZMod W.p) := by
    rintro n rfl
    rfl
  exact (key _ (pow_one _)).symm

/-- `p ∣ d^x - d^y` iff `x ≡ y (mod L_1)`. -/
theorem dvd_d_pow_sub_iff (x y : ℕ) :
    (W.p : ℤ) ∣ (W.d : ℤ) ^ x - (W.d : ℤ) ^ y ↔ y ≡ x [MOD W.L 1] := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  have hfin : IsOfFinOrder (W.d : ZMod W.p) :=
    orderOf_pos_iff.1 (by rw [W.orderOf_d_mod_p]; exact W.L_pos 1)
  rw [hfin.pow_eq_pow_iff_modEq, W.orderOf_d_mod_p]

/-- `#{u < L : p ∣ d^v - d^u} = L / L_1`. -/
theorem sum_dvd_d_pow_sub (v : ℕ) :
    ∑ u : Fin W.ord, (if (W.p : ℤ) ∣ (W.d : ℤ) ^ v - (W.d : ℤ) ^ (u : ℕ) then 1 else 0 : ℤ) =
      ((W.ord / W.L 1 : ℕ) : ℤ) := by
  simp only [W.dvd_d_pow_sub_iff]
  rw [Fin.sum_univ_eq_sum_range (fun u => if u ≡ v [MOD W.L 1] then (1 : ℤ) else 0) W.ord,
    sum_boole, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (W.L_pos 1)]
  have h0 : W.ord % W.L 1 = 0 := Nat.mod_eq_zero_of_dvd (W.L_dvd_L W.one_le_a)
  simp [h0]

/-- `x₀ = c (1 + m + ⋯ + m^{K-1})`, `K = κ - 1`. -/
noncomputable def witnessX0 : ZMod W.N :=
  (W.c : ZMod W.N) * ∑ i ∈ range (W.kappa - 1), (W.m : ZMod W.N) ^ i

/-- The reduction `ℤ/p^a → ℤ/p^{a'}`. -/
noncomputable def redA' : ZMod W.N →+* ZMod (W.p ^ W.a') :=
  ZMod.castHom (pow_dvd_pow W.p W.a'_le) _

/-- The witness of Theorem 4.2: the indicator `f = 1_{x₀ + p^{a'} ℤ}` of
`{r : r ≡ x₀ (mod p^{a'})}`, integer-valued. -/
noncomputable def witnessFun : ZMod W.N → ℤ :=
  fun r => if W.redA' r = W.redA' W.witnessX0 then 1 else 0

/-- `f ∈ V_{a'}`. -/
theorem witnessFun_mem_V : W.witnessFun ∈ W.V ℤ W.a' := by
  intro r t
  have h : W.redA' (r + (W.p : ZMod W.N) ^ W.a' * t) = W.redA' r := by
    rw [map_add, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul,
      add_zero]
  simp only [witnessFun, h]

/-- The set `Ω` of Theorem 4.2: the support of `D_1^K f`, i.e. the `r` with
`m^K r + c ∑_{i<K} m^i y_i ≡ x₀ (mod p^{a'})` for some `y ∈ Δ^K`. -/
def witnessSet : Set (ZMod W.N) :=
  {r | ∃ t : Fin (W.kappa - 1) → Fin W.ord, W.redA' ((W.m : ZMod W.N) ^ (W.kappa - 1) * r +
    (W.c : ZMod W.N) * ∑ i : Fin (W.kappa - 1), (W.m : ZMod W.N) ^ (i : ℕ) *
      (W.d : ZMod W.N) ^ (t i : ℕ)) = W.redA' W.witnessX0}

/-- `Γ = L^{K - |𝓘|} (L / L_1)^{|𝓘|}`. -/
noncomputable def witnessGap : ℕ :=
  W.ord ^ (W.kappa - 1 - W.digitIdx.card) * (W.ord / W.L 1) ^ W.digitIdx.card

/-- The integer `c ∑ m^i - (m^K R + c ∑ m^i d^{t_i})`. -/
private noncomputable def Eint (R : ℤ) (t : Fin (W.kappa - 1) → ℕ) : ℤ :=
  (W.c : ℤ) * ∑ i : Fin (W.kappa - 1), (W.m : ℤ) ^ (i : ℕ) -
    ((W.m : ℤ) ^ (W.kappa - 1) * R +
      (W.c : ℤ) * ∑ i : Fin (W.kappa - 1), (W.m : ℤ) ^ (i : ℕ) * (W.d : ℤ) ^ t i)

private theorem redA'_eq_iff {r : ZMod W.N} {R : ℤ} (hR : (R : ZMod W.N) = r)
    (t : Fin (W.kappa - 1) → Fin W.ord) :
    W.redA' ((W.m : ZMod W.N) ^ (W.kappa - 1) * r + (W.c : ZMod W.N) *
      ∑ i : Fin (W.kappa - 1), (W.m : ZMod W.N) ^ (i : ℕ) * (W.d : ZMod W.N) ^ (t i : ℕ)) =
        W.redA' W.witnessX0 ↔ (W.p : ℤ) ^ W.a' ∣ W.Eint R fun i => (t i : ℕ) := by
  have h1 : (W.m : ZMod W.N) ^ (W.kappa - 1) * r + (W.c : ZMod W.N) *
      ∑ i : Fin (W.kappa - 1), (W.m : ZMod W.N) ^ (i : ℕ) * (W.d : ZMod W.N) ^ (t i : ℕ) =
      (((W.m : ℤ) ^ (W.kappa - 1) * R + (W.c : ℤ) * ∑ i : Fin (W.kappa - 1),
        (W.m : ℤ) ^ (i : ℕ) * (W.d : ℤ) ^ (t i : ℕ) : ℤ) : ZMod W.N) := by
    rw [← hR]
    push_cast
    rfl
  have h2 : W.witnessX0 = (((W.c : ℤ) * ∑ i : Fin (W.kappa - 1), (W.m : ℤ) ^ (i : ℕ) : ℤ) :
      ZMod W.N) := by
    rw [witnessX0, ← Fin.sum_univ_eq_sum_range]
    push_cast
    rfl
  rw [h1, h2, redA', map_intCast, map_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow]
  rfl

private theorem Eint_sub (R R' : ℤ) (t t' : Fin (W.kappa - 1) → ℕ) :
    W.Eint R t - W.Eint R' t' = (W.m : ℤ) ^ (W.kappa - 1) * (R' - R) +
      (W.c : ℤ) * ∑ i : Fin (W.kappa - 1), (W.m : ℤ) ^ (i : ℕ) *
        ((W.d : ℤ) ^ t' i - (W.d : ℤ) ^ t i) := by
  simp only [Eint, mul_sub, sum_sub_distrib]
  ring

/-- Cancelling `c = p^s c'`, `p ∤ c'`: `p^{s+k} ∣ c X` iff `p^k ∣ X`. -/
theorem pow_dvd_c_mul_iff (hs : W.s < W.a) (k : ℕ) (X : ℤ) :
    (W.p : ℤ) ^ (W.s + k) ∣ (W.c : ℤ) * X ↔ (W.p : ℤ) ^ k ∣ X := by
  obtain ⟨c', hc, hpc⟩ := W.c_eq_p_pow_s_mul hs
  have hc' : (W.c : ℤ) = (W.p : ℤ) ^ W.s * c' := by exact_mod_cast hc
  rw [hc', pow_add, mul_assoc,
    mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast W.prime.ne_zero))]
  constructor
  · intro h
    exact ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp W.prime)).mpr
      (by exact_mod_cast hpc)).pow_left.dvd_of_dvd_mul_left h
  · intro h
    exact h.mul_left _

/-- Lemma 4.1 in the form used for Theorem 4.2: for exponent tuples `t, t'`,
`∑_{i<K} m^i d^{t'_i} ≡ ∑_{i<K} m^i d^{t_i} (mod p^{a''})` iff `d^{t'_i} ≡ d^{t_i} (mod p)` for
every `i ∈ 𝓘`. -/
theorem digit_sum_dvd_iff (hs : W.s < W.a) (hK : 1 ≤ W.kappa - 1) (t t' : Fin (W.kappa - 1) → ℕ) :
    (W.p : ℤ) ^ W.a'' ∣ ∑ i : Fin (W.kappa - 1), (W.m : ℤ) ^ (i : ℕ) *
        ((W.d : ℤ) ^ t' i - (W.d : ℤ) ^ t i) ↔
      ∀ i : Fin (W.kappa - 1), (i : ℕ) * W.e < W.a'' →
        (W.p : ℤ) ∣ (W.d : ℤ) ^ t' i - (W.d : ℤ) ^ t i := by
  obtain ⟨u, hu, hpu⟩ := W.m_eq_p_pow_e_mul (W.e_lt_a_of_one_le_K hK)
  have hm : (W.m : ℤ) = (W.p : ℤ) ^ W.e * u := by exact_mod_cast hu
  have hn := W.one_le_a'' hs
  constructor
  · intro h
    rw [hm] at h
    exact digits_int W.prime W.one_le_e (by exact_mod_cast hpu : ¬ (W.p : ℤ) ∣ (u : ℤ))
      (fun i : Fin (W.kappa - 1) => (i : ℕ)) Fin.val_injective _
      (fun i hi => W.pow_dvd_d_pow_sub_of_dvd hn W.a''_le_w _ _ hi) h
  · intro h
    refine dvd_sum fun i _ => ?_
    by_cases hi : (i : ℕ) * W.e < W.a''
    · exact (W.pow_dvd_d_pow_sub_of_dvd hn W.a''_le_w _ _ (h i hi)).mul_left _
    · refine Dvd.dvd.mul_right ?_ _
      rw [hm, mul_pow, ← pow_mul]
      exact (pow_dvd_pow _ (by rw [mul_comm]; omega)).mul_right _

/-- `∏_{i<K} (if i e < a'' then L/L_1 else L) = Γ`. -/
private theorem prod_ite_eq_witnessGap :
    ∏ i : Fin (W.kappa - 1), (if (i : ℕ) * W.e < W.a'' then ((W.ord / W.L 1 : ℕ) : ℤ)
      else (W.ord : ℤ)) = (W.witnessGap : ℤ) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i * W.e < W.a'' then ((W.ord / W.L 1 : ℕ) : ℤ)
    else (W.ord : ℤ)), prod_ite, prod_const, prod_const, witnessGap, mul_comm]
  have h := card_filter_add_card_filter_not (s := range (W.kappa - 1))
    (fun i => i * W.e < W.a'')
  rw [card_range] at h
  have h2 : #{x ∈ range (W.kappa - 1) | ¬x * W.e < W.a''} = W.kappa - 1 - W.digitIdx.card := by
    unfold digitIdx
    omega
  rw [h2]
  push_cast
  rfl

open Classical in
/-- The count in the proof of Theorem 4.2: `D_1^K f = Γ ⬝ 1_Ω`. -/
theorem D1_pow_witnessFun (hs : W.s < W.a) (hK : 1 ≤ W.kappa - 1) (r : ZMod W.N) :
    (W.D1 ℤ ^ (W.kappa - 1)) W.witnessFun r =
      if r ∈ W.witnessSet then (W.witnessGap : ℤ) else 0 := by
  rw [W.D1_pow_apply]
  simp only [witnessFun]
  have hR : ((r.val : ℤ) : ZMod W.N) = r := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  split_ifs with hΩ
  · obtain ⟨t₀, ht₀⟩ := hΩ
    rw [W.redA'_eq_iff hR] at ht₀
    have key : ∀ t : Fin (W.kappa - 1) → Fin W.ord,
        W.redA' ((W.m : ZMod W.N) ^ (W.kappa - 1) * r + (W.c : ZMod W.N) *
          ∑ i : Fin (W.kappa - 1), (W.m : ZMod W.N) ^ (i : ℕ) * (W.d : ZMod W.N) ^ (t i : ℕ)) =
          W.redA' W.witnessX0 ↔ ∀ i : Fin (W.kappa - 1), (i : ℕ) * W.e < W.a'' →
            (W.p : ℤ) ∣ (W.d : ℤ) ^ (t₀ i : ℕ) - (W.d : ℤ) ^ (t i : ℕ) := by
      intro t
      rw [W.redA'_eq_iff hR, ← W.digit_sum_dvd_iff hs hK, ← W.pow_dvd_c_mul_iff hs W.a'',
        ← W.a'_eq_s_add_a'' hs]
      have he := W.Eint_sub (r.val : ℤ) (r.val : ℤ) (fun i => (t i : ℕ)) (fun i => (t₀ i : ℕ))
      rw [sub_self, mul_zero, zero_add] at he
      rw [← he]
      constructor
      · intro h
        exact dvd_sub h ht₀
      · intro h
        have := dvd_add h ht₀
        rwa [sub_add_cancel] at this
    simp only [key]
    rw [← prod_ite_eq_witnessGap]
    have hfac : ∀ i : Fin (W.kappa - 1), (if (i : ℕ) * W.e < W.a'' then
        ((W.ord / W.L 1 : ℕ) : ℤ) else (W.ord : ℤ)) = ∑ u : Fin W.ord,
          (if (i : ℕ) * W.e < W.a'' → (W.p : ℤ) ∣ (W.d : ℤ) ^ (t₀ i : ℕ) - (W.d : ℤ) ^ (u : ℕ)
            then (1 : ℤ) else 0) := by
      intro i
      by_cases hi : (i : ℕ) * W.e < W.a''
      · simp only [hi, true_implies, ↓reduceIte]
        exact (W.sum_dvd_d_pow_sub _).symm
      · simp [hi]
    rw [prod_congr rfl fun i _ => hfac i, Fintype.prod_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_boole]
    congr 1
  · refine sum_eq_zero fun t _ => ?_
    exact ite_eq_right_iff.mpr fun h => absurd ⟨t, h⟩ hΩ

/-- `0 ∈ Ω`, since `x₀ = c Σ(1, …, 1)`. -/
theorem zero_mem_witnessSet : (0 : ZMod W.N) ∈ W.witnessSet := by
  refine ⟨fun _ => ⟨0, W.L_pos W.a⟩, ?_⟩
  congr 1
  rw [witnessX0, mul_zero, zero_add, ← Fin.sum_univ_eq_sum_range]
  simp only [pow_zero, mul_one]

/-- The points `r_j = j p^{a' - K e - 1}`, `0 ≤ j < p`, of Theorem 4.2 are not all in `Ω`: the
values `x₀ - m^K r_j` sweep a fibre of `ℤ/p^{a''} → ℤ/p^{a''-1}` (after division by `c`), which
meets the digit image in at most `L_1 < p` points (Lemma 4.1). -/
theorem exists_not_mem_witnessSet (hs : W.s < W.a) (hK : 1 ≤ W.kappa - 1) :
    ∃ j < W.p, ((j : ZMod W.N) * (W.p : ZMod W.N) ^ (W.a' - (W.kappa - 1) * W.e - 1)) ∉
      W.witnessSet := by
  by_contra hcon
  push Not at hcon
  have hT : ∀ j : Fin W.p, ∃ t : Fin (W.kappa - 1) → Fin W.ord,
      W.redA' ((W.m : ZMod W.N) ^ (W.kappa - 1) *
        (((j : ℕ) : ZMod W.N) * (W.p : ZMod W.N) ^ (W.a' - (W.kappa - 1) * W.e - 1)) +
        (W.c : ZMod W.N) * ∑ i : Fin (W.kappa - 1), (W.m : ZMod W.N) ^ (i : ℕ) *
          (W.d : ZMod W.N) ^ (t i : ℕ)) = W.redA' W.witnessX0 := fun j => hcon j j.2
  choose T hT using hT
  obtain ⟨u, hu, hpu⟩ := W.m_eq_p_pow_e_mul (W.e_lt_a_of_one_le_K hK)
  have hm : (W.m : ℤ) = (W.p : ℤ) ^ W.e * u := by exact_mod_cast hu
  obtain ⟨i₀, hi₀K, _, hi₀⟩ := W.digitIdx_max hs hK
  have hn := W.one_le_a'' hs
  have hKe : (W.kappa - 1) * W.e < W.a' :=
    (W.lt_kappa_iff (W.kappa - 1)).mp (by have := W.one_le_kappa; omega)
  have ha' := W.a'_eq_s_add_a'' hs
  let i0 : Fin (W.kappa - 1) := ⟨i₀, hi₀K⟩
  have hcard : Fintype.card (Fin (W.L 1)) < Fintype.card (Fin W.p) := by
    simp only [Fintype.card_fin]
    have := W.L_one_le_p_sub_one
    have := W.prime.one_lt
    omega
  obtain ⟨j, j', hjj', hg⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin W.p => (⟨(T j i0 : ℕ) % W.L 1, Nat.mod_lt _ (W.L_pos 1)⟩ : Fin (W.L 1))) hcard
  have hmod : (T j i0 : ℕ) ≡ (T j' i0 : ℕ) [MOD W.L 1] := Fin.mk.inj_iff.mp hg
  have hi0 : (W.p : ℤ) ∣ (W.d : ℤ) ^ (T j' i0 : ℕ) - (W.d : ℤ) ^ (T j i0 : ℕ) :=
    (W.dvd_d_pow_sub_iff _ _).mpr hmod
  -- integer representatives of `r_j`, `r_{j'}`
  have hR : ∀ j : Fin W.p, (((j : ℕ) * (W.p : ℤ) ^ (W.a' - (W.kappa - 1) * W.e - 1) : ℤ) :
      ZMod W.N) = ((j : ℕ) : ZMod W.N) * (W.p : ZMod W.N) ^ (W.a' - (W.kappa - 1) * W.e - 1) := by
    intro j
    push_cast
    rfl
  set Rj : ℤ := ((j : ℕ) : ℤ) * (W.p : ℤ) ^ (W.a' - (W.kappa - 1) * W.e - 1) with hRj
  set Rj' : ℤ := ((j' : ℕ) : ℤ) * (W.p : ℤ) ^ (W.a' - (W.kappa - 1) * W.e - 1) with hRj'
  have h1 := (W.redA'_eq_iff (hR j) (T j)).mp (hT j)
  have h2 := (W.redA'_eq_iff (hR j') (T j')).mp (hT j')
  have hdiff := W.Eint_sub ((j : ℕ) * (W.p : ℤ) ^ (W.a' - (W.kappa - 1) * W.e - 1))
    ((j' : ℕ) * (W.p : ℤ) ^ (W.a' - (W.kappa - 1) * W.e - 1)) (fun i => (T j i : ℕ))
    (fun i => (T j' i : ℕ))
  have hexp : W.e * (W.kappa - 1) + (W.a' - (W.kappa - 1) * W.e - 1) = W.a' - 1 := by
    rw [mul_comm]
    omega
  have hmK : (W.m : ℤ) ^ (W.kappa - 1) * ((j' : ℕ) * (W.p : ℤ) ^ (W.a' - (W.kappa - 1) * W.e - 1) -
      (j : ℕ) * (W.p : ℤ) ^ (W.a' - (W.kappa - 1) * W.e - 1)) =
      (W.p : ℤ) ^ (W.a' - 1) * ((u : ℤ) ^ (W.kappa - 1) * ((j' : ℕ) - (j : ℕ) : ℤ)) := by
    rw [hm, mul_pow, ← pow_mul, ← hexp, pow_add]
    ring
  set X := ∑ i : Fin (W.kappa - 1), (W.m : ℤ) ^ (i : ℕ) *
    ((W.d : ℤ) ^ (T j' i : ℕ) - (W.d : ℤ) ^ (T j i : ℕ)) with hX
  have hsplit : (W.c : ℤ) * X =
      (W.Eint Rj fun i => (T j i : ℕ)) - (W.Eint Rj' fun i => (T j' i : ℕ)) -
        (W.p : ℤ) ^ (W.a' - 1) * ((u : ℤ) ^ (W.kappa - 1) * ((j' : ℕ) - (j : ℕ) : ℤ)) := by
    rw [hdiff, hmK]
    ring
  -- `p^{a'-1} ∣ c X`, hence `p^{a''-1} ∣ X`
  have h3 : (W.p : ℤ) ^ (W.s + (W.a'' - 1)) ∣ (W.c : ℤ) * X := by
    rw [hsplit, show W.s + (W.a'' - 1) = W.a' - 1 by omega]
    exact dvd_sub (dvd_sub ((pow_dvd_pow _ (Nat.sub_le _ _)).trans h1)
      ((pow_dvd_pow _ (Nat.sub_le _ _)).trans h2)) (dvd_mul_right _ _)
  have h4 := (W.pow_dvd_c_mul_iff hs (W.a'' - 1) X).mp h3
  rw [hX, hm] at h4
  have h5 := digits_int W.prime W.one_le_e (by exact_mod_cast hpu : ¬ (W.p : ℤ) ∣ (u : ℤ))
    (fun i : Fin (W.kappa - 1) => (i : ℕ)) Fin.val_injective _
    (fun i hi => (pow_dvd_pow _ (Nat.sub_le _ _)).trans
      (W.pow_dvd_d_pow_sub_of_dvd hn W.a''_le_w _ _ hi)) h4
  -- with the pigeonhole at `i₀`, all digits in `𝓘` agree mod `p`
  have h6 : ∀ i : Fin (W.kappa - 1), (i : ℕ) * W.e < W.a'' →
      (W.p : ℤ) ∣ (W.d : ℤ) ^ (T j' i : ℕ) - (W.d : ℤ) ^ (T j i : ℕ) := by
    intro i hi
    by_cases hii : (i : ℕ) = i₀
    · have : i = i0 := Fin.ext hii
      rw [this]
      exact hi0
    · exact h5 i (hi₀ i i.2 hi hii)
  have h7 := (W.digit_sum_dvd_iff hs hK (fun i => (T j i : ℕ)) (fun i => (T j' i : ℕ))).mpr h6
  have h8 : (W.p : ℤ) ^ W.a' ∣ (W.c : ℤ) * X := by
    rw [ha']
    exact (W.pow_dvd_c_mul_iff hs W.a'' X).mpr h7
  have h9 : (W.p : ℤ) ^ (W.a' - 1) * W.p ∣
      (W.p : ℤ) ^ (W.a' - 1) * ((u : ℤ) ^ (W.kappa - 1) * ((j' : ℕ) - (j : ℕ) : ℤ)) := by
    rw [← pow_succ, Nat.sub_add_cancel W.a'_pos]
    have : (W.p : ℤ) ^ (W.a' - 1) * ((u : ℤ) ^ (W.kappa - 1) * ((j' : ℕ) - (j : ℕ) : ℤ)) =
        (W.Eint Rj fun i => (T j i : ℕ)) - (W.Eint Rj' fun i => (T j' i : ℕ)) - (W.c : ℤ) * X := by
      rw [hsplit]
      ring
    rw [this]
    exact dvd_sub (dvd_sub h1 h2) h8
  have h10 := (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast W.prime.ne_zero))).mp h9
  rcases Int.Prime.dvd_mul' W.prime h10 with h | h
  · exact hpu (Int.natCast_dvd_natCast.mp
      ((Nat.prime_iff_prime_int.mp W.prime).dvd_of_dvd_pow h))
  · apply hjj'
    have h11 := (ZMod.intCast_eq_intCast_iff_dvd_sub ((j : ℕ) : ℤ) ((j' : ℕ) : ℤ) W.p).mpr h
    push_cast at h11
    have h12 := congrArg ZMod.val h11
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt j'.2] at h12
    exact Fin.ext h12

theorem witnessGap_pos : 0 < W.witnessGap := by
  have hL := W.L_pos W.a
  have hdiv : 0 < W.ord / W.L 1 :=
    Nat.div_pos (Nat.le_of_dvd hL (W.L_dvd_L W.one_le_a)) (W.L_pos 1)
  unfold witnessGap
  exact Nat.mul_pos (pow_pos hL _) (pow_pos hdiv _)

open Classical in
/-- Theorem 4.2 (explicit witness). Assume `s < a` and `K = κ - 1 ≥ 1`. Let
`x₀ = c (1 + m + ⋯ + m^{K-1})` and `f = 1_{x₀ + p^{a'} ℤ}` (`witnessFun`, integer-valued). Then
`D^K f = z + Γ ⬝ 1_Ω` with `Γ = L^{K-|𝓘|} (L/L_1)^{|𝓘|}`, where `0 ∈ Ω` and some
`r_j = j p^{a' - K e - 1}`, `0 ≤ j < p`, lies outside `Ω`. (Every prime `p`.) -/
theorem explicit_witness (hs : W.s < W.a) (hK : 1 ≤ W.kappa - 1) :
    ∃ z : ℤ, ∃ Ω : Set (ZMod W.N),
      (∀ r, (W.D ℤ ^ (W.kappa - 1)) W.witnessFun r =
        z + if r ∈ Ω then (W.witnessGap : ℤ) else 0) ∧
      (0 : ZMod W.N) ∈ Ω ∧
      ∃ j < W.p, ((j : ZMod W.N) * (W.p : ZMod W.N) ^ (W.a' - (W.kappa - 1) * W.e - 1)) ∉ Ω := by
  obtain ⟨z, hz⟩ := W.eq_leading ℤ W.witnessFun_mem_V
  refine ⟨z, W.witnessSet, fun r => ?_, W.zero_mem_witnessSet,
    W.exists_not_mem_witnessSet hs hK⟩
  rw [hz, Pi.add_apply, W.D1_pow_witnessFun hs hK, add_comm]

/-- Theorem 4.2: `D^K f` takes exactly two values, which differ by `Γ ≠ 0`. -/
theorem explicit_witness_two_values (hs : W.s < W.a) (hK : 1 ≤ W.kappa - 1) :
    ∃ z : ℤ, Set.range ((W.D ℤ ^ (W.kappa - 1)) W.witnessFun) = {z, z + W.witnessGap} ∧
      (W.witnessGap : ℤ) ≠ 0 := by
  classical
  obtain ⟨z, Ω, hD, h0, j, -, hj⟩ := W.explicit_witness hs hK
  refine ⟨z, ?_, by exact_mod_cast W.witnessGap_pos.ne'⟩
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, rfl⟩
    rw [hD r]
    by_cases hr : r ∈ Ω
    · right
      simp [hr]
    · left
      simp [hr]
  · rintro (rfl | rfl)
    · exact ⟨(j : ZMod W.N) * (W.p : ZMod W.N) ^ (W.a' - (W.kappa - 1) * W.e - 1),
        by simp [hD, hj]⟩
    · exact ⟨0, by simp [hD, h0]⟩

/-- Theorem 4.2: `D^K f` is not constant on the points `r_j = j p^{a' - K e - 1}`, `0 ≤ j < p`
(it differs at `r_0 = 0` and at some `r_j`). -/
theorem explicit_witness_not_const (hs : W.s < W.a) (hK : 1 ≤ W.kappa - 1) :
    ∃ j < W.p, (W.D ℤ ^ (W.kappa - 1)) W.witnessFun
      ((j : ZMod W.N) * (W.p : ZMod W.N) ^ (W.a' - (W.kappa - 1) * W.e - 1)) ≠
      (W.D ℤ ^ (W.kappa - 1)) W.witnessFun
        (((0 : ℕ) : ZMod W.N) * (W.p : ZMod W.N) ^ (W.a' - (W.kappa - 1) * W.e - 1)) := by
  classical
  obtain ⟨z, Ω, hD, h0, j, hjp, hj⟩ := W.explicit_witness hs hK
  refine ⟨j, hjp, ?_⟩
  rw [Nat.cast_zero, zero_mul, hD, hD]
  simp only [hj, h0, ↓reduceIte, add_zero]
  intro h
  have := W.witnessGap_pos
  omega

/-- Theorem 4.2, conclusion: `(P - 2) D^K f ≠ 0` (over `ℤ`), hence `(P - 2) D^K ≠ 0`. -/
theorem explicit_witness_P_sub_two (hs : W.s < W.a) (hK : 1 ≤ W.kappa - 1) :
    (W.P ℤ - 2) ((W.D ℤ ^ (W.kappa - 1)) W.witnessFun) ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := (W.P_sub_two_apply_eq_zero_iff_witness (Int.castRingHom ℂ)
    Int.cast_injective _).mp h
  obtain ⟨j, -, hj⟩ := W.explicit_witness_not_const hs hK
  exact hj (by rw [hz])

/-- Theorem 4.2, last sentence: `(P - 2) D^K ≠ 0`, `K = κ - 1` (over `ℤ`). -/
theorem explicit_witness_index (hs : W.s < W.a) (hK : 1 ≤ W.kappa - 1) :
    (W.P ℤ - 2) * W.D ℤ ^ (W.kappa - 1) ≠ 0 := fun h =>
  W.explicit_witness_P_sub_two hs hK (by rw [← mul_apply_eq_comp, h, LinearMap.zero_apply])

/-- Theorem 4.2 over `ℚ` (the space of the paper): `(P - 2) D^K f ≠ 0` for the rational-valued
indicator `f = 1_{x₀ + p^{a'} ℤ}`. -/
theorem explicit_witness_P_sub_two_rat (hs : W.s < W.a) (hK : 1 ≤ W.kappa - 1) :
    (W.P ℚ - 2) ((W.D ℚ ^ (W.kappa - 1)) fun r => (W.witnessFun r : ℚ)) ≠ 0 := by
  have hP : Intertwines (Int.castRingHom ℚ) (W.P ℤ) (W.P ℚ) := by
    have h := W.intertwines_Pw (Int.castRingHom ℚ) 1 1
    rwa [map_one] at h
  have hD : Intertwines (Int.castRingHom ℚ) (W.D ℤ ^ (W.kappa - 1)) (W.D ℚ ^ (W.kappa - 1)) :=
    ((hP.pow W.ord).sub Intertwines.one).pow _
  intro h
  obtain ⟨z, hz⟩ := (W.P_sub_two_apply_eq_zero_iff_witness (Rat.castHom ℂ)
    Rat.cast_injective _).mp h
  obtain ⟨j, -, hj⟩ := W.explicit_witness_not_const hs hK
  have hf := hD W.witnessFun
  have hcomp : (⇑(Int.castRingHom ℚ) ∘ W.witnessFun) = fun r => (W.witnessFun r : ℚ) := rfl
  rw [hcomp, hz] at hf
  apply hj
  have h1 := congrFun hf ((j : ZMod W.N) * (W.p : ZMod W.N) ^ (W.a' - (W.kappa - 1) * W.e - 1))
  have h2 := congrFun hf (((0 : ℕ) : ZMod W.N) * (W.p : ZMod W.N) ^
    (W.a' - (W.kappa - 1) * W.e - 1))
  simp only [Function.comp_apply, eq_intCast] at h1 h2
  exact_mod_cast h1.symm.trans h2

end Walk

end AffineWalk
