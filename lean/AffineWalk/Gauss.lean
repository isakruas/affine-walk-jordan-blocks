/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  Non-vanishing of the Gauss periods (Lemma 4.4 of the paper).
-/
import AffineWalk.Levels

namespace AffineWalk

namespace Walk

open Finset Polynomial

variable (W : Walk)

/-- `e(z d^j) = e(z) ^ (d ^ j)`. -/
theorem ee_mul_d_pow (z : ZMod W.N) (j : ℕ) :
    W.ee (z * (W.d : ZMod W.N) ^ j) = W.ee z ^ (W.d ^ j) := by
  rw [mul_comm, ← Nat.cast_pow, W.ee_natCast_mul]

/-- `e(z) ^ l = 1` iff `p ^ (a - v(z)) ∣ l`. -/
theorem ee_pow_eq_one_iff (z : ZMod W.N) (l : ℕ) :
    W.ee z ^ l = 1 ↔ W.p ^ (W.a - W.v z) ∣ l := by
  rw [← W.ee_natCast_mul, W.ee_eq_one_iff, W.mul_eq_zero_iff, W.v_natCast,
    ← le_capVal_iff (a := W.a) (Nat.sub_le _ _)]
  omega

/-- `e(z)` is a primitive root of unity of order `p ^ (a - v(z))`. -/
theorem isPrimitiveRoot_ee (z : ZMod W.N) : IsPrimitiveRoot (W.ee z) (W.p ^ (W.a - W.v z)) :=
  (IsPrimitiveRoot.iff_def _ _).mpr
    ⟨(W.ee_pow_eq_one_iff z _).mpr dvd_rfl, fun l hl => (W.ee_pow_eq_one_iff z l).mp hl⟩

/-- The orbit `j ↦ z d^j` has period `L_1` as soon as `v(z) ≥ a - w`. -/
theorem mul_d_pow_add_L_one {z : ZMod W.N} (hz : W.a ≤ W.v z + W.w) (j : ℕ) :
    z * (W.d : ZMod W.N) ^ (j + W.L 1) = z * (W.d : ZMod W.N) ^ j := by
  have hv : W.v ((W.d : ZMod W.N) ^ W.L 1 - 1) = W.w := W.v_d_pow_sub_one _
  have h0 : ((W.d : ZMod W.N) ^ W.L 1 - 1) * z = 0 := by
    rw [W.mul_eq_zero_iff, hv]; omega
  rw [pow_add]
  linear_combination (W.d : ZMod W.N) ^ j * h0

/-- The Gauss period over one full orbit of `d` modulo `p` does not vanish: this is the
divisibility `Φ_{p^b}(1) = p ∤ L_1`. -/
theorem gauss_period_ne_zero {z : ZMod W.N} (hz0 : z ≠ 0) :
    ∑ σ ∈ range (W.L 1), W.ee z ^ (W.d ^ σ) ≠ 0 := by
  intro hsum
  have hlt : W.v z < W.a := lt_of_le_of_ne (W.v_le z) fun h => hz0 ((W.v_eq_a_iff z).mp h)
  obtain ⟨b, hb⟩ : ∃ b, W.a - W.v z = b + 1 := ⟨W.a - W.v z - 1, by omega⟩
  have hprim := W.isPrimitiveRoot_ee z
  rw [hb] at hprim
  have hpos : 0 < W.p ^ (b + 1) := pow_pos W.prime.pos _
  have haeval : aeval (W.ee z) (∑ σ ∈ range (W.L 1), (X : ℤ[X]) ^ (W.d ^ σ)) = 0 := by
    rw [map_sum, ← hsum]
    exact sum_congr rfl fun σ _ => by rw [map_pow, aeval_X]
  have hdvd := eval_dvd (x := (1 : ℤ))
    (minpoly.isIntegrallyClosed_dvd (hprim.isIntegral hpos) haeval)
  rw [← cyclotomic_eq_minpoly hprim hpos, eval_one_cyclotomic_prime_pow, eval_finsetSum] at hdvd
  simp only [eval_pow, eval_X, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hdvd
  have h1 : W.p ≤ W.L 1 := Nat.le_of_dvd (W.L_pos 1) (Int.natCast_dvd_natCast.mp hdvd)
  have h2 : W.L 1 ≤ W.p - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt W.prime.one_lt) (ordPow_one_dvd W.prime W.not_dvd_d)
  have h3 := W.prime.one_lt
  omega

/-- Lemma 4.4 (Gauss periods). If `v(z) ≥ a - w` and `M > 0` is a multiple of `L_1`, then
`∑_{j<M} e(z d^j) ≠ 0`. -/
theorem gauss_sum_ne_zero (z : ZMod W.N) {M : ℕ} (hM : 0 < M) (hLM : W.L 1 ∣ M)
    (hz : W.a ≤ W.v z + W.w) :
    ∑ j ∈ Finset.range M, W.ee (z * (W.d : ZMod W.N) ^ j) ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [zero_mul, ee_zero, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.mpr hM.ne'
  · obtain ⟨q, rfl⟩ := hLM
    have hper : ∀ i σ : ℕ,
        W.ee (z * (W.d : ZMod W.N) ^ (W.L 1 * i + σ)) = W.ee z ^ (W.d ^ σ) := by
      intro i σ
      rw [add_comm, periodic_mul (f := fun j => W.ee (z * (W.d : ZMod W.N) ^ j))
        (fun t => by rw [W.mul_d_pow_add_L_one hz]) i σ, W.ee_mul_d_pow]
    rw [sum_range_mul]
    simp only [hper, sum_const, card_range, nsmul_eq_mul]
    have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_left hM).ne'
    exact mul_ne_zero hq (W.gauss_period_ne_zero hz0)

end Walk

end AffineWalk
