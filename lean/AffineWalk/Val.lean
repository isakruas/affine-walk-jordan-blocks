/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  The `p`-adic valuation on `ℤ / p ^ a`, capped at `a`.
-/
import AffineWalk.Defs

namespace AffineWalk

theorem capVal_le (p a x : ℕ) : capVal p a x ≤ a := Nat.findGreatest_le a

theorem pow_capVal_dvd (p a x : ℕ) : p ^ capVal p a x ∣ x :=
  Nat.findGreatest_spec (P := fun j => p ^ j ∣ x) (Nat.zero_le a) (by simp)

theorem le_capVal_iff {p a x k : ℕ} (hk : k ≤ a) : k ≤ capVal p a x ↔ p ^ k ∣ x :=
  ⟨fun h => (pow_dvd_pow p h).trans (pow_capVal_dvd p a x), fun h => Nat.le_findGreatest hk h⟩

theorem capVal_pow_mul {p : ℕ} (hp : p.Prime) (a k : ℕ) {n : ℕ} (hn : ¬ p ∣ n) :
    capVal p a (p ^ k * n) = min k a := by
  apply le_antisymm
  · apply le_min _ (capVal_le _ _ _)
    by_contra h
    rw [not_le] at h
    have h1 : p ^ (k + 1) ∣ p ^ k * n := (pow_dvd_pow p h).trans (pow_capVal_dvd _ _ _)
    rw [pow_succ] at h1
    exact hn ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).mp h1)
  · exact (le_capVal_iff (min_le_right _ _)).mpr
      ((pow_dvd_pow p (min_le_left _ _)).trans (dvd_mul_right _ _))

theorem capVal_mod (p a x : ℕ) : capVal p a (x % p ^ a) = capVal p a x := by
  apply le_antisymm
  · exact (le_capVal_iff (capVal_le _ _ _)).mpr
      ((Nat.dvd_mod_iff (pow_dvd_pow p (capVal_le p a _))).mp (pow_capVal_dvd _ _ _))
  · exact (le_capVal_iff (capVal_le _ _ _)).mpr
      ((Nat.dvd_mod_iff (pow_dvd_pow p (capVal_le p a _))).mpr (pow_capVal_dvd _ _ _))

namespace Walk

variable (W : Walk)

/-- The valuation `min(v_p(x), a)` of `x ∈ ℤ / p ^ a`; so `v x = a` iff `x = 0`. -/
def v (x : ZMod W.N) : ℕ := capVal W.p W.a x.val

theorem v_le (x : ZMod W.N) : W.v x ≤ W.a := capVal_le _ _ _

theorem p_pow_a : (W.p : ZMod W.N) ^ W.a = 0 := by
  have h : ((W.p ^ W.a : ℕ) : ZMod W.N) = 0 := ZMod.natCast_self W.N
  rwa [Nat.cast_pow] at h

theorem p_pow_eq_zero {k : ℕ} (hk : W.a ≤ k) : (W.p : ZMod W.N) ^ k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, W.p_pow_a, zero_mul]

theorem v_natCast (n : ℕ) : W.v (n : ZMod W.N) = capVal W.p W.a n := by
  unfold v
  rw [ZMod.val_natCast]
  exact capVal_mod _ _ _

theorem not_dvd_val_unit (u : (ZMod W.N)ˣ) : ¬ W.p ∣ (u : ZMod W.N).val := by
  have hcop : Nat.Coprime (u : ZMod W.N).val W.N := ZMod.val_coe_unit_coprime u
  have h2 : Nat.Coprime (u : ZMod W.N).val W.p :=
    Nat.Coprime.coprime_dvd_right (dvd_pow_self W.p (by have := W.one_le_a; omega)) hcop
  exact (Nat.Prime.coprime_iff_not_dvd W.prime).mp h2.symm

theorem v_pow_mul_unit (k : ℕ) (u : (ZMod W.N)ˣ) :
    W.v ((W.p : ZMod W.N) ^ k * u) = min k W.a := by
  have h : (W.p : ZMod W.N) ^ k * u = ((W.p ^ k * (u : ZMod W.N).val : ℕ) : ZMod W.N) := by
    rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
  rw [h, v_natCast, capVal_pow_mul W.prime _ _ (W.not_dvd_val_unit u)]

theorem exists_unit (x : ZMod W.N) :
    ∃ u : (ZMod W.N)ˣ, x = (W.p : ZMod W.N) ^ W.v x * u := by
  obtain ⟨q, hq⟩ := pow_capVal_dvd W.p W.a x.val
  by_cases hv : W.v x = W.a
  · have hdvd : W.p ^ W.a ∣ x.val := by
      have := pow_capVal_dvd W.p W.a x.val
      rwa [show capVal W.p W.a x.val = W.a from hv] at this
    have h0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x)
    have hx : x = 0 := (ZMod.val_eq_zero x).mp h0
    exact ⟨1, by rw [hv, W.p_pow_a, zero_mul, hx]⟩
  · have hlt : W.v x < W.a := lt_of_le_of_ne (W.v_le x) hv
    have hq' : ¬ W.p ∣ q := by
      intro hpq
      obtain ⟨q', rfl⟩ := hpq
      have hdvd : W.p ^ (W.v x + 1) ∣ x.val := by
        rw [hq, pow_succ]
        exact ⟨q', by unfold v; ring⟩
      have := (le_capVal_iff (show W.v x + 1 ≤ W.a by omega)).mpr hdvd
      unfold v at this hlt
      omega
    have hcop : Nat.Coprime q W.N :=
      (Nat.Coprime.pow_left W.a ((Nat.Prime.coprime_iff_not_dvd W.prime).mpr hq')).symm
    refine ⟨ZMod.unitOfCoprime q hcop, ?_⟩
    rw [ZMod.coe_unitOfCoprime]
    conv_lhs => rw [← ZMod.natCast_zmod_val x, hq]
    rw [Nat.cast_mul, Nat.cast_pow]
    rfl

theorem v_mul (x y : ZMod W.N) : W.v (x * y) = min W.a (W.v x + W.v y) := by
  have key : ∀ (i j : ℕ) (u u' : (ZMod W.N)ˣ),
      W.v (((W.p : ZMod W.N) ^ i * u) * ((W.p : ZMod W.N) ^ j * u')) = min (i + j) W.a := by
    intro i j u u'
    have h : ((W.p : ZMod W.N) ^ i * u) * ((W.p : ZMod W.N) ^ j * u') =
        (W.p : ZMod W.N) ^ (i + j) * ((u * u' : (ZMod W.N)ˣ) : ZMod W.N) := by
      rw [Units.val_mul, pow_add]; ring
    rw [h, v_pow_mul_unit]
  obtain ⟨u, hu⟩ := W.exists_unit x
  obtain ⟨u', hu'⟩ := W.exists_unit y
  have := key (W.v x) (W.v y) u u'
  rw [← hu, ← hu'] at this
  rw [this, min_comm]

theorem v_zero : W.v (0 : ZMod W.N) = W.a := by
  have := W.v_pow_mul_unit W.a 1
  rwa [W.p_pow_a, zero_mul, min_self] at this

theorem v_p : W.v (W.p : ZMod W.N) = 1 := by
  have h := W.v_natCast W.p
  have h2 := capVal_pow_mul W.prime W.a 1 (n := 1) (by simpa using W.prime.one_lt.ne')
  rw [pow_one, mul_one] at h2
  rw [h, h2]
  exact min_eq_left W.one_le_a

theorem v_eq_a_iff (x : ZMod W.N) : W.v x = W.a ↔ x = 0 := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := W.exists_unit x
    rw [hu, h, W.p_pow_a, zero_mul]
  · rintro rfl
    exact W.v_zero

theorem v_unit (u : (ZMod W.N)ˣ) : W.v (u : ZMod W.N) = 0 := by
  have := W.v_pow_mul_unit 0 u
  rwa [pow_zero, one_mul, Nat.zero_min] at this

theorem v_of_isUnit {x : ZMod W.N} (hx : IsUnit x) : W.v x = 0 := by
  obtain ⟨u, rfl⟩ := hx
  exact W.v_unit u

theorem mul_eq_zero_iff (x y : ZMod W.N) : x * y = 0 ↔ W.a ≤ W.v x + W.v y := by
  rw [← W.v_eq_a_iff, W.v_mul]
  omega

theorem v_mul_of_isUnit {x : ZMod W.N} (hx : IsUnit x) (y : ZMod W.N) : W.v (x * y) = W.v y := by
  rw [W.v_mul, W.v_of_isUnit hx, zero_add]
  exact min_eq_right (W.v_le y)

theorem v_pow (x : ZMod W.N) (n : ℕ) : W.v (x ^ n) = min W.a (n * W.v x) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul]
    have := W.v_unit 1
    rw [Units.val_one] at this
    rw [this]; omega
  | succ n ih =>
    rw [pow_succ, W.v_mul, ih, Nat.succ_mul]
    omega

/-! ### The parameters as elements of `ℤ / p ^ a` -/

theorem d_coprime : Nat.Coprime W.d W.N :=
  (Nat.Coprime.pow_left W.a ((Nat.Prime.coprime_iff_not_dvd W.prime).mpr W.not_dvd_d)).symm

theorem d_pos : 1 ≤ W.d := by
  rcases Nat.eq_zero_or_pos W.d with h | h
  · exact absurd (h ▸ dvd_zero W.p) W.not_dvd_d
  · exact h

theorem d_mul_inv : (W.d : ZMod W.N) * (W.d : ZMod W.N)⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one W.d W.d_coprime

theorem inv_mul_d : (W.d : ZMod W.N)⁻¹ * (W.d : ZMod W.N) = 1 := by
  rw [mul_comm, W.d_mul_inv]

theorem isUnit_d : IsUnit (W.d : ZMod W.N) :=
  ⟨ZMod.unitOfCoprime W.d W.d_coprime, ZMod.coe_unitOfCoprime W.d W.d_coprime⟩

theorem isUnit_d_pow (n : ℕ) : IsUnit ((W.d : ZMod W.N) ^ n) := W.isUnit_d.pow n

theorem v_m : W.v (W.m : ZMod W.N) = W.e := W.v_natCast W.m

theorem v_c : W.v (W.c : ZMod W.N) = W.s := W.v_natCast W.c

theorem e_le : W.e ≤ W.a := capVal_le _ _ _

theorem s_le : W.s ≤ W.a := capVal_le _ _ _

theorem w_le : W.w ≤ W.a := capVal_le _ _ _

theorem one_le_e : 1 ≤ W.e :=
  (le_capVal_iff W.one_le_a).mpr (by rw [pow_one]; exact W.dvd_m)

theorem v_d_pow_sub_one (n : ℕ) :
    W.v ((W.d : ZMod W.N) ^ n - 1) = capVal W.p W.a (W.d ^ n - 1) := by
  rw [← W.v_natCast, Nat.cast_sub (Nat.one_le_pow _ _ W.d_pos), Nat.cast_pow, Nat.cast_one]

theorem le_v_d_pow_sub_one_iff {b : ℕ} (hb : b ≤ W.a) (n : ℕ) :
    b ≤ W.v ((W.d : ZMod W.N) ^ n - 1) ↔ W.p ^ b ∣ W.d ^ n - 1 := by
  rw [W.v_d_pow_sub_one, le_capVal_iff hb]

theorem v_m_pow_mul (l : ℕ) (x : ZMod W.N) :
    W.v ((W.m : ZMod W.N) ^ l * x) = min W.a (l * W.e + W.v x) := by
  rw [W.v_mul, W.v_pow, W.v_m]
  omega

end Walk

end AffineWalk
