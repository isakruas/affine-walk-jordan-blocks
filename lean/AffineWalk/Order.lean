/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  Multiplicative orders modulo prime powers and lifting the exponent (Lemma 2.2 of the paper).
-/
import AffineWalk.Defs

namespace AffineWalk

/-! ### Orders and divisibility -/

/-- `(d : ZMod N) ^ n = 1` iff `N ∣ d ^ n - 1` (natural subtraction, `d ≥ 1`). -/
theorem natCast_pow_eq_one_iff {d : ℕ} (hd : 1 ≤ d) (N n : ℕ) :
    (d : ZMod N) ^ n = 1 ↔ N ∣ d ^ n - 1 := by
  have h1 : 1 ≤ d ^ n := Nat.one_le_pow _ _ hd
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod N), eq_comm, ZMod.natCast_eq_natCast_iff,
    Nat.modEq_iff_dvd' h1]

/-- `d ^ n ≡ 1 (mod p ^ b)` iff `L_b ∣ n`. -/
theorem pow_dvd_pow_sub_one_iff {p d : ℕ} (hd : 1 ≤ d) (b n : ℕ) :
    p ^ b ∣ d ^ n - 1 ↔ ordPow p d b ∣ n := by
  rw [ordPow, orderOf_dvd_iff_pow_eq_one, natCast_pow_eq_one_iff hd]

/-- `p ^ b ∣ d ^ L_b - 1`. -/
theorem pow_dvd_pow_ordPow_sub_one {d : ℕ} (hd : 1 ≤ d) (p b : ℕ) :
    p ^ b ∣ d ^ ordPow p d b - 1 :=
  (pow_dvd_pow_sub_one_iff hd b _).2 dvd_rfl

theorem one_le_of_not_dvd {p d : ℕ} (hd : ¬ p ∣ d) : 1 ≤ d :=
  Nat.pos_of_ne_zero (by rintro rfl; exact hd (dvd_zero p))

theorem ordPow_pos {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : ¬ p ∣ d) (b : ℕ) : 0 < ordPow p d b := by
  have hd1 : 1 ≤ d := one_le_of_not_dvd hd
  have hcop : Nat.Coprime d (p ^ b) :=
    Nat.Coprime.pow_right b ((hp.coprime_iff_not_dvd.2 hd).symm)
  have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hd1)).1 (Nat.ModEq.pow_totient hcop).symm
  exact Nat.pos_of_dvd_of_pos ((pow_dvd_pow_sub_one_iff hd1 b _).1 h)
    (Nat.totient_pos.2 (pow_pos hp.pos b))

theorem ordPow_dvd_ordPow (p d : ℕ) {b b' : ℕ} (h : b ≤ b') : ordPow p d b ∣ ordPow p d b' := by
  have key := orderOf_map_dvd (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ b))).toMonoidHom
    (d : ZMod (p ^ b'))
  simpa [ordPow] using key

theorem ordPow_one_dvd {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : ¬ p ∣ d) : ordPow p d 1 ∣ p - 1 := by
  have hd1 : 1 ≤ d := one_le_of_not_dvd hd
  have := Fact.mk hp
  have h : (d : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (by rwa [Ne, ZMod.natCast_eq_zero_iff])
  rw [← pow_dvd_pow_sub_one_iff hd1, pow_one]
  exact (natCast_pow_eq_one_iff hd1 p _).1 h

/-- Below the defect the order does not grow: if `1 ≤ b` and `p ^ b ∣ d ^ L_1 - 1` then
`L_b = L_1`. -/
theorem ordPow_eq_ordPow_one {p d : ℕ} (hd : 1 ≤ d) {b : ℕ} (hb : 1 ≤ b)
    (h : p ^ b ∣ d ^ ordPow p d 1 - 1) : ordPow p d b = ordPow p d 1 :=
  Nat.dvd_antisymm ((pow_dvd_pow_sub_one_iff hd b _).1 h) (ordPow_dvd_ordPow p d hb)

/-! ### Lifting the exponent: the abstract induction

The two cases (`p` odd; `p = 2` and `d ≡ 1 (mod 4)`) share the same induction, parametrised by a
threshold `c` (`c = 1` for odd `p`, `c = 2` for `p = 2`) above which raising to the `p`-th power
raises the exact `p`-adic valuation of `y - 1` by exactly one. -/

/-- The lifting property at threshold `c`: if `p ^ c ∣ y - 1` then
`p ^ (n + 1) ∣ y ^ p - 1 ↔ p ^ n ∣ y - 1` for every `n`. -/
def LiftsAt (p c : ℕ) : Prop :=
  ∀ y : ℕ, 1 ≤ y → p ^ c ∣ y - 1 → ∀ n : ℕ, p ^ (n + 1) ∣ y ^ p - 1 ↔ p ^ n ∣ y - 1

/-- If `p ^ (b + 1) ∤ d ^ L_b - 1` (and `b` is above the threshold), then `L_{b+1} = p L_b`. -/
theorem ordPow_succ_of_not_dvd {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : ¬ p ∣ d) {c : ℕ}
    (hl : LiftsAt p c) {b : ℕ} (hcb : c ≤ b)
    (h : ¬ p ^ (b + 1) ∣ d ^ ordPow p d b - 1) : ordPow p d (b + 1) = p * ordPow p d b := by
  have hd1 : 1 ≤ d := one_le_of_not_dvd hd
  have hy : p ^ b ∣ d ^ ordPow p d b - 1 := pow_dvd_pow_ordPow_sub_one hd1 p b
  have h1 : ordPow p d (b + 1) ∣ ordPow p d b * p := by
    rw [← pow_dvd_pow_sub_one_iff hd1, pow_mul]
    exact (hl _ (Nat.one_le_pow _ _ hd1) ((pow_dvd_pow p hcb).trans hy) b).2 hy
  obtain ⟨k, hk⟩ := ordPow_dvd_ordPow p d (Nat.le_succ b)
  rw [hk] at h1
  have hkp : k ∣ p := Nat.dvd_of_mul_dvd_mul_left (ordPow_pos hp hd b) h1
  rcases (Nat.dvd_prime hp).1 hkp with rfl | rfl
  · rw [mul_one] at hk
    exact absurd (hk ▸ pow_dvd_pow_ordPow_sub_one hd1 p (b + 1)) h
  · rw [hk, mul_comm]

/-- The invariant of the induction: above the defect, `p ^ b` is the exact power of `p`
in `d ^ L_b - 1`. -/
theorem not_pow_succ_dvd_pow_ordPow_sub_one {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : ¬ p ∣ d) {c : ℕ}
    (hl : LiftsAt p c) (hc : p ^ c ∣ d ^ ordPow p d 1 - 1) {b : ℕ} (hb : 1 ≤ b)
    (hw : ¬ p ^ (b + 1) ∣ d ^ ordPow p d 1 - 1) : ¬ p ^ (b + 1) ∣ d ^ ordPow p d b - 1 := by
  have hd1 : 1 ≤ d := one_le_of_not_dvd hd
  induction b, hb using Nat.le_induction with
  | base => exact hw
  | succ b hb ih =>
    by_cases hdvd : p ^ (b + 1) ∣ d ^ ordPow p d 1 - 1
    · rwa [ordPow_eq_ordPow_one hd1 (Nat.le_add_left 1 b) hdvd]
    · have hcb : c ≤ b := by
        by_contra hlt
        exact hdvd ((pow_dvd_pow p (by omega)).trans hc)
      have ih' := ih hdvd
      have hy : p ^ b ∣ d ^ ordPow p d b - 1 := pow_dvd_pow_ordPow_sub_one hd1 p b
      rw [ordPow_succ_of_not_dvd hp hd hl hcb ih', mul_comm, pow_mul]
      exact fun h =>
        ih' ((hl _ (Nat.one_le_pow _ _ hd1) ((pow_dvd_pow p hcb).trans hy) (b + 1)).1 h)

/-- Abstract lifting step: if `1 ≤ b` and `p ^ (b + 1) ∤ d ^ L_1 - 1`, then `L_{b+1} = p L_b`. -/
theorem ordPow_succ_of_liftsAt {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : ¬ p ∣ d) {c : ℕ}
    (hl : LiftsAt p c) (hc : p ^ c ∣ d ^ ordPow p d 1 - 1) {b : ℕ} (hb : 1 ≤ b)
    (hw : ¬ p ^ (b + 1) ∣ d ^ ordPow p d 1 - 1) : ordPow p d (b + 1) = p * ordPow p d b := by
  have hcb : c ≤ b := by
    by_contra hlt
    exact hw ((pow_dvd_pow p (by omega)).trans hc)
  exact ordPow_succ_of_not_dvd hp hd hl hcb
    (not_pow_succ_dvd_pow_ordPow_sub_one hp hd hl hc hb hw)

/-- Abstract closed form: if `w` is the exact power of `p` in `d ^ L_1 - 1`, then
`L_b = L_1 * p ^ (b - w)` for every `b ≥ 1`. -/
theorem ordPow_eq_of_liftsAt {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : ¬ p ∣ d) {c : ℕ}
    (hl : LiftsAt p c) (hc : p ^ c ∣ d ^ ordPow p d 1 - 1) {w : ℕ}
    (hw : p ^ w ∣ d ^ ordPow p d 1 - 1) (hw' : ¬ p ^ (w + 1) ∣ d ^ ordPow p d 1 - 1)
    {b : ℕ} (hb : 1 ≤ b) : ordPow p d b = ordPow p d 1 * p ^ (b - w) := by
  have hd1 : 1 ≤ d := one_le_of_not_dvd hd
  have hw1 : 1 ≤ w := by
    by_contra hlt
    obtain rfl : w = 0 := by omega
    exact hw' (pow_dvd_pow_ordPow_sub_one hd1 p 1)
  rcases le_total b w with hbw | hwb
  · rw [Nat.sub_eq_zero_of_le hbw, pow_zero, mul_one]
    exact ordPow_eq_ordPow_one hd1 hb ((pow_dvd_pow p hbw).trans hw)
  · induction b, hwb using Nat.le_induction with
    | base => rw [Nat.sub_self, pow_zero, mul_one]; exact ordPow_eq_ordPow_one hd1 hw1 hw
    | succ b hwb ih =>
      have hb1 : 1 ≤ b := hw1.trans hwb
      have hnd : ¬ p ^ (b + 1) ∣ d ^ ordPow p d 1 - 1 := fun h =>
        hw' ((pow_dvd_pow p (Nat.succ_le_succ hwb)).trans h)
      rw [ordPow_succ_of_liftsAt hp hd hl hc hb1 hnd, ih hb1, Nat.succ_sub hwb, pow_succ]
      ring

/-! ### The lifting property for odd `p` and for `p = 2` -/

/-- Odd `p`: raising to the `p`-th power raises the valuation of `y - 1` by exactly one as soon
as `p ∣ y - 1`. -/
theorem liftsAt_of_odd {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) : LiftsAt p 1 := by
  intro y hy hdvd n
  rw [pow_one] at hdvd
  have hny : ¬ p ∣ y := fun h => hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_sub_iff_right hy h).1 hdvd))
  have key := Nat.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two hodd) (y := 1) hdvd hny p
  rw [one_pow, hp.emultiplicity_self] at key
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, key, Nat.cast_add, Nat.cast_one,
    ENat.add_le_add_iff_right ENat.one_ne_top]

/-- `p = 2`: squaring raises the valuation of `y - 1` by exactly one as soon as `4 ∣ y - 1`. -/
theorem liftsAt_two : LiftsAt 2 2 := by
  intro y hy hdvd n
  obtain ⟨k, hk⟩ := hdvd
  have hy' : y = 4 * k + 1 := by omega
  subst hy'
  have e1 : (4 * k + 1) ^ 2 - 1 = 2 * ((4 * k) * (2 * k + 1)) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]; ring
  have e2 : 4 * k + 1 - 1 = 4 * k := by omega
  rw [e1, e2, pow_succ', Nat.mul_dvd_mul_iff_left (by norm_num)]
  exact Nat.Coprime.dvd_mul_right (Nat.Coprime.pow_left n (by simp))

/-! ### Lemma 2.2 -/

/-- Lifting the exponent, odd `p`: if `1 ≤ b` and `p ^ (b + 1) ∤ d ^ L_1 - 1`, then
`L_{b+1} = p L_b`. -/
theorem ordPow_succ_of_odd {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {d : ℕ} (hd : ¬ p ∣ d) {b : ℕ}
    (hb : 1 ≤ b) (hw : ¬ p ^ (b + 1) ∣ d ^ ordPow p d 1 - 1) :
    ordPow p d (b + 1) = p * ordPow p d b :=
  ordPow_succ_of_liftsAt hp hd (liftsAt_of_odd hp hodd)
    (pow_dvd_pow_ordPow_sub_one (one_le_of_not_dvd hd) p 1) hb hw

/-- For odd `d`, `L_1 = ord_2(d) = 1`. -/
theorem ordPow_two_one {d : ℕ} (hd : d % 2 = 1) : ordPow 2 d 1 = 1 := by
  have hd1 : 1 ≤ d := by omega
  refine Nat.dvd_one.1 ((pow_dvd_pow_sub_one_iff hd1 1 1).1 ?_)
  rw [pow_one, pow_one]
  omega

theorem not_two_dvd_of_mod_four {d : ℕ} (hd : d % 4 = 1) : ¬ 2 ∣ d := by omega

theorem four_dvd_pow_ordPow_sub_one {d : ℕ} (hd : d % 4 = 1) :
    2 ^ 2 ∣ d ^ ordPow 2 d 1 - 1 := by
  rw [ordPow_two_one (by omega), pow_one]
  omega

/-- Lifting the exponent for `p = 2` and `d ≡ 1 (mod 4)`. -/
theorem ordPow_succ_of_two {d : ℕ} (hd : d % 4 = 1) {b : ℕ} (hb : 1 ≤ b)
    (hw : ¬ 2 ^ (b + 1) ∣ d ^ ordPow 2 d 1 - 1) :
    ordPow 2 d (b + 1) = 2 * ordPow 2 d b :=
  ordPow_succ_of_liftsAt Nat.prime_two (not_two_dvd_of_mod_four hd) liftsAt_two
    (four_dvd_pow_ordPow_sub_one hd) hb hw

/-- Lemma 2.2: if `w` is the exact power of `p` in `d ^ L_1 - 1` (`w ≥ 1` automatically), then
`L_b = L_1 * p ^ (b - w)` for every `b ≥ 1` (natural subtraction, so `L_b = L_1` for `b ≤ w`). -/
theorem ordPow_eq_of_odd {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {d : ℕ} (hd : ¬ p ∣ d) {w : ℕ}
    (hw : p ^ w ∣ d ^ ordPow p d 1 - 1) (hw' : ¬ p ^ (w + 1) ∣ d ^ ordPow p d 1 - 1)
    {b : ℕ} (hb : 1 ≤ b) : ordPow p d b = ordPow p d 1 * p ^ (b - w) :=
  ordPow_eq_of_liftsAt hp hd (liftsAt_of_odd hp hodd)
    (pow_dvd_pow_ordPow_sub_one (one_le_of_not_dvd hd) p 1) hw hw' hb

/-- Lemma 2.2 for `p = 2` and `d ≡ 1 (mod 4)`: if `2 ^ w` is the exact power of `2` in `d - 1`
(stated through `d ^ L_1 - 1`, with `L_1 = 1`), then `L_b = 2 ^ (b - w)` for every `b ≥ 1`. -/
theorem ordPow_eq_of_two {d : ℕ} (hd : d % 4 = 1) {w : ℕ}
    (hw : 2 ^ w ∣ d ^ ordPow 2 d 1 - 1) (hw' : ¬ 2 ^ (w + 1) ∣ d ^ ordPow 2 d 1 - 1)
    {b : ℕ} (hb : 1 ≤ b) : ordPow 2 d b = ordPow 2 d 1 * 2 ^ (b - w) :=
  ordPow_eq_of_liftsAt Nat.prime_two (not_two_dvd_of_mod_four hd) liftsAt_two
    (four_dvd_pow_ordPow_sub_one hd) hw hw' hb

end AffineWalk
