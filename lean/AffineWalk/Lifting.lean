/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  Lifting the exponent for a walk (Lemma 2.2 of the paper; the clause `L_b ∣ L_b'` for
  `b ≤ b'` is `Walk.L_dvd_L` in `Levels.lean`), the capped defect `w`, the two
  expressions for the index `κ` (Section 1) and the criterion `κ = 1` (Theorem 1.2(4)), and the
  arithmetic of Corollary 5.2 (Collatz), Corollary 5.3 (a lifting-the-exponent defect), the
  example after Corollary 5.1, and Remark 5.4(iii) (`p = 2`).
-/
import AffineWalk.Levels

namespace AffineWalk

/-! ### Ceiling division -/

private theorem ceilDiv_eq {n e : ℕ} (hn : 1 ≤ n) (he : 1 ≤ e) :
    (n + e - 1) / e = 1 + (n - 1) / e := by
  have h : n + e - 1 = (n - 1) + e * 1 := by omega
  rw [h, Nat.add_mul_div_left _ _ (by omega)]
  ring

private theorem ceilDiv_eq_one_iff {n e : ℕ} (hn : 1 ≤ n) (he : 1 ≤ e) :
    (n + e - 1) / e = 1 ↔ n ≤ e := by
  rw [ceilDiv_eq hn he]
  constructor
  · intro h1
    have h2 := (Nat.div_lt_iff_lt_mul (by omega)).1 (show (n - 1) / e < 1 by omega)
    omega
  · intro h1
    have h2 : (n - 1) / e < 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    rw [Nat.lt_one_iff.1 h2]

private theorem capVal_self {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : 1 ≤ a) : capVal p a p = 1 := by
  have h := capVal_pow_mul hp a 1 (n := 1) (by simpa using hp.one_lt.ne')
  rw [pow_one, mul_one] at h
  rw [h]
  omega

private theorem capVal_of_not_dvd {p : ℕ} (hp : p.Prime) (a : ℕ) {n : ℕ} (hn : ¬ p ∣ n) :
    capVal p a n = 0 := by
  have h := capVal_pow_mul hp a 0 hn
  rwa [pow_zero, one_mul, Nat.zero_min] at h

namespace Walk

variable (W : Walk)

/-! ### The capped defect `w`

`W.w` is `min(w, a)`, where `w = v_p(d ^ L_1 - 1)` (`w = ∞` if `d ^ L_1 = 1`). -/

/-- For `k ≤ a`: `k ≤ min(w, a)` iff `p ^ k ∣ d ^ L_1 - 1`. -/
theorem le_w_iff {k : ℕ} (hk : k ≤ W.a) : k ≤ W.w ↔ W.p ^ k ∣ W.d ^ W.L 1 - 1 :=
  le_capVal_iff hk

/-- The case `w = ∞`: if `d ^ L_1 = 1` then `min(w, a) = a`. -/
theorem w_eq_a_of_pow_eq_one (h : W.d ^ W.L 1 = 1) : W.w = W.a :=
  le_antisymm W.w_le ((W.le_w_iff le_rfl).2 (by rw [h, Nat.sub_self]; exact dvd_zero _))

/-- If `w` is the exact power of `p` in `d ^ L_1 - 1`, then `W.w = min(w, a)`. -/
theorem w_eq_min {w : ℕ} (hw : W.p ^ w ∣ W.d ^ W.L 1 - 1)
    (hw' : ¬ W.p ^ (w + 1) ∣ W.d ^ W.L 1 - 1) : W.w = min w W.a := by
  apply le_antisymm
  · refine le_min ?_ W.w_le
    by_contra h
    have h1 : w + 1 ≤ W.a := by have := W.w_le; omega
    exact hw' ((W.le_w_iff h1).1 (by omega))
  · exact (W.le_w_iff (min_le_right _ _)).2 ((pow_dvd_pow _ (min_le_left _ _)).trans hw)

/-- `w` is finite when `d ^ L_1 ≠ 1`: there is an exact power `p ^ w` in `d ^ L_1 - 1`. -/
theorem exists_w (h : W.d ^ W.L 1 ≠ 1) :
    ∃ w, W.p ^ w ∣ W.d ^ W.L 1 - 1 ∧ ¬ W.p ^ (w + 1) ∣ W.d ^ W.L 1 - 1 := by
  have h1 : 1 ≤ W.d ^ W.L 1 := Nat.one_le_pow _ _ W.d_pos
  obtain ⟨k, n, hn, hx⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (n := W.d ^ W.L 1 - 1) (by omega) W.p W.prime.one_lt.ne'
  refine ⟨k, hx ▸ dvd_mul_right _ _, fun hd => hn ?_⟩
  rw [hx, pow_succ] at hd
  exact (Nat.mul_dvd_mul_iff_left (pow_pos W.prime.pos k)).1 hd

/-! ### The lifting-the-exponent hypothesis -/

theorem LTE_of_liftsAt {c : ℕ} (hl : LiftsAt W.p c) (hc : W.p ^ c ∣ W.d ^ W.L 1 - 1) :
    W.LTE := by
  intro b hwb hba
  have hb2 : 2 ≤ b := by have := W.one_le_w; omega
  have hnd : ¬ W.p ^ (b - 1 + 1) ∣ W.d ^ W.L 1 - 1 := by
    rw [Nat.sub_add_cancel (by omega), ← W.le_w_iff hba]
    omega
  have h := ordPow_succ_of_liftsAt W.prime W.not_dvd_d hl hc (b := b - 1) (by omega) hnd
  rw [Nat.sub_add_cancel (by omega)] at h
  exact h

/-- Lemma 2.2 (lifting the exponent) holds for odd `p`. -/
theorem LTE_of_odd (hp : W.p ≠ 2) : W.LTE :=
  W.LTE_of_liftsAt (liftsAt_of_odd W.prime hp) (pow_dvd_pow_ordPow_sub_one W.d_pos _ 1)

/-- Remark 5.4(iii): Lemma 2.2 holds verbatim for `p = 2` and `d ≡ 1 (mod 4)`. -/
theorem LTE_of_two (hp : W.p = 2) (hd : W.d % 4 = 1) : W.LTE := by
  have h1 : LiftsAt W.p 2 := by rw [hp]; exact liftsAt_two
  have h2 : W.p ^ 2 ∣ W.d ^ W.L 1 - 1 := by
    unfold L
    rw [hp]
    exact four_dvd_pow_ordPow_sub_one hd
  exact W.LTE_of_liftsAt h1 h2

theorem LTE_or_of_odd (hp : W.p ≠ 2) : W.LTE ∨ W.s = W.a := Or.inl (W.LTE_of_odd hp)

theorem LTE_or_of_two (hp : W.p = 2) (hd : W.d % 4 = 1) : W.LTE ∨ W.s = W.a :=
  Or.inl (W.LTE_of_two hp hd)

/-- The case `c ≡ 0 (mod p ^ a)`. -/
theorem LTE_or_of_dvd_c (hc : W.p ^ W.a ∣ W.c) : W.LTE ∨ W.s = W.a :=
  Or.inr (le_antisymm W.s_le ((le_capVal_iff le_rfl).2 hc))

/-! ### Lemma 2.2 -/

/-- `L_0 = 1`. -/
theorem L_zero : W.L 0 = 1 := by
  have : Subsingleton (ZMod (W.p ^ 0)) := by rw [pow_zero]; infer_instance
  exact orderOf_eq_one_iff.2 (Subsingleton.elim _ _)

/-- Lemma 2.2: `L_1 ∣ p - 1` (every prime). -/
theorem L_one_dvd : W.L 1 ∣ W.p - 1 := ordPow_one_dvd W.prime W.not_dvd_d

/-- Lemma 2.2, last clause, first half (every prime): `L_b = L_1` for `1 ≤ b ≤ w`. -/
theorem L_eq_L_one {b : ℕ} (hb : 1 ≤ b) (hbw : b ≤ W.w) : W.L b = W.L 1 :=
  ordPow_eq_ordPow_one W.d_pos hb ((W.le_w_iff (hbw.trans W.w_le)).1 hbw)

/-- Lemma 2.2 under the lifting-the-exponent hypothesis: `L_b = L_1 p ^ max(0, b - w)` for
`1 ≤ b ≤ a` (natural subtraction; `w` capped at `a`, which changes nothing for `b ≤ a`). -/
theorem L_eq_of_LTE (h : W.LTE) {b : ℕ} (hb : 1 ≤ b) (hba : b ≤ W.a) :
    W.L b = W.L 1 * W.p ^ (b - W.w) := by
  induction b, hb using Nat.le_induction with
  | base => rw [Nat.sub_eq_zero_of_le W.one_le_w, pow_zero, mul_one]
  | succ b hb ih =>
    by_cases hbw : b + 1 ≤ W.w
    · rw [Nat.sub_eq_zero_of_le hbw, pow_zero, mul_one]
      exact W.L_eq_L_one (by omega) hbw
    · rw [h (b + 1) (by omega) hba, Nat.add_sub_cancel, ih (by omega),
        show b + 1 - W.w = (b - W.w) + 1 by omega, pow_succ]
      ring

/-- Lemma 2.2 (lifting the exponent), odd `p`: `L_b = L_1 p ^ max(0, b - w)` for
`1 ≤ b ≤ a`. -/
theorem L_eq_of_odd (hp : W.p ≠ 2) {b : ℕ} (hb : 1 ≤ b) (hba : b ≤ W.a) :
    W.L b = W.L 1 * W.p ^ (b - W.w) :=
  W.L_eq_of_LTE (W.LTE_of_odd hp) hb hba

/-- Lemma 2.2 for `p = 2` and `d ≡ 1 (mod 4)` (Remark 5.4(iii)). -/
theorem L_eq_of_two (hp : W.p = 2) (hd : W.d % 4 = 1) {b : ℕ} (hb : 1 ≤ b) (hba : b ≤ W.a) :
    W.L b = W.L 1 * W.p ^ (b - W.w) :=
  W.L_eq_of_LTE (W.LTE_of_two hp hd) hb hba

/-- Lemma 2.2: `L_b = p L_{b-1}` iff `b ≥ w + 1` (for `1 ≤ b ≤ a`, under the lifting
hypothesis). -/
theorem L_eq_mul_iff (h : W.LTE) {b : ℕ} (hb : 1 ≤ b) (hba : b ≤ W.a) :
    W.L b = W.p * W.L (b - 1) ↔ W.w + 1 ≤ b := by
  refine ⟨fun hL => ?_, fun hwb => h b (by omega) hba⟩
  by_contra hlt
  have hp2 := W.prime.two_le
  have hL1 := W.L_pos 1
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · obtain rfl : b = 1 := by omega
    rw [Nat.sub_self, L_zero, mul_one] at hL
    have := Nat.le_of_dvd (by omega) W.L_one_dvd
    omega
  · rw [W.L_eq_L_one hb (by omega), W.L_eq_L_one (b := b - 1) (by omega) (by omega)] at hL
    nlinarith

/-- Lemma 2.2, odd `p`: `L_b = p L_{b-1}` iff `b ≥ w + 1`. -/
theorem L_eq_mul_iff_of_odd (hp : W.p ≠ 2) {b : ℕ} (hb : 1 ≤ b) (hba : b ≤ W.a) :
    W.L b = W.p * W.L (b - 1) ↔ W.w + 1 ≤ b :=
  W.L_eq_mul_iff (W.LTE_of_odd hp) hb hba

/-- Lemma 2.2, `p = 2`, `d ≡ 1 (mod 4)`: `L_b = 2 L_{b-1}` iff `b ≥ w + 1`. -/
theorem L_eq_mul_iff_of_two (hp : W.p = 2) (hd : W.d % 4 = 1) {b : ℕ} (hb : 1 ≤ b)
    (hba : b ≤ W.a) : W.L b = W.p * W.L (b - 1) ↔ W.w + 1 ≤ b :=
  W.L_eq_mul_iff (W.LTE_of_two hp hd) hb hba

private theorem orderOf_d_pow_L {b : ℕ} (h : W.LTE) (hwb : W.w + 1 ≤ b) (hba : b ≤ W.a) :
    orderOf ((W.d : ZMod (W.p ^ b)) ^ W.L (b - 1)) = W.p := by
  have hL : W.L b = W.p * W.L (b - 1) := h b (by omega) hba
  rw [orderOf_pow_of_dvd (W.L_pos _).ne' (W.L_dvd_L (Nat.sub_le b 1))]
  change W.L b / W.L (b - 1) = W.p
  rw [hL, Nat.mul_div_cancel _ (W.L_pos _)]

/-- Lemma 2.2: for `w + 1 ≤ b ≤ a` the residues `d ^ (i L_{b-1}) mod p ^ b`, `0 ≤ i < p`, are
pairwise distinct: there are exactly `p` of them. -/
theorem card_residues (h : W.LTE) {b : ℕ} (hwb : W.w + 1 ≤ b) (hba : b ≤ W.a) :
    ((Finset.range W.p).image fun i => (W.d : ZMod (W.p ^ b)) ^ (i * W.L (b - 1))).card =
      W.p := by
  have hf : (fun i => (W.d : ZMod (W.p ^ b)) ^ (i * W.L (b - 1))) =
      fun i => ((W.d : ZMod (W.p ^ b)) ^ W.L (b - 1)) ^ i :=
    funext fun i => by rw [mul_comm, pow_mul]
  rw [hf, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have := W.orderOf_d_pow_L h hwb hba
  exact pow_injOn_Iio_orderOf (by rw [this]; exact Finset.mem_range.1 hi)
    (by rw [this]; exact Finset.mem_range.1 hj) hij

/-- Lemma 2.2: for `w + 1 ≤ b ≤ a`, the residues `d ^ (i L_{b-1}) mod p ^ b`, `0 ≤ i < p`, are
exactly the residues `1 + β p ^ (b - 1)`, `0 ≤ β < p` (and by `card_residues` they are
pairwise distinct). -/
theorem residues_eq (h : W.LTE) {b : ℕ} (hwb : W.w + 1 ≤ b) (hba : b ≤ W.a) :
    (Finset.range W.p).image (fun i => (W.d : ZMod (W.p ^ b)) ^ (i * W.L (b - 1))) =
      (Finset.range W.p).image
        (fun β : ℕ => 1 + (β : ZMod (W.p ^ b)) * (W.p : ZMod (W.p ^ b)) ^ (b - 1)) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have hdvd : W.p ^ (b - 1) ∣ W.d ^ (i * W.L (b - 1)) - 1 :=
      (pow_dvd_pow_sub_one_iff W.d_pos _ _).2 (dvd_mul_left _ _)
    obtain ⟨q, hq⟩ := hdvd
    have h1 : 1 ≤ W.d ^ (i * W.L (b - 1)) := Nat.one_le_pow _ _ W.d_pos
    have hdn : W.d ^ (i * W.L (b - 1)) = 1 + W.p ^ (b - 1) * q := by omega
    have hdn' : (W.d : ZMod (W.p ^ b)) ^ (i * W.L (b - 1)) =
        1 + (W.p : ZMod (W.p ^ b)) ^ (b - 1) * (q : ZMod (W.p ^ b)) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (W.p ^ b)) hdn
    have hqm : (q : ZMod (W.p ^ b)) = ((q % W.p : ℕ) : ZMod (W.p ^ b)) +
        (W.p : ZMod (W.p ^ b)) * ((q / W.p : ℕ) : ZMod (W.p ^ b)) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (W.p ^ b)) (Nat.mod_add_div q W.p).symm
    have hpb : (W.p : ZMod (W.p ^ b)) ^ (b - 1) * (W.p : ZMod (W.p ^ b)) = 0 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), ← Nat.cast_pow, ZMod.natCast_self]
    refine Finset.mem_image.2 ⟨q % W.p, Finset.mem_range.2 (Nat.mod_lt _ W.prime.pos), ?_⟩
    rw [hdn', hqm]
    linear_combination (-1 : ZMod (W.p ^ b)) * ((q / W.p : ℕ) : ZMod (W.p ^ b)) * hpb
  · rw [W.card_residues h hwb hba]
    exact (Finset.card_image_le).trans (Finset.card_range _).le

/-- Lemma 2.2, last clause (every prime): for `1 ≤ b ≤ w`, if `d ^ i ≡ d ^ j (mod p)` then
`d ^ i ≡ d ^ j (mod p ^ b)`. -/
theorem pow_eq_pow_of_le_w {b : ℕ} (hb : 1 ≤ b) (hbw : b ≤ W.w) {i j : ℕ}
    (h : (W.d : ZMod W.p) ^ i = (W.d : ZMod W.p) ^ j) :
    (W.d : ZMod (W.p ^ b)) ^ i = (W.d : ZMod (W.p ^ b)) ^ j := by
  have hord : orderOf (W.d : ZMod (W.p ^ b)) = orderOf (W.d : ZMod W.p) := by
    have h1 := W.L_eq_L_one hb hbw
    unfold L ordPow at h1
    rw [h1]
    have key : ∀ n, n = W.p → orderOf ((W.d : ℕ) : ZMod n) = orderOf (W.d : ZMod W.p) := by
      rintro n rfl
      rfl
    exact key _ (pow_one _)
  have hfin : IsOfFinOrder (W.d : ZMod (W.p ^ b)) := orderOf_pos_iff.1 (W.L_pos b)
  have hfin1 : IsOfFinOrder (W.d : ZMod W.p) := orderOf_pos_iff.1 (by rw [← hord]; exact W.L_pos b)
  rw [hfin1.pow_eq_pow_iff_modEq] at h
  rw [hfin.pow_eq_pow_iff_modEq, hord]
  exact h

/-- Lemma 2.2, last clause (every prime): for `1 ≤ b ≤ w`, reduction modulo `p` is injective on
the powers of `d` modulo `p ^ b`. -/
theorem injOn_castHom {b : ℕ} (hb : 1 ≤ b) (hbw : b ≤ W.w) :
    Set.InjOn (ZMod.castHom (dvd_pow_self W.p (by omega : b ≠ 0)) (ZMod W.p))
      (Submonoid.powers (W.d : ZMod (W.p ^ b))) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  simp only [map_pow, map_natCast] at hij
  exact W.pow_eq_pow_of_le_w hb hbw hij

/-- Lemma 2.2 for every prime: `L_2 = L_1` or `L_2 = p L_1`. -/
theorem L_two_eq_or : W.L 2 = W.L 1 ∨ W.L 2 = W.p * W.L 1 := by
  have h1 : W.p ∣ W.d ^ W.L 1 - 1 := by
    have := pow_dvd_pow_ordPow_sub_one W.d_pos W.p 1
    rwa [pow_one] at this
  have hle : 1 ≤ W.d ^ W.L 1 := Nat.one_le_pow _ _ W.d_pos
  have hz : ((W.p : ℕ) : ℤ) ∣ ((W.d : ℤ) ^ W.L 1) - 1 := by
    have := Int.natCast_dvd_natCast.2 h1
    rwa [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one] at this
  have h2 := dvd_sub_pow_of_dvd_sub hz 1
  rw [pow_one, one_pow, ← pow_mul] at h2
  have hle2 : 1 ≤ W.d ^ (W.L 1 * W.p) := Nat.one_le_pow _ _ W.d_pos
  have h3 : W.p ^ 2 ∣ W.d ^ (W.L 1 * W.p) - 1 := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub hle2]
    push_cast
    exact h2
  have h4 : W.L 2 ∣ W.L 1 * W.p := (pow_dvd_pow_sub_one_iff W.d_pos _ _).1 h3
  obtain ⟨k, hk⟩ := W.L_dvd_L (show 1 ≤ 2 by norm_num)
  rw [hk] at h4
  have hkp : k ∣ W.p := Nat.dvd_of_mul_dvd_mul_left (W.L_pos 1) h4
  rcases (Nat.dvd_prime W.prime).1 hkp with rfl | rfl
  · left; rw [hk, mul_one]
  · right; rw [hk, mul_comm]

/-! ### The index `κ` -/

/-- Section 1: the two expressions for `κ`,
`⌈min(a, w + s)/e⌉ = min(⌈a/e⌉, 1 + ⌊(w - 1 + s)/e⌋)`.

Here `w` is the capped `W.w = min(w, a)`. Capping is harmless: if the true `w` is `≥ a`
(including `w = ∞`), then `min(a, w + s) = a` both with the true and with the capped `w`, and
in the second expression the term `1 + ⌊(w - 1 + s)/e⌋ = ⌈(w + s)/e⌉ ≥ ⌈a/e⌉` both for the true
`w` (where it is `∞` if `w = ∞`) and for the capped one, so the minimum is `⌈a/e⌉` in all
cases. -/
theorem kappa_eq_min :
    W.kappa = min ((W.a + W.e - 1) / W.e) (1 + (W.w - 1 + W.s) / W.e) := by
  have he := W.one_le_e
  have hw := W.one_le_w
  have ha := W.one_le_a
  rw [show W.w - 1 + W.s = W.w + W.s - 1 by omega, ← ceilDiv_eq (by omega) he]
  unfold kappa a'
  rcases le_total W.a (W.w + W.s) with h | h
  · rw [min_eq_left h, min_eq_left (Nat.div_le_div_right (by omega))]
  · rw [min_eq_right h, min_eq_right (Nat.div_le_div_right (by omega))]

/-- `κ = 1` iff `min(a, w + s) ≤ e`. -/
theorem kappa_eq_one_iff_a'_le : W.kappa = 1 ↔ W.a' ≤ W.e := by
  have ha' : 1 ≤ W.a' := by
    have := W.one_le_a
    have := W.one_le_w
    unfold a'
    omega
  exact ceilDiv_eq_one_iff ha' W.one_le_e

/-- Theorem 1.2(4), the arithmetic criterion: `κ = 1` iff `e = a` or `w + s ≤ e`, with the
capped `w = W.w`. This is equivalent to the same criterion with the true `w`: see
`kappa_eq_one_iff_of_val` (`w` finite) and `kappa_eq_one_iff_of_pow_eq_one` (`w = ∞`). -/
theorem kappa_eq_one_iff : W.kappa = 1 ↔ W.e = W.a ∨ W.w + W.s ≤ W.e := by
  rw [kappa_eq_one_iff_a'_le]
  have := W.e_le
  unfold a'
  omega

/-- Theorem 1.2(4) with the true defect: if `p ^ w` is the exact power of `p` in
`d ^ L_1 - 1`, then `κ = 1` iff `e = a` or `w + s ≤ e`. -/
theorem kappa_eq_one_iff_of_val {w : ℕ} (hw : W.p ^ w ∣ W.d ^ W.L 1 - 1)
    (hw' : ¬ W.p ^ (w + 1) ∣ W.d ^ W.L 1 - 1) :
    W.kappa = 1 ↔ W.e = W.a ∨ w + W.s ≤ W.e := by
  rw [kappa_eq_one_iff, W.w_eq_min hw hw']
  have := W.e_le
  omega

/-- Theorem 1.2(4) when `w = ∞` (`d ^ L_1 = 1`): `κ = 1` iff `e = a`. -/
theorem kappa_eq_one_iff_of_pow_eq_one (h : W.d ^ W.L 1 = 1) : W.kappa = 1 ↔ W.e = W.a := by
  rw [kappa_eq_one_iff, W.w_eq_a_of_pow_eq_one h]
  have := W.e_le
  omega

/-- If `e = 1` and `s = 0` then `κ = min(w, a)`. -/
theorem kappa_eq_w (he : W.e = 1) (hs : W.s = 0) : W.kappa = W.w := by
  unfold kappa a'
  rw [he, hs, add_zero, Nat.add_sub_cancel, Nat.div_one, min_eq_right W.w_le]

/-! ### Corollary 5.2 (Collatz) -/

/-- The Collatz walk `(p, d, m, c) = (3, 2, 3, 1)` modulo `3 ^ a`. -/
def collatz (a : ℕ) (ha : 1 ≤ a) : Walk where
  p := 3
  a := a
  d := 2
  m := 3
  c := 1
  prime := Nat.prime_three
  one_le_a := ha
  not_dvd_d := by decide
  dvd_m := dvd_rfl

section Collatz

variable (a : ℕ) (ha : 1 ≤ a)

theorem collatz_e : (collatz a ha).e = 1 := capVal_self Nat.prime_three ha

theorem collatz_s : (collatz a ha).s = 0 :=
  capVal_of_not_dvd Nat.prime_three a (by change ¬ 3 ∣ 1; decide)

theorem collatz_L_one : (collatz a ha).L 1 = 2 := by
  change orderOf ((2 : ℕ) : ZMod (3 ^ 1)) = 2
  rw [orderOf_eq_iff (by norm_num)]
  decide

theorem collatz_w : (collatz a ha).w = 1 := by
  change capVal 3 a (2 ^ (collatz a ha).L 1 - 1) = 1
  rw [collatz_L_one]
  exact capVal_self Nat.prime_three ha

theorem collatz_a' : (collatz a ha).a' = 1 := by
  unfold a'
  rw [collatz_w, collatz_s]
  change min a 1 = 1
  omega

theorem collatz_kappa : (collatz a ha).kappa = 1 := by
  unfold kappa
  rw [collatz_a', collatz_e]

theorem collatz_LTE : (collatz a ha).LTE := (collatz a ha).LTE_of_odd (by change 3 ≠ 2; decide)

theorem collatz_ord : (collatz a ha).ord = 2 * 3 ^ (a - 1) := by
  have h := (collatz a ha).L_eq_of_LTE (collatz_LTE a ha) (b := a) ha le_rfl
  rw [collatz_L_one, collatz_w] at h
  exact h

/-- Corollary 5.2 (Collatz), arithmetic part: for `(p, d, m, c) = (3, 2, 3, 1)` and every
`a ≥ 1`, `e = 1`, `s = 0`, `w = v_3(2^2 - 1) = 1`, `κ = 1`, and `L = 2 · 3 ^ (a - 1)`. -/
theorem collatz_invariants :
    (collatz a ha).e = 1 ∧ (collatz a ha).s = 0 ∧ (collatz a ha).L 1 = 2 ∧
      (collatz a ha).w = 1 ∧ (collatz a ha).kappa = 1 ∧
      (collatz a ha).ord = 2 * 3 ^ (a - 1) :=
  ⟨collatz_e a ha, collatz_s a ha, collatz_L_one a ha, collatz_w a ha, collatz_kappa a ha,
    collatz_ord a ha⟩

end Collatz

/-! ### Corollary 5.3 (a lifting-the-exponent defect) -/

/-- Under the lifting hypothesis and `a ≥ 2`: `min(w, a) ≥ 2` iff `d ^ (p - 1) ≡ 1 (mod p ^ 2)`. -/
theorem two_le_w_iff (h : W.LTE) (ha : 2 ≤ W.a) :
    2 ≤ W.w ↔ W.d ^ (W.p - 1) ≡ 1 [MOD W.p ^ 2] := by
  rw [W.le_w_iff ha, Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ W.d_pos),
    pow_dvd_pow_sub_one_iff W.d_pos, pow_dvd_pow_sub_one_iff W.d_pos]
  change W.L 2 ∣ W.L 1 ↔ W.L 2 ∣ W.p - 1
  refine ⟨fun h2 => h2.trans W.L_one_dvd, fun h2 => ?_⟩
  by_cases hw : 2 ≤ W.w
  · rw [W.L_eq_L_one (by norm_num) hw]
  · have hL : W.L 2 = W.p * W.L (2 - 1) := h 2 (by omega) ha
    rw [hL] at h2
    have hp := W.prime.two_le
    have := Nat.le_of_dvd (by omega) (dvd_of_mul_right_dvd h2)
    omega

section Wieferich


theorem wief_e (hm : W.m = W.p) : W.e = 1 := by
  unfold e
  rw [hm]
  exact capVal_self W.prime W.one_le_a

theorem wief_s (hc : W.c = 1) : W.s = 0 := by
  unfold s
  rw [hc]
  exact capVal_of_not_dvd W.prime _ (fun h => W.prime.one_lt.ne' (Nat.dvd_one.1 h))

/-- In Corollary 5.3 `w` is finite: `2 ^ L_1 ≠ 1` (so `exists_w` applies). -/
theorem wief_pow_ne_one (hd : W.d = 2) : W.d ^ W.L 1 ≠ 1 := by
  rw [hd]
  have := W.L_pos 1
  have : 2 ≤ 2 ^ W.L 1 := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W.L 1 := Nat.pow_le_pow_right (by norm_num) this
  omega

/-- Corollary 5.3: for `d = 2`, `m = p`, `c = 1` (`p` odd), `κ = min(a, w)` (here `W.w`). -/
theorem wief_kappa (hm : W.m = W.p) (hc : W.c = 1) : W.kappa = W.w :=
  W.kappa_eq_w (W.wief_e hm) (W.wief_s hc)

/-- Corollary 5.3 with the true (finite) defect `w`: `κ = min(a, w)`. -/
theorem wief_kappa_of_val (hm : W.m = W.p) (hc : W.c = 1) {w : ℕ} (hw : W.p ^ w ∣ W.d ^ W.L 1 - 1)
    (hw' : ¬ W.p ^ (w + 1) ∣ W.d ^ W.L 1 - 1) : W.kappa = min W.a w := by
  rw [W.wief_kappa hm hc, W.w_eq_min hw hw', min_comm]

/-- Corollary 5.3: for `d = 2`, `m = p`, `c = 1`, `p` odd and `a ≥ 2`: `w ≥ 2` iff
`2 ^ (p - 1) ≡ 1 (mod p ^ 2)` (`p` is a base-2 Wieferich prime). -/
theorem wief_two_le_w_iff (hd : W.d = 2) (hp : W.p ≠ 2) (ha : 2 ≤ W.a) :
    2 ≤ W.w ↔ 2 ^ (W.p - 1) ≡ 1 [MOD W.p ^ 2] := by
  have h := W.two_le_w_iff (W.LTE_of_odd hp) ha
  rwa [hd] at h

/-- Corollary 5.3: for `d = 2`, `m = p`, `c = 1`, `p` odd: `κ = 1` iff `a = 1` or `p` is not a
base-2 Wieferich prime. -/
theorem wief_kappa_eq_one_iff (hd : W.d = 2) (hm : W.m = W.p) (hc : W.c = 1) (hp : W.p ≠ 2) :
    W.kappa = 1 ↔ W.a = 1 ∨ ¬ 2 ^ (W.p - 1) ≡ 1 [MOD W.p ^ 2] := by
  rw [W.wief_kappa hm hc]
  have h1 := W.one_le_w
  have h2 := W.w_le
  rcases Nat.lt_or_ge W.a 2 with ha | ha
  · omega
  · rw [← W.wief_two_le_w_iff hd hp ha]
    omega

end Wieferich

/-- Corollary 5.3, general form (every prime): if `e = 1`, `s = 0` and `a = 2`, then `κ = 2` iff
`p ∤ ord_{p^2}(d)`. -/
theorem kappa_eq_two_iff (he : W.e = 1) (hs : W.s = 0) (ha : W.a = 2) :
    W.kappa = 2 ↔ ¬ W.p ∣ W.L 2 := by
  rw [W.kappa_eq_w he hs]
  have hp2 := W.prime.two_le
  have hL1 := W.L_pos 1
  have hL1p : ¬ W.p ∣ W.L 1 := fun h => by
    have := Nat.le_of_dvd hL1 h
    have := Nat.le_of_dvd (by omega) W.L_one_dvd
    omega
  have hw : W.w = 2 ↔ W.L 2 = W.L 1 := by
    have h1 := W.w_le
    rw [ha] at h1
    have key : 2 ≤ W.w ↔ W.p ^ 2 ∣ W.d ^ W.L 1 - 1 := W.le_w_iff (by omega)
    rw [pow_dvd_pow_sub_one_iff W.d_pos] at key
    change 2 ≤ W.w ↔ W.L 2 ∣ W.L 1 at key
    constructor
    · intro h2
      exact Nat.dvd_antisymm (key.1 (by omega)) (W.L_dvd_L (by norm_num))
    · intro h2
      have := key.2 (by rw [h2])
      omega
  rw [hw]
  rcases W.L_two_eq_or with h | h
  · rw [h]
    exact ⟨fun _ => hL1p, fun _ => rfl⟩
  · rw [h]
    refine ⟨fun h' => absurd h'.symm (by nlinarith), fun h' => absurd (dvd_mul_right _ _) h'⟩

/-- Corollary 5.3, general form: if `e = 1`, `s = 0` and `a = 2`, then `κ = 1` iff
`p ∣ ord_{p^2}(d)`. -/
theorem kappa_eq_one_iff_of_a_two (he : W.e = 1) (hs : W.s = 0) (ha : W.a = 2) :
    W.kappa = 1 ↔ W.p ∣ W.L 2 := by
  have h1 := W.kappa_eq_two_iff he hs ha
  have h2 : W.kappa = W.w := W.kappa_eq_w he hs
  have h3 := W.one_le_w
  have h4 := W.w_le
  rw [ha] at h4
  by_cases h : W.p ∣ W.L 2 <;> simp only [h, not_true_eq_false, not_false_eq_true,
    iff_false, iff_true] at h1 ⊢ <;> omega

/-! ### The example after Corollary 5.1 -/

/-- The walk `(p, a, d, m, c) = (3, 2, 8, 0, 3)` of the example after Corollary 5.1. -/
def restartExample : Walk where
  p := 3
  a := 2
  d := 8
  m := 0
  c := 3
  prime := Nat.prime_three
  one_le_a := by norm_num
  not_dvd_d := by decide
  dvd_m := dvd_zero 3

theorem restartExample_L_one : restartExample.L 1 = 2 := by
  change orderOf ((8 : ℕ) : ZMod (3 ^ 1)) = 2
  rw [orderOf_eq_iff (by norm_num)]
  decide

/-- Example after Corollary 5.1: for `(p, a, d, m, c) = (3, 2, 8, 0, 3)`, `e = 2 = a`, `s = 1`,
`w = 2`, so `w + s = 3 > e`, and yet `κ = 1` (the alternative `e = a` cannot be dropped). -/
theorem restartExample_invariants :
    restartExample.e = 2 ∧ restartExample.a = 2 ∧ restartExample.s = 1 ∧
      restartExample.w = 2 ∧ restartExample.e < restartExample.w + restartExample.s ∧
      restartExample.kappa = 1 := by
  have he : restartExample.e = 2 := by change capVal 3 2 0 = 2; decide
  have hs : restartExample.s = 1 := by change capVal 3 2 3 = 1; decide
  have hw : restartExample.w = 2 := by
    change capVal 3 2 (8 ^ restartExample.L 1 - 1) = 2
    rw [restartExample_L_one]
    decide
  refine ⟨he, rfl, hs, hw, by omega, ?_⟩
  unfold kappa a'
  rw [he, hs, hw]
  rfl

/-! ### Remark 5.4(iii): `p = 2`, `d ≡ 3 (mod 4)` -/

/-- The walk `(p, a, d, m, c) = (2, 3, 3, 2, 1)` of Remark 5.4(iii). -/
def twoExample : Walk where
  p := 2
  a := 3
  d := 3
  m := 2
  c := 1
  prime := Nat.prime_two
  one_le_a := by norm_num
  not_dvd_d := by decide
  dvd_m := dvd_rfl

theorem twoExample_L_one : twoExample.L 1 = 1 := by
  change orderOf ((3 : ℕ) : ZMod (2 ^ 1)) = 1
  rw [orderOf_eq_iff (by norm_num)]
  decide

theorem twoExample_L_two : twoExample.L 2 = 2 := by
  change orderOf ((3 : ℕ) : ZMod (2 ^ 2)) = 2
  rw [orderOf_eq_iff (by norm_num)]
  decide

theorem twoExample_ord : twoExample.ord = 2 := by
  change orderOf ((3 : ℕ) : ZMod (2 ^ 3)) = 2
  rw [orderOf_eq_iff (by norm_num)]
  decide

theorem twoExample_w : twoExample.w = 1 := by
  change capVal 2 3 (3 ^ twoExample.L 1 - 1) = 1
  rw [twoExample_L_one]
  decide

/-- Remark 5.4(iii): for `(p, a, d, m, c) = (2, 3, 3, 2, 1)`, `ord_8 3 = ord_4 3 = 2`, so the
lifting-the-exponent property fails (`w = 1 < 3` but `L_3 ≠ 2 L_2`), while `κ = 1`. -/
theorem twoExample_invariants :
    twoExample.ord = 2 ∧ twoExample.L 2 = 2 ∧ twoExample.w = 1 ∧ twoExample.e = 1 ∧
      twoExample.s = 0 ∧ twoExample.kappa = 1 ∧ ¬ twoExample.LTE := by
  have he : twoExample.e = 1 := by change capVal 2 3 2 = 1; decide
  have hs : twoExample.s = 0 := by change capVal 2 3 1 = 0; decide
  refine ⟨twoExample_ord, twoExample_L_two, twoExample_w, he, hs, ?_, fun h => ?_⟩
  · unfold kappa a'
    rw [he, hs, twoExample_w]
    rfl
  · have h3 := h 3 (by rw [twoExample_w]; norm_num) le_rfl
    change twoExample.ord = 2 * twoExample.L 2 at h3
    rw [twoExample_ord, twoExample_L_two] at h3
    omega

end Walk

end AffineWalk
