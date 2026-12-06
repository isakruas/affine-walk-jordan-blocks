/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  The finite and explicit claims of the paper that compare with the literature:
  * the paragraph after Corollary 5.3: the base-2 Wieferich primes `1093` and `3511`
    (`w = 2` exactly, `ord_p 2 = ord_{p^2} 2`, largest Jordan block of size exactly `2`);
  * Section 7 (Related work): Matthews' closed form for `Q_T(3)^k` (all `k ≥ 1`), identified
    with `Q = P/2` for the Collatz walk modulo `3`, and the restart identity it implies for
    `a = 1`; the Feix–Muriel–Rouet chain modulo `2^k`: `M_k^k = J` and minimal polynomial
    `x^k (x - 1)` (all `k ≥ 1`);
  * Section 7: `M_k^t = J` for all `t ≥ k` (exact mixing on the side `p ∣ d`), and the
    congruence `2^{2·3^{n-2}} ≡ 1 + 3^{n-1} (mod 3^n)` of Tao's integrality argument (all `n ≥ 2`);
  * the paragraph after Corollary 5.2: for `a = 2` and `a = 3` the stationary law is the law of
    Tao's Syracuse random variable `Syrac(ℤ/3^a)`.
  All large modular exponentiations are checked by the kernel (`decide +kernel`, which uses the
  kernel's GMP arithmetic on `Nat`); nothing relies on compiled code.
-/
import AffineWalk.Spectrum

namespace AffineWalk

open Polynomial

/-! ### The base-2 Wieferich primes `1093` and `3511` (paragraph after Corollary 5.3) -/

private theorem orderOf_natCast_eq {n x k : ℕ} (hk : x ^ k % n = 1 % n)
    (hk' : ∀ q, q.Prime → q ∣ k → x ^ (k / q) % n ≠ 1 % n) : orderOf (x : ZMod n) = k := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    exact hk
  · intro q hq hd
    rw [← Nat.cast_pow, ← Nat.cast_one, Ne, ZMod.natCast_eq_natCast_iff']
    exact hk' q hq hd

private theorem eq_of_prime_dvd_prime {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (h : q ∣ r) :
    q = r := (Nat.prime_dvd_prime_iff_eq hq hr).1 h

private theorem prime_dvd_364 {q : ℕ} (hq : q.Prime) (h : q ∣ 364) : q = 2 ∨ q = 7 ∨ q = 13 := by
  rw [show (364 : ℕ) = 2 ^ 2 * 7 * 13 by norm_num] at h
  rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
    · exact Or.inl (eq_of_prime_dvd_prime hq Nat.prime_two (hq.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inl (eq_of_prime_dvd_prime hq (by norm_num) h2))
  · exact Or.inr (Or.inr (eq_of_prime_dvd_prime hq (by norm_num) h1))

private theorem prime_dvd_1755 {q : ℕ} (hq : q.Prime) (h : q ∣ 1755) :
    q = 3 ∨ q = 5 ∨ q = 13 := by
  rw [show (1755 : ℕ) = 3 ^ 3 * 5 * 13 by norm_num] at h
  rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
    · exact Or.inl (eq_of_prime_dvd_prime hq Nat.prime_three (hq.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inl (eq_of_prime_dvd_prime hq (by norm_num) h2))
  · exact Or.inr (Or.inr (eq_of_prime_dvd_prime hq (by norm_num) h1))

private theorem orderOf_two_1093 (b : ℕ) (hb : b = 1 ∨ b = 2) :
    orderOf ((2 : ℕ) : ZMod (1093 ^ b)) = 364 := by
  rcases hb with rfl | rfl <;>
  · refine orderOf_natCast_eq (by decide +kernel) fun q hq hd => ?_
    rcases prime_dvd_364 hq hd with rfl | rfl | rfl <;> decide +kernel

private theorem orderOf_two_3511 (b : ℕ) (hb : b = 1 ∨ b = 2) :
    orderOf ((2 : ℕ) : ZMod (3511 ^ b)) = 1755 := by
  rcases hb with rfl | rfl <;>
  · refine orderOf_natCast_eq (by decide +kernel) fun q hq hd => ?_
    rcases prime_dvd_1755 hq hd with rfl | rfl | rfl <;> decide +kernel

/-- The paragraph after Corollary 5.3, arithmetic of `p = 1093`: `p` is prime,
`2^(p-1) ≡ 1 (mod p^2)` (a base-2 Wieferich prime) but `2^(p-1) ≢ 1 (mod p^3)`,
`ord_p 2 = ord_{p^2} 2 = 364`, and `v_p(2^364 - 1) = 2` exactly (`w = 2`). -/
theorem wieferich_1093 :
    Nat.Prime 1093 ∧ 2 ^ (1093 - 1) ≡ 1 [MOD 1093 ^ 2] ∧ ¬ 2 ^ (1093 - 1) ≡ 1 [MOD 1093 ^ 3] ∧
      orderOf (2 : ZMod 1093) = 364 ∧ orderOf (2 : ZMod (1093 ^ 2)) = 364 ∧
      1093 ^ 2 ∣ 2 ^ 364 - 1 ∧ ¬ 1093 ^ 3 ∣ 2 ^ 364 - 1 := by
  have h1 := orderOf_two_1093 1 (Or.inl rfl)
  have h2 := orderOf_two_1093 2 (Or.inr rfl)
  rw [Nat.cast_ofNat, pow_one] at h1
  rw [Nat.cast_ofNat] at h2
  exact ⟨by norm_num, by decide +kernel, by decide +kernel, h1, h2, by decide +kernel,
    by decide +kernel⟩

/-- The paragraph after Corollary 5.3, arithmetic of `p = 3511`: `p` is prime,
`2^(p-1) ≡ 1 (mod p^2)` but `2^(p-1) ≢ 1 (mod p^3)`, `ord_p 2 = ord_{p^2} 2 = 1755`, and
`v_p(2^1755 - 1) = 2` exactly (`w = 2`). -/
theorem wieferich_3511 :
    Nat.Prime 3511 ∧ 2 ^ (3511 - 1) ≡ 1 [MOD 3511 ^ 2] ∧ ¬ 2 ^ (3511 - 1) ≡ 1 [MOD 3511 ^ 3] ∧
      orderOf (2 : ZMod 3511) = 1755 ∧ orderOf (2 : ZMod (3511 ^ 2)) = 1755 ∧
      3511 ^ 2 ∣ 2 ^ 1755 - 1 ∧ ¬ 3511 ^ 3 ∣ 2 ^ 1755 - 1 := by
  have h1 := orderOf_two_3511 1 (Or.inl rfl)
  have h2 := orderOf_two_3511 2 (Or.inr rfl)
  rw [Nat.cast_ofNat, pow_one] at h1
  rw [Nat.cast_ofNat] at h2
  exact ⟨by norm_num, by decide +kernel, by decide +kernel, h1, h2, by decide +kernel,
    by decide +kernel⟩

namespace Walk

private theorem wief_exact (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) {ℓ : ℕ}
    (hL : (wiefWalk p a hp hp2 ha).L 1 = ℓ) (h2 : p ^ 2 ∣ 2 ^ ℓ - 1)
    (h3 : ¬ p ^ 3 ∣ 2 ^ ℓ - 1) :
    (wiefWalk p a hp hp2 ha).w = min 2 a ∧ (wiefWalk p a hp hp2 ha).kappa = min a 2 := by
  have hw2 : (wiefWalk p a hp hp2 ha).p ^ 2 ∣
      (wiefWalk p a hp hp2 ha).d ^ (wiefWalk p a hp hp2 ha).L 1 - 1 := by
    rw [hL]; exact h2
  have hw3 : ¬ (wiefWalk p a hp hp2 ha).p ^ (2 + 1) ∣
      (wiefWalk p a hp hp2 ha).d ^ (wiefWalk p a hp hp2 ha).L 1 - 1 := by
    rw [hL]; exact h3
  exact ⟨(wiefWalk p a hp hp2 ha).w_eq_min hw2 hw3,
    (wiefWalk p a hp hp2 ha).wief_kappa_of_val rfl rfl hw2 hw3⟩

private theorem wief_jordan (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a)
    (hk : (wiefWalk p a hp hp2 ha).kappa = 2) :
    IsGreatest (Set.range (jordanIndex ((wiefWalk p a hp hp2 ha).P ℂ))) 2 ∧
      jordanIndex ((wiefWalk p a hp hp2 ha).P ℂ) 1 = 2 ∧
      ¬ IsDiagonalizable ((wiefWalk p a hp hp2 ha).P ℂ) := by
  have hL := (wiefWalk p a hp hp2 ha).LTE_or_of_odd hp2
  refine ⟨hk ▸ (wiefWalk p a hp hp2 ha).isGreatest_jordanIndex_P hL,
    hk ▸ (wiefWalk p a hp hp2 ha).jordanIndex_P_one hL, ?_⟩
  rw [(wiefWalk p a hp hp2 ha).isDiagonalizable_P_iff hL, hk]
  omega

/-- `L_1 = ord_1093 2 = 364` for the walk `(1093, a, 2, 1093, 1)`. -/
theorem wiefWalk_1093_L_one (a : ℕ) (hp : Nat.Prime 1093) (hp2 : 1093 ≠ 2) (ha : 1 ≤ a) :
    (wiefWalk 1093 a hp hp2 ha).L 1 = 364 := by
  change ordPow 1093 2 1 = 364
  exact orderOf_two_1093 1 (Or.inl rfl)

/-- `L_1 = ord_3511 2 = 1755` for the walk `(3511, a, 2, 3511, 1)`. -/
theorem wiefWalk_3511_L_one (a : ℕ) (hp : Nat.Prime 3511) (hp2 : 3511 ≠ 2) (ha : 1 ≤ a) :
    (wiefWalk 3511 a hp hp2 ha).L 1 = 1755 := by
  change ordPow 3511 2 1 = 1755
  exact orderOf_two_3511 1 (Or.inl rfl)

/-- The paragraph after Corollary 5.3 for `p = 1093`: for the walk `(p, a, 2, p, 1)` and every
`a ≥ 1`, `min(w, a) = min(2, a)` (`w = 2` exactly) and `κ = min(a, 2)`; for every `a ≥ 2`,
`κ = 2`, the largest Jordan block of `P` has size exactly `2` (it occurs at the eigenvalue `1`),
and `P` is not diagonalizable. -/
theorem wiefWalk_1093 (a : ℕ) (hp : Nat.Prime 1093) (hp2 : 1093 ≠ 2) (ha : 1 ≤ a) :
    (wiefWalk 1093 a hp hp2 ha).w = min 2 a ∧ (wiefWalk 1093 a hp hp2 ha).kappa = min a 2 ∧
      (2 ≤ a → (wiefWalk 1093 a hp hp2 ha).kappa = 2 ∧
        IsGreatest (Set.range (jordanIndex ((wiefWalk 1093 a hp hp2 ha).P ℂ))) 2 ∧
        jordanIndex ((wiefWalk 1093 a hp hp2 ha).P ℂ) 1 = 2 ∧
        ¬ IsDiagonalizable ((wiefWalk 1093 a hp hp2 ha).P ℂ)) := by
  obtain ⟨hw, hk⟩ := wief_exact 1093 a hp hp2 ha (wiefWalk_1093_L_one a hp hp2 ha)
    (by decide +kernel) (by decide +kernel)
  refine ⟨hw, hk, fun ha2 => ?_⟩
  rw [min_eq_right ha2] at hk
  exact ⟨hk, wief_jordan 1093 a hp hp2 ha hk⟩

/-- The paragraph after Corollary 5.3 for `p = 3511`: for the walk `(p, a, 2, p, 1)` and every
`a ≥ 1`, `min(w, a) = min(2, a)` (`w = 2` exactly) and `κ = min(a, 2)`; for every `a ≥ 2`,
`κ = 2`, the largest Jordan block of `P` has size exactly `2` (it occurs at the eigenvalue `1`),
and `P` is not diagonalizable. -/
theorem wiefWalk_3511 (a : ℕ) (hp : Nat.Prime 3511) (hp2 : 3511 ≠ 2) (ha : 1 ≤ a) :
    (wiefWalk 3511 a hp hp2 ha).w = min 2 a ∧ (wiefWalk 3511 a hp hp2 ha).kappa = min a 2 ∧
      (2 ≤ a → (wiefWalk 3511 a hp hp2 ha).kappa = 2 ∧
        IsGreatest (Set.range (jordanIndex ((wiefWalk 3511 a hp hp2 ha).P ℂ))) 2 ∧
        jordanIndex ((wiefWalk 3511 a hp hp2 ha).P ℂ) 1 = 2 ∧
        ¬ IsDiagonalizable ((wiefWalk 3511 a hp hp2 ha).P ℂ)) := by
  obtain ⟨hw, hk⟩ := wief_exact 3511 a hp hp2 ha (wiefWalk_3511_L_one a hp hp2 ha)
    (by decide +kernel) (by decide +kernel)
  refine ⟨hw, hk, fun ha2 => ?_⟩
  rw [min_eq_right ha2] at hk
  exact ⟨hk, wief_jordan 3511 a hp hp2 ha hk⟩

end Walk

/-! ### The Collatz map on `ℕ` -/

/-- The Collatz map `T(n) = n/2` (`n` even), `(3n+1)/2` (`n` odd), on `ℕ`. -/
def collatzMap (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private theorem collatzMap_eq (n : ℕ) :
    collatzMap n = if n % 2 = 0 then n / 2 else 3 * (n / 2) + 2 := by
  unfold collatzMap
  split_ifs <;> omega

/-! ### Section 7: Matthews' closed form for `Q_T(3)^k` -/

/-- Matthews' matrix `Q_T(3)` for the Collatz map `T` (survey, Example 4.1):
`q_{ij} = #{x mod 6 : x ≡ i (mod 3), T(x) ≡ j (mod 3)} / 2`, written out. -/
def matthewsQ : Matrix (Fin 3) (Fin 3) ℚ := !![1 / 2, 0, 1 / 2; 0, 0, 1; 0, 1 / 2, 1 / 2]

/-- Matthews' closed form for `Q_T(3)^k` (survey, Example 4.1), with `s = (-1)^k`. -/
def matthewsPow (k : ℕ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1 / 2 ^ k, 1 / 3 * (1 + (-1) ^ k / 2 ^ (k + 1)) - 1 / 2 ^ (k + 1),
      1 / 3 * (2 - (-1) ^ k / 2 ^ (k + 1)) - 1 / 2 ^ (k + 1);
    0, 1 / 3 * (1 + (-1) ^ k / 2 ^ (k - 1)), 1 / 3 * (2 - (-1) ^ k / 2 ^ (k - 1));
    0, 1 / 3 * (1 - (-1) ^ k / 2 ^ k), 1 / 3 * (2 + (-1) ^ k / 2 ^ k)]

/-- `matthewsQ` is Matthews' matrix: `q_{ij} = #{x < 6 : x ≡ i, T(x) ≡ j (mod 3)} / 2`. -/
theorem matthewsQ_eq_card (i j : Fin 3) :
    matthewsQ i j =
      (((Finset.range 6).filter fun x => x % 3 = (i : ℕ) ∧ collatzMap x % 3 = (j : ℕ)).card : ℚ) /
        2 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Section 7: Matthews' closed form for `Q_T(3)^k` (survey, Example 4.1) holds for every
`k ≥ 1`. -/
theorem matthewsQ_pow (k : ℕ) (hk : 1 ≤ k) : matthewsQ ^ k = matthewsPow k := by
  induction k, hk using Nat.le_induction with
  | base =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matthewsQ, matthewsPow] <;> norm_num
  | succ k hk ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matthewsQ, matthewsPow, Matrix.mul_apply, Fin.sum_univ_three, pow_succ] <;> ring

/-- The matrix of `Q = P/2` in the basis of indicator functions: `Q_{ij} = (P 1_j)(i) / 2`. -/
theorem Walk.toMatrix'_halfP (W : Walk) (i j : ZMod W.N) :
    LinearMap.toMatrix' ((1 / 2 : ℚ) • W.P ℚ) i j =
      1 / 2 * ((if (W.d : ZMod W.N)⁻¹ * i = j then 1 else 0) +
        if (W.d : ZMod W.N)⁻¹ * ((W.m : ZMod W.N) * i + (W.c : ZMod W.N)) = j then 1 else 0) := by
  simp only [LinearMap.toMatrix'_apply, LinearMap.smul_apply, Pi.smul_apply, Walk.P,
    Walk.Pw_apply, smul_eq_mul, one_mul, Pi.single_apply]

/-- The residues `0, 1, 2` of `ℤ/3` (the state space of the Collatz walk modulo `3^1`). -/
def collatzOneEquiv : Fin 3 ≃ ZMod (Walk.collatz 1 le_rfl).N where
  toFun i := (i.val : ZMod (Walk.collatz 1 le_rfl).N)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Section 7: Matthews' `Q_T(3)` is the paper's `Q = P/2` for the Collatz walk modulo `3`. -/
theorem collatz_one_halfP :
    LinearMap.toMatrix' ((1 / 2 : ℚ) • (Walk.collatz 1 le_rfl).P ℚ) =
      matthewsQ.reindex collatzOneEquiv collatzOneEquiv := by
  ext i j
  rw [Walk.toMatrix'_halfP, Matrix.reindex_apply, Matrix.submatrix_apply]
  revert i j
  decide +kernel

/-- Section 7: Matthews' closed form, for the paper's operator: for every `k ≥ 1`, the matrix
of `Q^k = (P/2)^k` for the Collatz walk modulo `3` is `matthewsPow k`. -/
theorem collatz_one_halfP_pow (k : ℕ) (hk : 1 ≤ k) :
    LinearMap.toMatrix' (((1 / 2 : ℚ) • (Walk.collatz 1 le_rfl).P ℚ) ^ k) =
      (matthewsPow k).reindex collatzOneEquiv collatzOneEquiv := by
  have h1 : ∀ f : Module.End ℚ (ZMod (Walk.collatz 1 le_rfl).N → ℚ),
      LinearMap.toMatrix' f = LinearMap.toMatrixAlgEquiv' f := fun _ => rfl
  rw [h1, map_pow, ← h1, collatz_one_halfP, ← matthewsQ_pow k hk,
    ← Matrix.coe_reindexAlgEquiv ℚ ℚ, map_pow]

/-- Section 7: Matthews' closed form implies the case `a = 1` of Corollary 5.2: with
`L = ord_3 2 = 2` and `π = (0, 1/3, 2/3)`, `Q^L = 2^{-L} I + (1 - 2^{-L}) 𝟙 π^T`. -/
theorem matthewsPow_two :
    matthewsPow 2 = (1 / 2 : ℚ) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℚ) +
      (1 - (1 / 2 : ℚ) ^ 2) • Matrix.of fun _ j => ![0, 1 / 3, 2 / 3] j := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matthewsPow] <;> norm_num

/-! ### Section 7: the Feix–Muriel–Rouet chain modulo `2^k` -/

private theorem collatzMap_modEq {c x y : ℕ} (h : x ≡ y [MOD 2 ^ (c + 1)]) :
    collatzMap x ≡ collatzMap y [MOD 2 ^ c] := by
  have h2 : x % 2 = y % 2 := Nat.ModEq.of_dvd (dvd_pow_self 2 (by omega)) h
  have hd : x / 2 ≡ y / 2 [MOD 2 ^ c] := by
    refine Nat.ModEq.mul_left_cancel' (c := 2) (by norm_num) ?_
    rw [← pow_succ']
    refine Nat.ModEq.add_right_cancel' (x % 2) ?_
    have e1 : 2 * (x / 2) + x % 2 = x := Nat.div_add_mod x 2
    have e2 : 2 * (y / 2) + x % 2 = y := by rw [h2]; exact Nat.div_add_mod y 2
    rw [e1, e2]
    exact h
  rw [collatzMap_eq, collatzMap_eq, h2]
  split_ifs
  · exact hd
  · exact Nat.ModEq.add_right 2 (Nat.ModEq.mul_left 3 hd)

private theorem collatzMap_inj {c u x : ℕ} (hp : u % 2 = x % 2)
    (h : collatzMap u ≡ collatzMap x [MOD 2 ^ c]) : u ≡ x [MOD 2 ^ (c + 1)] := by
  rw [collatzMap_eq, collatzMap_eq, hp] at h
  have hd : u / 2 ≡ x / 2 [MOD 2 ^ c] := by
    split_ifs at h
    · exact h
    · refine Nat.ModEq.cancel_left_of_coprime (c := 3) ?_ (Nat.ModEq.add_right_cancel' 2 h)
      exact Nat.Coprime.pow_left c (by norm_num)
  have e1 : 2 * (u / 2) + u % 2 = u := Nat.div_add_mod u 2
  have e2 : 2 * (x / 2) + u % 2 = x := by rw [hp]; exact Nat.div_add_mod x 2
  rw [← e1, ← e2, pow_succ']
  exact Nat.ModEq.add_right _ (Nat.ModEq.mul_left' 2 hd)

/-- Every residue modulo `2^c` is `T(u) mod 2^c` for some `u < 2^(c+1)` of either parity. -/
private theorem exists_collatzMap_modEq (c s ε : ℕ) (hε : ε < 2) :
    ∃ u, u < 2 ^ (c + 1) ∧ u % 2 = ε ∧ collatzMap u ≡ s [MOD 2 ^ c] := by
  have hc : 0 < 2 ^ c := by positivity
  rcases (by omega : ε = 0 ∨ ε = 1) with rfl | rfl
  · refine ⟨2 * (s % 2 ^ c), ?_, by omega, ?_⟩
    · rw [pow_succ']
      have := Nat.mod_lt s hc
      omega
    · have h0 : 2 * (s % 2 ^ c) % 2 = 0 := by omega
      rw [collatzMap_eq]
      simp only [h0, ↓reduceIte, Nat.mul_div_cancel_left _ (show 0 < 2 by norm_num)]
      exact Nat.mod_modEq s _
  · have hsurj := Finset.surjOn_of_injOn_of_card_le (s := Finset.range (2 ^ c))
      (t := Finset.range (2 ^ c)) (fun a => (3 * a + 2) % 2 ^ c)
      (fun a _ => by simpa using Nat.mod_lt _ hc)
      (fun a ha b hb hab => by
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        have h1 : 3 * a + 2 ≡ 3 * b + 2 [MOD 2 ^ c] := hab
        have h2 := Nat.ModEq.cancel_left_of_coprime (c := 3)
          (Nat.Coprime.pow_left c (by norm_num)) (Nat.ModEq.add_right_cancel' 2 h1)
        exact Nat.ModEq.eq_of_lt_of_lt h2 ha hb) le_rfl
    obtain ⟨a, ha, hab⟩ := hsurj (show s % 2 ^ c ∈ (Finset.range (2 ^ c) : Set ℕ) by
      simpa using Nat.mod_lt s hc)
    simp only [Finset.coe_range, Set.mem_Iio] at ha
    refine ⟨2 * a + 1, ?_, by omega, ?_⟩
    · rw [pow_succ']
      omega
    · have h1 : (2 * a + 1) % 2 = 1 := by omega
      rw [collatzMap_eq]
      simp only [h1, one_ne_zero, ↓reduceIte, show (2 * a + 1) / 2 = a by omega]
      exact hab

private theorem mod_of_lt_two_mul {x h : ℕ} (hx : x < 2 * h) :
    x % h = if x < h then x else x - h := by
  split_ifs with hxh
  · exact Nat.mod_eq_of_lt hxh
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem two_lifts (y s h : ℕ) (hh : 0 < h) (hs : s < 2 * h) :
    ((if y % (2 * h) = s then 1 / 2 else 0) + if (y + h) % (2 * h) = s then 1 / 2 else 0 : ℚ) =
      if y ≡ s [MOD h] then 1 / 2 else 0 := by
  have ht := Nat.mod_lt y (show 0 < 2 * h by omega)
  have e1 : (y + h) % (2 * h) = (y % (2 * h) + h) % (2 * h) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show h < 2 * h by omega)]
  have e2 : y % h = (y % (2 * h)) % h := (Nat.mod_mod_of_dvd y (dvd_mul_left h 2)).symm
  rw [e1]
  simp only [Nat.ModEq, e2]
  generalize y % (2 * h) = t at ht
  have e3 : (t + h) % (2 * h) = if t < h then t + h else t - h := by
    split_ifs with hth
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rw [e3, mod_of_lt_two_mul ht, mod_of_lt_two_mul hs]
  split_ifs <;> norm_num <;> omega

/-- The Feix–Muriel–Rouet chain modulo `2^k` (as reconstructed in the paper): from the residue
`r mod 2^k`, each of the two lifts `n ∈ {r, r + 2^k}` modulo `2^(k+1)` has probability `1/2`,
and the walk moves to `T(n) mod 2^k` (`M_k[r][T(n) mod 2^k] += 1/2`). -/
def fmrMatrix (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℚ :=
  Matrix.of fun r s => (if collatzMap r % 2 ^ k = s then 1 / 2 else 0) +
    if collatzMap (r + 2 ^ k) % 2 ^ k = s then 1 / 2 else 0

private theorem collatzMap_add (r k : ℕ) :
    collatzMap (r + 2 ^ (k + 1)) % 2 ^ (k + 1) = (collatzMap r + 2 ^ k) % 2 ^ (k + 1) := by
  rw [pow_succ']
  generalize 2 ^ k = h
  rw [collatzMap_eq, collatzMap_eq, show (r + 2 * h) % 2 = r % 2 by omega,
    show (r + 2 * h) / 2 = r / 2 + h by omega]
  split_ifs
  · rfl
  · rw [show 3 * (r / 2 + h) + 2 = 3 * (r / 2) + 2 + h + 2 * h * 1 by ring,
      Nat.add_mul_mod_self_left]

private theorem fmrMatrix_apply (k : ℕ) (r s : Fin (2 ^ (k + 1))) :
    fmrMatrix (k + 1) r s = if collatzMap r ≡ s [MOD 2 ^ k] then 1 / 2 else 0 := by
  have hs : (s : ℕ) < 2 * 2 ^ k := lt_of_lt_of_eq s.isLt (pow_succ' 2 k)
  simp only [fmrMatrix, Matrix.of_apply]
  rw [collatzMap_add]
  have h := two_lifts (collatzMap r) s (2 ^ k) (by positivity) hs
  rw [← pow_succ'] at h
  exact h

private theorem fmrMatrix_pow_apply (k j : ℕ) (hj : j ≤ k + 1) (r s : Fin (2 ^ (k + 1))) :
    (fmrMatrix (k + 1) ^ j) r s =
      if collatzMap^[j] r ≡ s [MOD 2 ^ (k + 1 - j)] then (1 / 2) ^ j else 0 := by
  induction j generalizing s with
  | zero =>
    have h : (r : ℕ) ≡ s [MOD 2 ^ (k + 1)] ↔ r = s :=
      ⟨fun h => Fin.ext (Nat.ModEq.eq_of_lt_of_lt h r.isLt s.isLt), fun h => h ▸ rfl⟩
    simp only [pow_zero, Matrix.one_apply, Function.iterate_zero, id, Nat.sub_zero, h]
  | succ j ih =>
    have hsum : ∑ u, (fmrMatrix (k + 1) ^ j) r u * fmrMatrix (k + 1) u s =
        ∑ u : Fin (2 ^ (k + 1)), (if collatzMap^[j] r ≡ u [MOD 2 ^ (k + 1 - j)] then
          (1 / 2 : ℚ) ^ j else 0) * (if collatzMap u ≡ s [MOD 2 ^ k] then 1 / 2 else 0) :=
      Finset.sum_congr rfl fun u _ => by rw [ih (by omega), fmrMatrix_apply]
    rw [pow_succ, Matrix.mul_apply, hsum]
    rw [Function.iterate_succ_apply', show k + 1 - j = (k - j) + 1 by omega,
      show k + 1 - (j + 1) = k - j by omega]
    generalize collatzMap^[j] r = x
    have hck : k - j ≤ k := Nat.sub_le k j
    by_cases hx : collatzMap x ≡ s [MOD 2 ^ (k - j)]
    · obtain ⟨u0, hu0, hu0p, hu0s⟩ := exists_collatzMap_modEq k s (x % 2) (Nat.mod_lt _ two_pos)
      have hu0x : x ≡ u0 [MOD 2 ^ (k - j + 1)] := by
        refine (collatzMap_inj hu0p ?_).symm
        exact (Nat.ModEq.of_dvd (pow_dvd_pow 2 hck) hu0s).trans hx.symm
      rw [Finset.sum_eq_single ⟨u0, hu0⟩]
      · simp only [hu0x, hu0s, hx, ↓reduceIte]
        ring
      · intro u _ hne
        by_cases h1 : x ≡ u [MOD 2 ^ (k - j + 1)]
        · by_cases h2 : collatzMap u ≡ s [MOD 2 ^ k]
          · refine absurd (Fin.ext ?_) hne
            have hp : (u : ℕ) % 2 = u0 % 2 := by
              rw [hu0p]
              exact (Nat.ModEq.of_dvd (dvd_pow_self 2 (by omega)) h1).symm
            exact Nat.ModEq.eq_of_lt_of_lt (collatzMap_inj hp (h2.trans hu0s.symm)) u.isLt hu0
          · simp only [h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp only [hx, ↓reduceIte]
      · intro u _
        by_cases h1 : x ≡ u [MOD 2 ^ (k - j + 1)]
        · by_cases h2 : collatzMap u ≡ s [MOD 2 ^ k]
          · exact absurd ((collatzMap_modEq h1).trans
              (Nat.ModEq.of_dvd (pow_dvd_pow 2 hck) h2)) hx
          · simp only [h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]

/-- Section 7 (Feix–Muriel–Rouet, "forgetting mechanism"): `M_k ^ k = J`, the matrix with all
entries `2^{-k}`, for every `k`. -/
theorem fmrMatrix_pow_self (k : ℕ) : fmrMatrix k ^ k = Matrix.of fun _ _ => 1 / 2 ^ k := by
  cases k with
  | zero =>
    ext i j
    have hi : (i : ℕ) = 0 := by have := lt_of_lt_of_eq i.isLt (pow_zero 2); omega
    have hj : (j : ℕ) = 0 := by have := lt_of_lt_of_eq j.isLt (pow_zero 2); omega
    obtain rfl : i = j := Fin.ext (hi.trans hj.symm)
    simp
  | succ k =>
    ext r s
    rw [fmrMatrix_pow_apply k (k + 1) le_rfl, Nat.sub_self, pow_zero]
    simp [Nat.modEq_one]

private theorem sum_ite_mod (k n : ℕ) :
    ∑ s : Fin (2 ^ k), (if n % 2 ^ k = (s : ℕ) then (1 / 2 : ℚ) else 0) = 1 / 2 := by
  have h : ∀ s : Fin (2 ^ k),
      (n % 2 ^ k = (s : ℕ)) ↔ (⟨n % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ k)) = s :=
    fun s => by rw [Fin.ext_iff]
  simp_rw [h]
  rw [Finset.sum_ite_eq]
  simp

private theorem fmrMatrix_mul_J (k : ℕ) :
    fmrMatrix k * (Matrix.of fun _ _ => (1 / 2 ^ k : ℚ)) = Matrix.of fun _ _ => 1 / 2 ^ k := by
  ext r s
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [← Finset.sum_mul]
  simp only [fmrMatrix, Matrix.of_apply]
  rw [Finset.sum_add_distrib, sum_ite_mod, sum_ite_mod]
  ring

/-- Section 7 (Feix–Muriel–Rouet): `x^k (x - 1)` annihilates `M_k`. -/
theorem fmrMatrix_annihilate (k : ℕ) : fmrMatrix k ^ k * (fmrMatrix k - 1) = 0 := by
  rw [mul_sub, mul_one, ← pow_succ, pow_succ', fmrMatrix_pow_self, fmrMatrix_mul_J, sub_self]

private theorem fmrMatrix_pow_ne (k : ℕ) :
    fmrMatrix (k + 1) ^ k * (fmrMatrix (k + 1) - 1) ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h ⟨0, by positivity⟩) ⟨0, by positivity⟩
  rw [mul_sub, mul_one, ← pow_succ, Matrix.sub_apply, fmrMatrix_pow_apply k (k + 1) le_rfl,
    fmrMatrix_pow_apply k k (by omega)] at h0
  have hfix : collatzMap^[k] 0 = 0 := Function.iterate_fixed (by decide) k
  have hfix' : collatzMap^[k + 1] 0 = 0 := Function.iterate_fixed (by decide) (k + 1)
  simp only [hfix, hfix', Nat.ModEq.refl, ↓reduceIte, Matrix.zero_apply] at h0
  rw [pow_succ] at h0
  have : (1 / 2 : ℚ) ^ k ≠ 0 := by positivity
  apply this
  linarith

/-- Section 7 (Feix–Muriel–Rouet): for every `k ≥ 1` the minimal polynomial of `M_k` is
`x^k (x - 1)`. -/
theorem minpoly_fmrMatrix (k : ℕ) (hk : 1 ≤ k) :
    minpoly ℚ (fmrMatrix k) = X ^ k * (X - C 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set M := fmrMatrix (k + 1)
  have hint : IsIntegral ℚ M := Algebra.IsIntegral.isIntegral M
  have hann : aeval M (X ^ (k + 1) * (X - C 1) : ℚ[X]) = 0 := by
    simp only [map_mul, map_pow, aeval_X, map_sub, map_one]
    exact fmrMatrix_annihilate (k + 1)
  obtain ⟨q1, q2, h1, h2, hq⟩ := exists_dvd_and_dvd_of_dvd_mul (minpoly.dvd ℚ M hann)
  obtain ⟨i, hi, hi'⟩ := (dvd_prime_pow (prime_X (R := ℚ)) _).1 h1
  obtain ⟨j, hj, hj'⟩ := (dvd_prime_pow (prime_X_sub_C (1 : ℚ)) 1).1
    (show q2 ∣ (X - C 1) ^ 1 by rwa [pow_one])
  have hassoc : Associated (minpoly ℚ M) (X ^ i * (X - C 1) ^ j) := hq ▸ hi'.mul_mul hj'
  have hdvd : ∀ g : ℚ[X], X ^ i * (X - C 1) ^ j ∣ g → aeval M g = 0 := fun g hg =>
    aeval_eq_zero_of_dvd_aeval_eq_zero (hassoc.dvd.trans hg) (minpoly.aeval ℚ M)
  have hik : i = k + 1 := by
    by_contra hne
    refine fmrMatrix_pow_ne k ?_
    have := hdvd (X ^ k * (X - C 1)) (mul_dvd_mul (pow_dvd_pow _ (by omega))
      (by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp))
    simpa only [map_mul, map_pow, aeval_X, map_sub, aeval_C, map_one] using this
  have hj1 : j = 1 := by
    by_contra hne
    obtain rfl : j = 0 := by omega
    have := hdvd (X ^ (k + 1)) (by rw [hik, pow_zero, mul_one])
    rw [map_pow, aeval_X, fmrMatrix_pow_self] at this
    have h00 := congrFun (congrFun this ⟨0, by positivity⟩) ⟨0, by positivity⟩
    simp at h00
  subst hik hj1
  rw [pow_one] at hassoc
  exact eq_of_monic_of_associated (minpoly.monic hint)
    ((monic_X_pow _).mul (monic_X_sub_C 1)) hassoc

/-- Section 7 (exact mixing on the side `p ∣ d`): `M_k^t = J` for every `t ≥ k`. -/
theorem fmrMatrix_pow_of_le (k t : ℕ) (ht : k ≤ t) :
    fmrMatrix k ^ t = Matrix.of fun _ _ => 1 / 2 ^ k := by
  induction t, ht using Nat.le_induction with
  | base => exact fmrMatrix_pow_self k
  | succ t _ ih => rw [pow_succ', ih, fmrMatrix_mul_J]

/-! ### Section 7: Tao's congruence -/

private theorem cube_step (k : ℕ) (x : ℤ) (hx : x ≡ 1 + 3 ^ (k + 1) [ZMOD 3 ^ (k + 2)]) :
    x ^ 3 ≡ 1 + 3 ^ (k + 2) [ZMOD 3 ^ (k + 3)] := by
  obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd.1 hx.symm)
  have hx' : x = 1 + 3 ^ (k + 1) + 3 ^ (k + 2) * t := by linarith
  apply Int.modEq_iff_dvd.2
  refine ⟨-(t + 3 ^ k * (1 + 3 * t) ^ 2 + 3 ^ (2 * k) * (1 + 3 * t) ^ 3), ?_⟩
  rw [hx']
  ring

/-- Section 7 (the congruence in Tao's integrality argument, with the misprint corrected as in the
paper): `2^{2·3^{n-2}} ≡ 1 + 3^{n-1} (mod 3^n)` for every `n ≥ 2`. -/
theorem tao_congruence (n : ℕ) (hn : 2 ≤ n) :
    2 ^ (2 * 3 ^ (n - 2)) ≡ 1 + 3 ^ (n - 1) [MOD 3 ^ n] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
  rw [← Int.natCast_modEq_iff]
  push_cast
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * 3 ^ (k + 1) = 2 * 3 ^ k * 3 by ring, pow_mul]
    exact cube_step k _ ih

/-! ### Tao's Syracuse random variable (paragraph after Corollary 5.2), `a = 2, 3` -/

private theorem summable_half_mul {f : ℕ → ℝ} {C : ℝ} (hb : ∀ n, |f n| ≤ C) :
    Summable fun n => (1 / 2 : ℝ) ^ (n + 1) * f n := by
  refine Summable.of_norm_bounded (g := fun n => C * (1 / 2 : ℝ) ^ (n + 1)) ?_ fun n => ?_
  · exact (summable_geometric_two.comp_injective (add_left_injective 1)).mul_left C
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb n) (by positivity)

/-- `avg L f = 2^L/(2^L - 1) ∑_{i<L} 2^{-(i+1)} f(i)`: the value of `∑_n 2^{-(n+1)} f(n)` for an
`L`-periodic `f`. -/
private noncomputable def avg (L : ℕ) (f : ℕ → ℝ) : ℝ :=
  2 ^ L / (2 ^ L - 1) * ∑ i ∈ Finset.range L, (1 / 2 : ℝ) ^ (i + 1) * f i

private theorem tsum_half_periodic (f : ℕ → ℝ) {C : ℝ} (hb : ∀ n, |f n| ≤ C) (L : ℕ) (hL : 0 < L)
    (hf : ∀ n, f (n + L) = f n) : ∑' n, (1 / 2 : ℝ) ^ (n + 1) * f n = avg L f := by
  unfold avg
  have hs := summable_half_mul hb
  have h := hs.sum_add_tsum_nat_add L
  have hshift : ∀ n, (1 / 2 : ℝ) ^ (n + L + 1) * f (n + L) =
      (1 / 2) ^ L * ((1 / 2 : ℝ) ^ (n + 1) * f n) := fun n => by
    rw [hf, show n + L + 1 = L + (n + 1) by ring, pow_add]; ring
  simp_rw [hshift] at h
  rw [tsum_mul_left] at h
  generalize ∑' n, (1 / 2 : ℝ) ^ (n + 1) * f n = S at h ⊢
  generalize ∑ i ∈ Finset.range L, (1 / 2 : ℝ) ^ (i + 1) * f i = A at h ⊢
  have h1 : (1 : ℝ) < 2 ^ L := one_lt_pow₀ (by norm_num) hL.ne'
  have h2 : (2 : ℝ) ^ L - 1 ≠ 0 := by linarith
  rw [one_div_pow] at h
  field_simp at h ⊢
  linear_combination (-1 : ℝ) * h

private theorem abs_avg_le (L : ℕ) (hL : 0 < L) (f : ℕ → ℝ) {C : ℝ} (hf : ∀ n, |f n| ≤ C) :
    |avg L f| ≤ 2 * L * C := by
  unfold avg
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf 0)
  have h1 : (2 : ℝ) ≤ 2 ^ L := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
  have hc : (2 : ℝ) ^ L / (2 ^ L - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hs : |∑ i ∈ Finset.range L, (1 / 2 : ℝ) ^ (i + 1) * f i| ≤ L * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ Finset.range L, |(1 / 2 : ℝ) ^ (i + 1) * f i| ≤ C := fun i _ => by
      rw [abs_mul, abs_of_pos (by positivity)]
      have h1 : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [abs_nonneg (f i), hf i]
    exact (Finset.sum_le_sum this).trans (by simp)
  rw [abs_mul, abs_of_pos (div_pos (by positivity) (by linarith))]
  have := abs_nonneg (∑ i ∈ Finset.range L, (1 / 2 : ℝ) ^ (i + 1) * f i)
  have : (0 : ℝ) ≤ L * C := by positivity
  nlinarith

private theorem summable_geom_succ : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) :=
  summable_geometric_two.comp_injective (add_left_injective 1)

private theorem summable_two (F : ℕ → ℕ → ℝ) {C : ℝ} (hF : ∀ x y, |F x y| ≤ C) :
    Summable fun p : ℕ × ℕ => (1 / 2 : ℝ) ^ (p.1 + 1) * ((1 / 2 : ℝ) ^ (p.2 + 1) * F p.1 p.2) := by
  have hgg : Summable fun p : ℕ × ℕ => (1 / 2 : ℝ) ^ (p.1 + 1) * ((1 / 2 : ℝ) ^ (p.2 + 1) * C) :=
    Summable.mul_of_nonneg (f := fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1))
      (g := fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * C) summable_geom_succ
      (summable_geom_succ.mul_right C) (fun _ => by positivity)
      (fun _ => mul_nonneg (by positivity) ((abs_nonneg _).trans (hF 0 0)))
  refine Summable.of_norm_bounded hgg fun p => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  gcongr
  exact hF p.1 p.2

private theorem tsum_two (F : ℕ → ℕ → ℝ) {C : ℝ} (hF : ∀ x y, |F x y| ≤ C) (L₁ L₂ : ℕ)
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hp₁ : ∀ x y, F (x + L₁) y = F x y)
    (hp₂ : ∀ x y, F x (y + L₂) = F x y) :
    ∑' p : ℕ × ℕ, (1 / 2 : ℝ) ^ (p.1 + 1) * ((1 / 2 : ℝ) ^ (p.2 + 1) * F p.1 p.2) =
      avg L₁ fun x => avg L₂ (F x) := by
  have hfib : ∀ x : ℕ, Summable fun y : ℕ =>
      (1 / 2 : ℝ) ^ (x + 1) * ((1 / 2 : ℝ) ^ (y + 1) * F x y) := fun x =>
    (summable_half_mul (hF x)).mul_left _
  rw [(summable_two F hF).tsum_prod' hfib]
  simp_rw [tsum_mul_left]
  have hin : ∀ x, ∑' y, (1 / 2 : ℝ) ^ (y + 1) * F x y = avg L₂ (F x) := fun x =>
    tsum_half_periodic _ (hF x) L₂ h₂ (hp₂ x)
  simp_rw [hin]
  exact tsum_half_periodic _ (fun x => abs_avg_le L₂ h₂ (F x) (hF x)) L₁ h₁ fun x =>
    congrArg (avg L₂) (funext (hp₁ x))

private theorem tsum_three (F : ℕ → ℕ → ℕ → ℝ) {C : ℝ} (hF : ∀ x y z, |F x y z| ≤ C)
    (L₁ L₂ L₃ : ℕ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (hp₁ : ∀ x y z, F (x + L₁) y z = F x y z) (hp₂ : ∀ x y z, F x (y + L₂) z = F x y z)
    (hp₃ : ∀ x y z, F x y (z + L₃) = F x y z) :
    ∑' p : ℕ × ℕ × ℕ, (1 / 2 : ℝ) ^ (p.1 + 1) * ((1 / 2 : ℝ) ^ (p.2.1 + 1) *
      ((1 / 2 : ℝ) ^ (p.2.2 + 1) * F p.1 p.2.1 p.2.2)) =
      avg L₁ fun x => avg L₂ fun y => avg L₃ (F x y) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hF 0 0 0)
  have hfib : ∀ x : ℕ, Summable fun q : ℕ × ℕ =>
      (1 / 2 : ℝ) ^ (x + 1) * ((1 / 2 : ℝ) ^ (q.1 + 1) * ((1 / 2 : ℝ) ^ (q.2 + 1) * F x q.1 q.2)) :=
    fun x => (summable_two (F x) (hF x)).mul_left _
  have hsum : Summable fun p : ℕ × ℕ × ℕ => (1 / 2 : ℝ) ^ (p.1 + 1) * ((1 / 2 : ℝ) ^ (p.2.1 + 1) *
      ((1 / 2 : ℝ) ^ (p.2.2 + 1) * F p.1 p.2.1 p.2.2)) := by
    have hw := summable_two (fun _ _ => C) (C := C) fun _ _ => (abs_of_nonneg hC).le
    have hgg : Summable fun p : ℕ × ℕ × ℕ => (1 / 2 : ℝ) ^ (p.1 + 1) *
        ((1 / 2 : ℝ) ^ (p.2.1 + 1) * ((1 / 2 : ℝ) ^ (p.2.2 + 1) * C)) :=
      Summable.mul_of_nonneg (f := fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1))
        (g := fun q : ℕ × ℕ => (1 / 2 : ℝ) ^ (q.1 + 1) * ((1 / 2 : ℝ) ^ (q.2 + 1) * C))
        summable_geom_succ hw (fun _ => by positivity) (fun _ => by positivity)
    refine Summable.of_norm_bounded hgg fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity),
      abs_of_pos (by positivity), abs_of_pos (by positivity)]
    gcongr
    exact hF _ _ _
  rw [hsum.tsum_prod' hfib]
  simp_rw [tsum_mul_left]
  have hin : ∀ x, ∑' q : ℕ × ℕ, (1 / 2 : ℝ) ^ (q.1 + 1) * ((1 / 2 : ℝ) ^ (q.2 + 1) * F x q.1 q.2) =
      avg L₂ fun y => avg L₃ (F x y) := fun x =>
    tsum_two (F x) (hF x) L₂ L₃ h₂ h₃ (hp₂ x) (hp₃ x)
  simp_rw [hin]
  have hb : ∀ x, |avg L₂ fun y => avg L₃ (F x y)| ≤ 2 * L₂ * (2 * L₃ * C) := fun x =>
    abs_avg_le L₂ h₂ _ fun y => abs_avg_le L₃ h₃ _ (hF x y)
  exact tsum_half_periodic _ hb L₁ h₁ fun x =>
    congrArg (avg L₂) (funext fun y => congrArg (avg L₃) (funext (hp₁ x y)))

/-- Tao's Syracuse random variable `Syrac(ℤ/3^n) = ∑_{m=1}^{n} 3^{m-1} 2^{-(a_1 + ⋯ + a_m)}`
modulo `3^n`, as a function of the exponents, written `a_i = g_i + 1` with `g : Fin n → ℕ` and
the indices shifted to start at `0`. -/
def syracValue (n : ℕ) (g : Fin n → ℕ) : ZMod (3 ^ n) :=
  ∑ m : Fin n, 3 ^ (m : ℕ) *
    ((2 : ZMod (3 ^ n))⁻¹) ^ (∑ i ∈ Finset.univ.filter (fun i => i ≤ m), (g i + 1))

/-- The law of Tao's Syracuse random variable `Syrac(ℤ/3^n)`: the `a_i` are independent with
`P(a_i = j) = 2^{-j}` for `j ≥ 1`, so `P(Syrac = b) = ∑_{g} ∏_i 2^{-(g_i + 1)} [value = b]`. -/
noncomputable def syracLaw (n : ℕ) (b : ZMod (3 ^ n)) : ℝ :=
  ∑' g : Fin n → ℕ, (∏ i, (1 / 2 : ℝ) ^ (g i + 1)) * if syracValue n g = b then 1 else 0

private def syrac2 (x y : ℕ) : ZMod (3 ^ 2) :=
  ((2 : ZMod (3 ^ 2))⁻¹) ^ (x + 1) + 3 * ((2 : ZMod (3 ^ 2))⁻¹) ^ (x + 1 + (y + 1))

private theorem syracValue_two (g : Fin 2 → ℕ) : syracValue 2 g = syrac2 (g 0) (g 1) := by
  simp only [syracValue, syrac2, Finset.sum_filter, Fin.sum_univ_two]
  simp

private theorem inv_two_pow_six : ((2 : ZMod (3 ^ 2))⁻¹) ^ 6 = 1 := by decide +kernel

private theorem syrac2_add_left (x y : ℕ) : syrac2 (x + 6) y = syrac2 x y := by
  simp only [syrac2, show x + 6 + 1 = 6 + (x + 1) by ring, pow_add, inv_two_pow_six, one_mul]

private theorem syrac2_add_right (x y : ℕ) : syrac2 x (y + 6) = syrac2 x y := by
  simp only [syrac2, show x + 1 + (y + 6 + 1) = 6 + (x + 1 + (y + 1)) by ring, pow_add,
    inv_two_pow_six, one_mul]

private def ind2 (b : ZMod (3 ^ 2)) (x y : ℕ) : ℝ := if syrac2 x y = b then 1 else 0

private theorem abs_ind2 (b : ZMod (3 ^ 2)) (x y : ℕ) : |ind2 b x y| ≤ 1 := by
  unfold ind2; split_ifs <;> norm_num

private theorem syracLaw_two_eq (b : ZMod (3 ^ 2)) :
    syracLaw 2 b = avg 6 fun x => avg 6 (ind2 b x) := by
  unfold syracLaw
  rw [← (finTwoArrowEquiv ℕ).symm.tsum_eq]
  have hterm : ∀ p : ℕ × ℕ, (∏ i, (1 / 2 : ℝ) ^ ((finTwoArrowEquiv ℕ).symm p i + 1)) *
      (if syracValue 2 ((finTwoArrowEquiv ℕ).symm p) = b then 1 else 0) =
      (1 / 2 : ℝ) ^ (p.1 + 1) * ((1 / 2 : ℝ) ^ (p.2 + 1) * ind2 b p.1 p.2) := fun p => by
    rw [syracValue_two, Fin.prod_univ_two]
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ind2]
    ring
  simp_rw [hterm]
  exact tsum_two (ind2 b) (abs_ind2 b) 6 6 (by norm_num) (by norm_num)
    (fun x y => by simp only [ind2, syrac2_add_left])
    (fun x y => by simp only [ind2, syrac2_add_right])

/-- `π = (0, 8, 16, 0, 11, 4, 0, 2, 22) / 63` on `ℤ/9`. -/
def syracPi2 : ZMod (3 ^ 2) → ℚ := ![0, 8 / 63, 16 / 63, 0, 11 / 63, 4 / 63, 0, 2 / 63, 22 / 63]

private theorem syracPi2_finite : ∀ b : ZMod (3 ^ 2),
    (2 ^ 6 / (2 ^ 6 - 1) * ∑ i ∈ Finset.range 6, (1 / 2 : ℚ) ^ (i + 1) *
      (2 ^ 6 / (2 ^ 6 - 1) * ∑ j ∈ Finset.range 6, (1 / 2 : ℚ) ^ (j + 1) *
        if syrac2 i j = b then 1 else 0)) = syracPi2 b := by
  decide +kernel

/-- The law of `Syrac(ℤ/9)` is `(0, 8, 16, 0, 11, 4, 0, 2, 22) / 63`. -/
theorem syracLaw_two (b : ZMod (3 ^ 2)) : syracLaw 2 b = syracPi2 b := by
  rw [syracLaw_two_eq, ← syracPi2_finite b]
  unfold avg
  push_cast
  simp only [ind2, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero]

/-! #### `a = 3` -/

private def syrac3 (x y z : ℕ) : ZMod (3 ^ 3) :=
  ((2 : ZMod (3 ^ 3))⁻¹) ^ (x + 1) + 3 * ((2 : ZMod (3 ^ 3))⁻¹) ^ (x + 1 + (y + 1)) +
    9 * ((2 : ZMod (3 ^ 3))⁻¹) ^ (x + 1 + (y + 1) + (z + 1))

private theorem syracValue_three (g : Fin 3 → ℕ) :
    syracValue 3 g = syrac3 (g 0) (g 1) (g 2) := by
  simp only [syracValue, syrac3, Finset.sum_filter, Fin.sum_univ_three]
  simp
  ring

private theorem inv_two_pow_eighteen : ((2 : ZMod (3 ^ 3))⁻¹) ^ 18 = 1 := by decide +kernel

private theorem three_mul_inv_two_pow_six : 3 * ((2 : ZMod (3 ^ 3))⁻¹) ^ 6 = 3 := by
  decide +kernel

private theorem nine_mul_inv_two_pow_two : 9 * ((2 : ZMod (3 ^ 3))⁻¹) ^ 2 = 9 := by
  decide +kernel

private theorem nine_mul_inv_two_pow_six : 9 * ((2 : ZMod (3 ^ 3))⁻¹) ^ 6 = 9 := by
  decide +kernel

private theorem syrac3_add_x (x y z : ℕ) : syrac3 (x + 18) y z = syrac3 x y z := by
  simp only [syrac3, show x + 18 + 1 = 18 + (x + 1) by ring, pow_add, inv_two_pow_eighteen,
    one_mul]

private theorem syrac3_add_y (x y z : ℕ) : syrac3 x (y + 6) z = syrac3 x y z := by
  simp only [syrac3, show x + 1 + (y + 6 + 1) = 6 + (x + 1 + (y + 1)) by ring, pow_add,
    ← mul_assoc, three_mul_inv_two_pow_six, nine_mul_inv_two_pow_six]

private theorem syrac3_add_z (x y z : ℕ) : syrac3 x y (z + 2) = syrac3 x y z := by
  simp only [syrac3, show x + 1 + (y + 1) + (z + 2 + 1) = 2 + (x + 1 + (y + 1) + (z + 1)) by ring,
    pow_add, ← mul_assoc, nine_mul_inv_two_pow_two]

private def ind3 (b : ZMod (3 ^ 3)) (x y z : ℕ) : ℝ := if syrac3 x y z = b then 1 else 0

private theorem abs_ind3 (b : ZMod (3 ^ 3)) (x y z : ℕ) : |ind3 b x y z| ≤ 1 := by
  unfold ind3; split_ifs <;> norm_num

/-- `(Fin 3 → ℕ) ≃ ℕ × ℕ × ℕ`. -/
private def finThreeArrowEquiv : (Fin 3 → ℕ) ≃ ℕ × ℕ × ℕ where
  toFun g := (g 0, g 1, g 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv g := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private theorem finThreeArrowEquiv_symm_apply (p : ℕ × ℕ × ℕ) :
    finThreeArrowEquiv.symm p 0 = p.1 ∧ finThreeArrowEquiv.symm p 1 = p.2.1 ∧
      finThreeArrowEquiv.symm p 2 = p.2.2 := ⟨rfl, rfl, rfl⟩

private theorem syracLaw_three_eq (b : ZMod (3 ^ 3)) :
    syracLaw 3 b = avg 18 fun x => avg 6 fun y => avg 2 (ind3 b x y) := by
  unfold syracLaw
  rw [← finThreeArrowEquiv.symm.tsum_eq]
  have hterm : ∀ p : ℕ × ℕ × ℕ, (∏ i, (1 / 2 : ℝ) ^ (finThreeArrowEquiv.symm p i + 1)) *
      (if syracValue 3 (finThreeArrowEquiv.symm p) = b then 1 else 0) =
      (1 / 2 : ℝ) ^ (p.1 + 1) * ((1 / 2 : ℝ) ^ (p.2.1 + 1) *
        ((1 / 2 : ℝ) ^ (p.2.2 + 1) * ind3 b p.1 p.2.1 p.2.2)) := fun p => by
    rw [syracValue_three, Fin.prod_univ_three]
    obtain ⟨h0, h1, h2⟩ := finThreeArrowEquiv_symm_apply p
    rw [h0, h1, h2, ind3]
    ring
  simp_rw [hterm]
  exact tsum_three (ind3 b) (abs_ind3 b) 18 6 2 (by norm_num) (by norm_num) (by norm_num)
    (fun x y z => by simp only [ind3, syrac3_add_x])
    (fun x y z => by simp only [ind3, syrac3_add_y])
    (fun x y z => by simp only [ind3, syrac3_add_z])

/-- `π = (2^18 - 1)⁻¹ (0, 9632, 19264, 0, 5240, 8632, 0, 2408, 10480, 0, 17264, 12784, 0, 23285,
4816, 0, 4316, 34492, 0, 6392, 34528, 0, 17246, 3196, 0, 1598, 46570)` on `ℤ/27`. -/
def syracPi3 : ZMod (3 ^ 3) → ℚ :=
  ![0, 9632 / 262143, 19264 / 262143, 0, 5240 / 262143, 8632 / 262143, 0, 2408 / 262143,
    10480 / 262143, 0, 17264 / 262143, 12784 / 262143, 0, 23285 / 262143, 4816 / 262143, 0,
    4316 / 262143, 34492 / 262143, 0, 6392 / 262143, 34528 / 262143, 0, 17246 / 262143,
    3196 / 262143, 0, 1598 / 262143, 46570 / 262143]

private theorem syracPi3_finite : ∀ b : ZMod (3 ^ 3),
    (2 ^ 18 / (2 ^ 18 - 1) * ∑ i ∈ Finset.range 18, (1 / 2 : ℚ) ^ (i + 1) *
      (2 ^ 6 / (2 ^ 6 - 1) * ∑ j ∈ Finset.range 6, (1 / 2 : ℚ) ^ (j + 1) *
        (2 ^ 2 / (2 ^ 2 - 1) * ∑ l ∈ Finset.range 2, (1 / 2 : ℚ) ^ (l + 1) *
          if syrac3 i j l = b then 1 else 0))) = syracPi3 b := by
  decide +kernel

/-- The law of `Syrac(ℤ/27)` is `syracPi3`. -/
theorem syracLaw_three (b : ZMod (3 ^ 3)) : syracLaw 3 b = syracPi3 b := by
  rw [syracLaw_three_eq, ← syracPi3_finite b]
  unfold avg
  push_cast
  simp only [ind3, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero]

private theorem isLeftFixed_of_single (W : Walk) (π : ZMod W.N → ℚ)
    (h : ∀ j, ∑ r, π r * W.P ℚ (Pi.single j 1) r = 2 * π j) : W.IsLeftFixed π := by
  intro f
  have hf : f = ∑ j, f j • (Pi.single j 1 : ZMod W.N → ℚ) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show 2 * (π j * f j) = f j * (2 * π j) by ring, ← h j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- `(0, 8, 16, 0, 11, 4, 0, 2, 22) / 63` is the stationary distribution of the Collatz walk
modulo `9` (Corollary 5.2, `a = 2`). -/
theorem collatz_two_isStationary_syracPi2 :
    (Walk.collatz 2 (by norm_num)).IsStationary syracPi2 := by
  have h1 : ∀ x : ZMod (3 ^ 2), 0 ≤ syracPi2 x := by decide +kernel
  have h2 : ∑ x : ZMod (3 ^ 2), syracPi2 x = 1 := by decide +kernel
  have h3 : ∀ j : ZMod (3 ^ 2), ∑ r : ZMod (3 ^ 2),
      syracPi2 r * (Walk.collatz 2 (by norm_num)).P ℚ (Pi.single j 1) r = 2 * syracPi2 j := by
    decide +kernel
  exact ⟨h1, h2, isLeftFixed_of_single _ _ h3⟩

/-- The paragraph after Corollary 5.2 for `a = 2`: the stationary law `π` of `Q = P/2` for the
Collatz walk modulo `9` is the law of Tao's Syracuse random variable `Syrac(ℤ/9)`, and
`63 π = (0, 8, 16, 0, 11, 4, 0, 2, 22)`. -/
theorem collatz_two_stationary_eq_syracLaw {π : ZMod (Walk.collatz 2 (by norm_num)).N → ℚ}
    (hπ : (Walk.collatz 2 (by norm_num)).IsStationary π) :
    (∀ b : ZMod (3 ^ 2), syracLaw 2 b = π b) ∧ π = syracPi2 := by
  have h := (Walk.collatz 2 (by norm_num)).eq_of_isStationary hπ
    collatz_two_isStationary_syracPi2.2.2 collatz_two_isStationary_syracPi2.2.1
  refine ⟨fun b => ?_, h.symm⟩
  rw [syracLaw_two, h]

/-- `syracPi3` is the stationary distribution of the Collatz walk modulo `27` (Corollary 5.2,
`a = 3`). -/
theorem collatz_three_isStationary_syracPi3 :
    (Walk.collatz 3 (by norm_num)).IsStationary syracPi3 := by
  have h1 : ∀ x : ZMod (3 ^ 3), 0 ≤ syracPi3 x := by decide +kernel
  have h2 : ∑ x : ZMod (3 ^ 3), syracPi3 x = 1 := by decide +kernel
  have h3 : ∀ j : ZMod (3 ^ 3), ∑ r : ZMod (3 ^ 3),
      syracPi3 r * (Walk.collatz 3 (by norm_num)).P ℚ (Pi.single j 1) r = 2 * syracPi3 j := by
    decide +kernel
  exact ⟨h1, h2, isLeftFixed_of_single _ _ h3⟩

/-- The paragraph after Corollary 5.2 for `a = 3`: the stationary law `π` of `Q = P/2` for the
Collatz walk modulo `27` is the law of Tao's Syracuse random variable `Syrac(ℤ/27)` (and
`(2^18 - 1) π` is the integer vector of `syracPi3`). -/
theorem collatz_three_stationary_eq_syracLaw {π : ZMod (Walk.collatz 3 (by norm_num)).N → ℚ}
    (hπ : (Walk.collatz 3 (by norm_num)).IsStationary π) :
    (∀ b : ZMod (3 ^ 3), syracLaw 3 b = π b) ∧ π = syracPi3 := by
  have h := (Walk.collatz 3 (by norm_num)).eq_of_isStationary hπ
    collatz_three_isStationary_syracPi3.2.2 collatz_three_isStationary_syracPi3.2.1
  refine ⟨fun b => ?_, h.symm⟩
  rw [syracLaw_three, h]

end AffineWalk
