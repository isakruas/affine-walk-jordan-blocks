/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  The concrete numerical claims of the paper, checked by kernel computation (`decide +kernel`):

  * Section 1: `Q = P / 2` is the residue chain modulo an odd `p ^ a` of the generalized Collatz
    map `x ↦ x / 2`, `(m x + c) / 2`, i.e. Matthews' matrix `Q_T(p ^ a)` (for every `a`);
  * the example after Corollary 5.1: `(p, a, d, m, c) = (3, 2, 8, 0, 3)`;
  * Corollary 5.2 for `a = 2`: `63 π = (0, 8, 16, 0, 11, 4, 0, 2, 22)` is every row of `P ^ 6 - 1`;
  * Remark 5.4(i): over `𝔽₇` the Collatz walk modulo `9` has a two-dimensional generalized
    `2`-eigenspace;
  * Remark 5.4(iii): `(p, a, d, m, c) = (2, 3, 3, 2, 1)` has index `2 > κ = 1`.

  Computations go through `affineOp`, the operator `P` with an explicit numeral for `d⁻¹`. The
  walks themselves (`Walk.collatz`, `Walk.restartExample`, `Walk.twoExample`) and their
  invariants (`L`, `w`, `s`, `e`, `κ`) are those of `AffineWalk.Lifting`.
-/
import AffineWalk.Lifting

namespace AffineWalk

open Module Finset

/-- The operator `f ↦ (r ↦ f (λ r) + f (λ (m r + c)))` on functions `ℤ / n → R`, with an explicit
`λ`; for `λ = d⁻¹` this is `P` (see `Walk.P_eq_affineOp`). Used for kernel computations. -/
def affineOp (R : Type*) [CommRing R] (n : ℕ) (lam m c : ZMod n) :
    Module.End R (ZMod n → R) where
  toFun f r := f (lam * r) + f (lam * (m * r + c))
  map_add' f g := by
    funext r
    simp only [Pi.add_apply]
    ring
  map_smul' k f := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `P` is `affineOp` with `λ` any inverse of `d` modulo `N`. -/
theorem Walk.P_eq_affineOp (W : Walk) (R : Type*) [CommRing R] (lam : ZMod W.N)
    (h : (W.d : ZMod W.N) * lam = 1) :
    W.P R = affineOp R W.N lam (W.m : ZMod W.N) (W.c : ZMod W.N) := by
  have hinv : (W.d : ZMod W.N)⁻¹ = lam := ZMod.inv_eq_of_mul_eq_one _ _ _ h
  ext f r
  simp [Walk.P, hinv, affineOp]

/-- An endomorphism of `ι → R` acts through its values on the indicator functions. -/
theorem end_apply_eq_sum_single {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (T : Module.End R (ι → R)) (f : ι → R) (i : ι) :
    T f i = ∑ x, f x * T (Pi.single x 1) i := by
  conv_lhs => rw [← Finset.univ_sum_single f]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show Pi.single x (f x) = f x • (Pi.single x (1 : R) : ι → R) by
    rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul]

/-- Two endomorphisms of `ι → R` agreeing on the indicator functions are equal. -/
theorem end_ext_single {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {S T : Module.End R (ι → R)} (h : ∀ j i, S (Pi.single j 1) i = T (Pi.single j 1) i) :
    S = T := by
  refine LinearMap.ext fun f => funext fun i => ?_
  rw [end_apply_eq_sum_single S, end_apply_eq_sum_single T]
  simp only [h]

namespace Examples

/-! ### Section 1: `Q = P / 2` is Matthews' matrix of the generalized Collatz map -/

/-- The generalized Collatz map `x ↦ x / 2` (`x` even), `x ↦ (m x + c) / 2` (`x` odd). For
`(m, c) = (3, 1)` it is the Collatz map `T`. -/
def halfMap (m c x : ℕ) : ℕ := if Even x then x / 2 else (m * x + c) / 2

/-- Section 1: modulo an odd `n`, if `m + c` is even, the residue of `T(x)` is `2⁻¹ x` for even
`x` and `2⁻¹ (m x + c)` for odd `x`. -/
theorem halfMap_cast {n : ℕ} (hn : Odd n) {m c : ℕ} (hmc : Even (m + c)) (x : ℕ) :
    ((halfMap m c x : ℕ) : ZMod n) =
      (2 : ZMod n)⁻¹ * (if Even x then (x : ZMod n) else (m : ZMod n) * x + c) := by
  have h2 : (2 : ZMod n)⁻¹ * 2 = 1 := by
    rw [mul_comm]
    exact_mod_cast ZMod.coe_mul_inv_eq_one 2 (Nat.coprime_two_left.2 hn)
  have key : (2 : ZMod n) * (halfMap m c x : ℕ) =
      (if Even x then (x : ZMod n) else (m : ZMod n) * x + c) := by
    unfold halfMap
    split_ifs with hx
    · exact_mod_cast congrArg (Nat.cast (R := ZMod n)) (Nat.two_mul_div_two_of_even hx)
    · have he : Even (m * x + c) := by
        rw [Nat.not_even_iff_odd] at hx
        rw [Nat.even_add] at hmc ⊢
        rw [Nat.even_mul]
        simp only [Nat.not_even_iff_odd.2 hx, or_false]
        exact hmc
      exact_mod_cast congrArg (Nat.cast (R := ZMod n)) (Nat.two_mul_div_two_of_even he)
  rw [← key, ← mul_assoc, h2, one_mul]

private theorem lift_iff (N : ℕ) [NeZero N] (r : ZMod N) (x : ℕ) :
    (x < 2 * N ∧ (x : ZMod N) = r) ↔ (x = r.val ∨ x = r.val + N) := by
  have hr := ZMod.val_lt r
  constructor
  · rintro ⟨hx, rfl⟩
    rw [ZMod.val_natCast]
    have h1 := Nat.div_add_mod x N
    have h2 : x / N < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hx)
    interval_cases h : x / N <;> omega
  · rintro (rfl | rfl)
    · exact ⟨by omega, ZMod.natCast_zmod_val r⟩
    · refine ⟨by omega, ?_⟩
      push_cast
      rw [ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]

/-- Section 1 (`Q = P / 2` is the residue chain): for `d = 2`, odd `p` and even `m + c`, the
entry `P[r][s] = (P 1_s)(r)` is the number of `x ∈ [0, 2 p ^ a)` with `x ≡ r` and
`T(x) ≡ s (mod p ^ a)`, where `T = halfMap m c`. So `Q = P / 2` is the matrix of the residue chain
of `T` modulo `p ^ a`; for `(m, c) = (3, 1)` it is Matthews' matrix `Q_T(3 ^ a)`, for every `a`
(the paper checked this entrywise for `a ≤ 3`). -/
theorem P_single_eq_card (W : Walk) (hd : W.d = 2) (hp : W.p ≠ 2) (hmc : Even (W.m + W.c))
    (r s : ZMod W.N) :
    W.P ℤ (Pi.single s 1) r =
      (#{x ∈ range (2 * W.N) | ((x : ℕ) : ZMod W.N) = r ∧
        (halfMap W.m W.c x : ZMod W.N) = s} : ℤ) := by
  have hN : Odd W.N := (W.prime.odd_of_ne_two hp).pow
  have hset : {x ∈ range (2 * W.N) | ((x : ℕ) : ZMod W.N) = r ∧
      (halfMap W.m W.c x : ZMod W.N) = s} =
      {x ∈ ({r.val, r.val + W.N} : Finset ℕ) | (halfMap W.m W.c x : ZMod W.N) = s} := by
    ext x
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    rw [← lift_iff W.N r x]
    tauto
  have hne : r.val ≠ r.val + W.N := by have := NeZero.pos W.N; omega
  rw [hset, card_filter, sum_pair hne]
  simp only [Walk.P, Walk.Pw_apply, one_mul, Pi.single_apply, hd, Nat.cast_ofNat]
  have hc1 : ((r.val + W.N : ℕ) : ZMod W.N) = r := by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
  rw [halfMap_cast hN hmc, halfMap_cast hN hmc, hc1, ZMod.natCast_zmod_val]
  rcases Nat.even_or_odd r.val with he | ho
  · have ho : ¬ Even (r.val + W.N) := by
      rw [Nat.not_even_iff_odd]; exact he.add_odd hN
    simp only [he, ho, ite_true, ite_false]
    push_cast
    rfl
  · have he : Even (r.val + W.N) := ho.add_odd hN
    simp only [Nat.not_even_iff_odd.2 ho, he, ite_true, ite_false]
    push_cast
    rw [add_comm]

/-! ### The Collatz walk -/

open Walk (collatz restartExample twoExample)

/-- Section 1: for every `a ≥ 1`, `P / 2` for the Collatz walk modulo `3 ^ a` is Matthews' matrix
`Q_T(3 ^ a)` of the Collatz map `T`: `P[r][s] = #{x ∈ [0, 2 · 3 ^ a) : x ≡ r, T(x) ≡ s}`. -/
theorem collatz_P_single_eq_card (a : ℕ) (ha : 1 ≤ a) (r s : ZMod (collatz a ha).N) :
    (collatz a ha).P ℤ (Pi.single s 1) r =
      (#{x ∈ range (2 * 3 ^ a) | ((x : ℕ) : ZMod (collatz a ha).N) = r ∧
        (halfMap 3 1 x : ZMod (collatz a ha).N) = s} : ℤ) :=
  P_single_eq_card (collatz a ha) rfl (show (3 : ℕ) ≠ 2 by decide) (show Even (3 + 1) from ⟨2, rfl⟩)
    r s

/-! ### Corollary 5.2 for `a = 2` -/

/-- The Collatz walk modulo `9`. -/
abbrev collatzNine : Walk := collatz 2 (by norm_num)

/-- `L = ord_9 2 = 6` (`Walk.collatz_ord` for `a = 2`). -/
theorem collatz_two_ord : collatzNine.ord = 6 := Walk.collatz_ord 2 _

theorem collatz_two_P_eq (R : Type*) [CommRing R] :
    collatzNine.P R = affineOp R collatzNine.N 5 3 1 :=
  collatzNine.P_eq_affineOp R 5 (by decide)

/-- `63 π = (0, 8, 16, 0, 11, 4, 0, 2, 22)`, indexed by `x = 0, …, 8`. -/
def pi63 : ZMod collatzNine.N → ℤ := ![0, 8, 16, 0, 11, 4, 0, 2, 22]

/-- Corollary 5.2 for `a = 2` and the sentence after it: every row of the integer matrix
`P ^ 6 - I` is `63 π = (0, 8, 16, 0, 11, 4, 0, 2, 22)`, i.e.
`((P ^ L - 1) f)(r) = ∑ₓ 63 π(x) f(x)` for all `f` and `r`, with `L = 6`. -/
theorem collatz_two_restart (f : ZMod collatzNine.N → ℤ) (r : ZMod collatzNine.N) :
    ((collatzNine.P ℤ ^ collatzNine.ord - 1) f) r = ∑ x, pi63 x * f x := by
  have h : ∀ j i : ZMod collatzNine.N,
      ((collatzNine.P ℤ ^ 6 - 1 : Module.End ℤ _) (Pi.single j 1)) i = pi63 j := by
    rw [collatz_two_P_eq]
    decide +kernel
  rw [end_apply_eq_sum_single, collatz_two_ord]
  exact Finset.sum_congr rfl fun x _ => by rw [h, mul_comm]

/-- `63 π` sums to `63 = 2 ^ 6 - 1`, so `π` is a probability vector. -/
theorem pi63_sum : ∑ x, pi63 x = 2 ^ 6 - 1 := by decide +kernel

/-- `π` is stationary: `π P = 2 π`, i.e. `∑ᵣ π(r) (P f)(r) = 2 ∑ₓ π(x) f(x)` for all `f`. -/
theorem pi63_stationary (f : ZMod collatzNine.N → ℤ) :
    ∑ r, pi63 r * collatzNine.P ℤ f r = 2 * ∑ x, pi63 x * f x := by
  have h : ∀ j : ZMod collatzNine.N,
      ∑ r, pi63 r * collatzNine.P ℤ (Pi.single j 1) r = 2 * pi63 j := by
    rw [collatz_two_P_eq]
    decide +kernel
  calc ∑ r, pi63 r * collatzNine.P ℤ f r
      = ∑ x, f x * ∑ r, pi63 r * collatzNine.P ℤ (Pi.single x 1) r := by
        simp_rw [end_apply_eq_sum_single (collatzNine.P ℤ) f, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => by ring
    _ = 2 * ∑ x, pi63 x * f x := by
        simp_rw [h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring

/-- Corollary 5.2 for `a = 2`: the restart identity `(P - 2)(P ^ 6 - 1) = 0` over `ℤ`. -/
theorem collatz_two_upper :
    (collatzNine.P ℤ - 2) * (collatzNine.P ℤ ^ collatzNine.ord - 1) = 0 := by
  rw [collatz_two_ord, collatz_two_P_eq]
  exact end_ext_single (by decide +kernel)

/-! ### Remark 5.4(i): the Collatz walk modulo `9` over `𝔽₇` -/

/-- A function in the generalized `2`-eigenspace of `P` over `𝔽₇` that is not an eigenvector. -/
def jordanVecF7 : ZMod collatzNine.N → ZMod 7 := ![0, 3, 6, 0, 1, 3, 0, 4, 5]

/-- Remark 5.4(i): over `𝔽₇` the upper bound `(P - 2)(P ^ 6 - 1) = 0` still holds. -/
theorem collatz_two_upper_F7 :
    (collatzNine.P (ZMod 7) - 2) * (collatzNine.P (ZMod 7) ^ collatzNine.ord - 1) = 0 := by
  rw [collatz_two_ord, collatz_two_P_eq]
  exact end_ext_single (by decide +kernel)

/-- Remark 5.4(i): over `𝔽₇` there is a Jordan chain of length `2` at the eigenvalue `2`:
`(P - 2) ^ 2 f = 0` and `(P - 2) f ≠ 0` for `f = jordanVecF7`. -/
theorem collatz_two_jordan_F7 :
    ((collatzNine.P (ZMod 7) - 2) ^ 2 : Module.End (ZMod 7) _) jordanVecF7 = 0 ∧
      (collatzNine.P (ZMod 7) - 2) jordanVecF7 ≠ 0 := by
  rw [collatz_two_P_eq]
  decide +kernel

private instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private def A7 : Module.End (ZMod 7) (ZMod collatzNine.N → ZMod 7) :=
  affineOp (ZMod 7) collatzNine.N 5 3 1 - (2 : ZMod 7) • 1

/-- The projection `g ↦ g(0) 1 + 5 (g(1) - g(0)) jordanVecF7` onto `span {1, jordanVecF7}`. -/
private def B7 : Module.End (ZMod 7) (ZMod collatzNine.N → ZMod 7) where
  toFun g := g 0 • 1 + (5 * (g 1 - g 0)) • jordanVecF7
  map_add' f g := by
    funext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    ring
  map_smul' k f := by
    funext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, RingHom.id_apply]
    ring

/-- The projection `g ↦ g(0) 1` onto the constants. -/
private def B1 : Module.End (ZMod 7) (ZMod collatzNine.N → ZMod 7) where
  toFun g := g 0 • 1
  map_add' f g := by
    funext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' k f := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- A left inverse of `(P - 2) ^ 3` modulo the projection `B7`: `X (P - 2) ^ 3 = 1 - B7`. -/
private def X3 : Matrix (ZMod collatzNine.N) (ZMod collatzNine.N) (ZMod 7) :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0; 6, 4, 1, 0, 4, 5, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 6, 0, 0; 3, 3, 3, 0, 3, 6, 0, 0, 0; 0, 0, 2, 0, 0, 1, 0, 0, 0;
    1, 0, 0, 6, 0, 0, 0, 0, 0; 2, 1, 4, 0, 4, 4, 0, 0, 0; 4, 3, 4, 0, 5, 4, 0, 0, 0]

/-- A left inverse of `P - 2` modulo the projection `B1`: `X (P - 2) = 1 - B1`. -/
private def X1 : Matrix (ZMod collatzNine.N) (ZMod collatzNine.N) (ZMod 7) :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 1, 0, 0, 4, 0, 2, 0; 1, 1, 2, 0, 0, 1, 0, 4, 0;
    1, 0, 0, 4, 0, 0, 2, 0, 0; 1, 1, 2, 0, 3, 1, 0, 4, 0; 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 2, 0, 0, 4, 0, 0; 1, 5, 3, 0, 0, 3, 0, 1, 0; 1, 2, 4, 0, 0, 5, 0, 6, 0]

private theorem X3_mul : Matrix.mulVecLin X3 * A7 ^ 3 = 1 - B7 :=
  end_ext_single (by decide +kernel)

private theorem X1_mul : Matrix.mulVecLin X1 * A7 = 1 - B1 :=
  end_ext_single (by decide +kernel)

private theorem eq_B_of_mul_eq {X : Matrix (ZMod collatzNine.N) (ZMod collatzNine.N) (ZMod 7)}
    {T B : Module.End (ZMod 7) (ZMod collatzNine.N → ZMod 7)} (h : Matrix.mulVecLin X * T = 1 - B)
    {g : ZMod collatzNine.N → ZMod 7} (hg : T g = 0) : g = B g := by
  have := congrArg (fun S : Module.End (ZMod 7) (ZMod collatzNine.N → ZMod 7) => S g) h
  simp only [mul_apply_eq_comp, hg, map_zero, LinearMap.sub_apply, one_apply_eq_self]
    at this
  exact (sub_eq_zero.1 this.symm)

private def basisF7 : Fin 2 → (ZMod collatzNine.N → ZMod 7) := ![1, jordanVecF7]

private theorem span_basisF7_le : Submodule.span (ZMod 7) (Set.range basisF7) ≤
    LinearMap.ker (A7 ^ 2) := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  revert i
  decide +kernel

private theorem B7_mem (g : ZMod collatzNine.N → ZMod 7) :
    B7 g ∈ Submodule.span (ZMod 7) (Set.range basisF7) := by
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

private theorem ker_A7_three_le : LinearMap.ker (A7 ^ 3) ≤
    Submodule.span (ZMod 7) (Set.range basisF7) := fun g hg => by
  rw [eq_B_of_mul_eq X3_mul hg]
  exact B7_mem g

private theorem maxGen_eq : (affineOp (ZMod 7) collatzNine.N 5 3 1).maxGenEigenspace 2 =
    Submodule.span (ZMod 7) (Set.range basisF7) := by
  have h23 : LinearMap.ker (A7 ^ 2) = LinearMap.ker (A7 ^ Nat.succ 2) := by
    refine le_antisymm ?_ (ker_A7_three_le.trans span_basisF7_le)
    rw [pow_succ', Module.End.mul_eq_comp]
    exact LinearMap.ker_le_ker_comp (A7 ^ 2) A7
  apply le_antisymm
  · intro g hg
    rw [Module.End.mem_maxGenEigenspace] at hg
    obtain ⟨k, hk⟩ := hg
    have hk2 : (A7 ^ k) g = 0 := hk
    have hk' : g ∈ LinearMap.ker (A7 ^ (2 + k)) := by
      rw [LinearMap.mem_ker, pow_add, mul_apply_eq_comp, hk2, map_zero]
    rw [← Module.End.ker_pow_constant h23 k, LinearMap.mem_ker] at hk'
    refine ker_A7_three_le (LinearMap.mem_ker.2 ?_)
    rw [pow_succ', mul_apply_eq_comp, hk', map_zero]
  · intro g hg
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨2, span_basisF7_le hg⟩

/-- Remark 5.4(i): over `𝔽₇` (where `2 ^ 6 = 1`) the Collatz walk modulo `9` has a
two-dimensional generalized `2`-eigenspace. -/
theorem collatz_two_finrank_maxGenEigenspace_F7 :
    finrank (ZMod 7) ((collatzNine.P (ZMod 7)).maxGenEigenspace 2) = 2 := by
  rw [collatz_two_P_eq, maxGen_eq, finrank_span_eq_card, Fintype.card_fin]
  rw [basisF7, LinearIndependent.pair_iff]
  decide +kernel

/-- Remark 5.4(i), complement: over `𝔽₇` the `2`-eigenspace is still the constants, of
dimension `1`, so `P` is not diagonalizable over `𝔽₇` (a Jordan block of size `2` at `2`). -/
theorem collatz_two_finrank_eigenspace_F7 :
    finrank (ZMod 7) ((collatzNine.P (ZMod 7)).eigenspace 2) = 1 := by
  have h : (collatzNine.P (ZMod 7)).eigenspace 2 =
      (ZMod 7) ∙ (1 : ZMod collatzNine.N → ZMod 7) := by
    rw [collatz_two_P_eq]
    apply le_antisymm
    · intro g hg
      rw [Module.End.mem_eigenspace_iff] at hg
      have hA : A7 g = 0 := by
        simp only [A7, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hg,
          sub_self]
      rw [eq_B_of_mul_eq X1_mul hA]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        Module.End.mem_eigenspace_iff]
      decide +kernel
  rw [h, finrank_span_singleton (by decide)]

/-! ### Remark 5.4(iii): `(p, a, d, m, c) = (2, 3, 3, 2, 1)` -/

theorem twoExample_P_eq : twoExample.P ℤ = affineOp ℤ 8 3 2 1 :=
  twoExample.P_eq_affineOp ℤ 3 (by decide)

/-- Remark 5.4(iii): for `(p, a, d, m, c) = (2, 3, 3, 2, 1)` the index is `2`:
`(P - 2)(P ^ L - 1) ≠ 0` and `(P - 2)(P ^ L - 1) ^ 2 = 0` over `ℤ`, with `L = 2`; since `κ = 1`
(`Walk.twoExample_invariants`), the upper bound `(P - 2) D ^ κ = 0` fails for `p = 2`,
`d ≡ 3 (mod 4)`. -/
theorem twoExample_index :
    (twoExample.P ℤ - 2) * (twoExample.P ℤ ^ twoExample.ord - 1) ≠ 0 ∧
      (twoExample.P ℤ - 2) * (twoExample.P ℤ ^ twoExample.ord - 1) ^ 2 = 0 := by
  rw [Walk.twoExample_ord, twoExample_P_eq]
  refine ⟨fun h => ?_, end_ext_single (by decide +kernel)⟩
  have h0 := congrArg (fun T : Module.End ℤ (ZMod 8 → ℤ) => T (Pi.single 1 1) 0) h
  revert h0
  decide +kernel

/-! ### The example after Corollary 5.1: `(p, a, d, m, c) = (3, 2, 8, 0, 3)` -/

/-- `L = ord_9 8 = 2`. -/
theorem restartExample_ord : restartExample.ord = 2 := by
  unfold Walk.ord Walk.L ordPow
  rw [orderOf_eq_iff (by norm_num)]
  decide +kernel

/-- The example after Corollary 5.1: for `(p, a, d, m, c) = (3, 2, 8, 0, 3)` the restart
`(P - 2)(P ^ L - 1) = 0` holds over `ℤ` (with `L = 2`), although `w + s = 3 > e = 2`
(`Walk.restartExample_invariants`). -/
theorem restartExample_restart :
    (restartExample.P ℤ - 2) * (restartExample.P ℤ ^ restartExample.ord - 1) = 0 := by
  rw [restartExample_ord, restartExample.P_eq_affineOp ℤ 8 (by decide)]
  exact end_ext_single (by decide +kernel)

end Examples

end AffineWalk
