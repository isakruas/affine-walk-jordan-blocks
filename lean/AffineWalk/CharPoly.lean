/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  The characteristic polynomial of `P` (Proposition 2.3 and Theorem 1.2(1) of the paper).
-/
import AffineWalk.Upper

namespace AffineWalk

open Polynomial

/-! ### The weighted cyclic shift -/

/-- The weighted cyclic shift on `ℤ / ℓ`: the matrix with entries `ω` at `(i, i + 1)`. -/
def shiftMat (ℓ : ℕ) (ω : ℂ) : Matrix (ZMod ℓ) (ZMod ℓ) ℂ :=
  Matrix.of fun i j => if j = i + 1 then ω else 0

theorem shiftMat_pow (ℓ : ℕ) [NeZero ℓ] (ω : ℂ) (n : ℕ) :
    shiftMat ℓ ω ^ n = Matrix.of fun i j => if j = i + (n : ZMod ℓ) then ω ^ n else 0 := by
  induction n with
  | zero =>
    ext i j
    simp [Matrix.one_apply, eq_comm]
  | succ n ih =>
    rw [pow_succ', ih]
    ext i j
    simp only [Matrix.mul_apply, shiftMat, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Nat.cast_succ, pow_succ', add_assoc, add_comm (1 : ZMod ℓ), mul_ite, mul_zero]

theorem shiftMat_pow_self (ℓ : ℕ) [NeZero ℓ] (ω : ℂ) : shiftMat ℓ ω ^ ℓ = ω ^ ℓ • 1 := by
  rw [shiftMat_pow]
  ext i j
  simp [Matrix.one_apply, eq_comm]

theorem eq_zero_of_aeval_shiftMat (ℓ : ℕ) [NeZero ℓ] {ω : ℂ} (hω : ω ≠ 0) {q : ℂ[X]}
    (hq : q.natDegree < ℓ) (h : aeval (shiftMat ℓ ω) q = 0) : q = 0 := by
  rw [aeval_eq_sum_range' hq] at h
  ext n
  rw [coeff_zero]
  rcases lt_or_ge n ℓ with hn | hn
  · have h0 := congrFun (congrFun h 0) (n : ZMod ℓ)
    simp only [shiftMat_pow, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, zero_add,
      smul_eq_mul, Matrix.zero_apply] at h0
    rw [Finset.sum_eq_single n] at h0
    · simpa [hω] using h0
    · intro i hi hin
      have hne : ¬ (n : ZMod ℓ) = (i : ZMod ℓ) := by
        intro heq
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn,
          Nat.mod_eq_of_lt (Finset.mem_range.mp hi)] at heq
        exact hin heq.symm
      simp [hne]
    · intro h'
      exact absurd (Finset.mem_range.mpr hn) h'
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hq hn)

theorem charpoly_shiftMat (ℓ : ℕ) [NeZero ℓ] (ω : ℂ) :
    (shiftMat ℓ ω).charpoly = X ^ ℓ - C (ω ^ ℓ) := by
  have hℓ : ℓ ≠ 0 := NeZero.ne ℓ
  by_cases hω : ω = 0
  · have h0 : shiftMat ℓ ω = 0 := by
      ext i j
      simp [shiftMat, hω]
    rw [h0, Matrix.charpoly_zero, ZMod.card, hω, zero_pow hℓ, C_0, sub_zero]
  · have key : X ^ ℓ - C (ω ^ ℓ) - (shiftMat ℓ ω).charpoly = 0 := by
      by_contra hne
      refine hne (eq_zero_of_aeval_shiftMat ℓ hω ?_ ?_)
      · have h1 : (X ^ ℓ - C (ω ^ ℓ) - (shiftMat ℓ ω).charpoly).degree <
            (X ^ ℓ - C (ω ^ ℓ) : ℂ[X]).degree :=
          degree_sub_lt_left
            (by rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero hℓ), Matrix.charpoly_degree_eq_dim,
              ZMod.card])
            (monic_X_pow_sub_C _ hℓ).ne_zero
            (by rw [(monic_X_pow_sub_C _ hℓ).leadingCoeff, (Matrix.charpoly_monic _).leadingCoeff])
        rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero hℓ)] at h1
        exact (natDegree_lt_iff_degree_lt hne).mpr h1
      · simp [Matrix.aeval_self_charpoly, shiftMat_pow_self, Algebra.algebraMap_eq_smul_one,
          _root_.smul_pow]
    exact (sub_eq_zero.mp key).symm

/-! ### Block diagonal matrices and free permutations -/

theorem charpoly_blockDiagonal_const {n o : Type*} [Fintype n] [DecidableEq n] [Fintype o]
    [DecidableEq o] (B : Matrix n n ℂ) :
    (Matrix.blockDiagonal fun _ : o => B).charpoly = B.charpoly ^ Fintype.card o := by
  have h : (Matrix.blockDiagonal fun _ : o => B).charmatrix =
      Matrix.blockDiagonal fun _ : o => B.charmatrix := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    by_cases hk : k = k' <;> by_cases hij : i = j <;>
      simp [Matrix.blockDiagonal_apply, hk, hij]
  rw [Matrix.charpoly, h, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ]
  rfl

theorem perm_pow_mod {S : Type*} (σ : Equiv.Perm S) {ℓ : ℕ}
    (hσ : ∀ (x : S) (n : ℕ), (σ ^ n) x = x ↔ ℓ ∣ n) (x : S) (n : ℕ) :
    (σ ^ (n % ℓ)) x = (σ ^ n) x := by
  conv_rhs => rw [← Nat.mod_add_div n ℓ, pow_add, Equiv.Perm.mul_apply,
    (hσ x _).mpr (dvd_mul_right _ _)]

section FreePerm

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The characteristic polynomial of `ω` times the matrix of a permutation acting freely with
all orbits of size `ℓ`. -/
theorem charpoly_free_perm (σ : Equiv.Perm S) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hσ : ∀ (x : S) (n : ℕ), (σ ^ n) x = x ↔ ℓ ∣ n) (ω : ℂ) :
    (Matrix.of fun i j : S => if j = σ i then ω else 0).charpoly =
      (X ^ ℓ - C (ω ^ ℓ)) ^ (Fintype.card S / ℓ) := by
  classical
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  let st : Setoid S := Equiv.Perm.SameCycle.setoid σ
  have : Fintype (Quotient st) := Fintype.ofFinite _
  let f : ZMod ℓ × Quotient st → S := fun x => (σ ^ x.1.val) x.2.out
  have hf_inj : Function.Injective f := by
    rintro ⟨i, q⟩ ⟨i', q'⟩ h
    simp only [f] at h
    have hq : q = q' := by
      have h1 : Equiv.Perm.SameCycle σ ((σ ^ i.val) q.out) ((σ ^ i'.val) q'.out) := by rw [h]
      rw [Equiv.Perm.sameCycle_pow_left, Equiv.Perm.sameCycle_pow_right] at h1
      exact Quotient.out_equiv_out.mp h1
    subst hq
    have hi := ZMod.val_lt i
    have hi' := ZMod.val_lt i'
    have h2 : (σ ^ (ℓ - i'.val + i.val)) q.out = q.out := by
      rw [pow_add, Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply, ← pow_add,
        Nat.sub_add_cancel hi'.le]
      exact (hσ _ _).mpr dvd_rfl
    have h3 := (hσ _ _).mp h2
    have h4 : ℓ - i'.val + i.val = ℓ := Nat.eq_of_dvd_of_lt_two_mul (by omega) h3 (by omega)
    have h5 : i = i' := ZMod.val_injective ℓ (by omega)
    rw [h5]
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := σ) (Quotient.mk_out y)
    refine ⟨((n : ZMod ℓ), ⟦y⟧), ?_⟩
    simp only [f]
    rw [ZMod.val_natCast, perm_pow_mod σ hσ]
    exact hn
  let e : ZMod ℓ × Quotient st ≃ S := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he : ∀ i q, σ (e (i, q)) = e (i + 1, q) := by
    intro i q
    show σ ((σ ^ i.val) q.out) = (σ ^ (i + 1).val) q.out
    rw [← Equiv.Perm.mul_apply, ← pow_succ', ← perm_pow_mod σ hσ _ (i.val + 1)]
    congr 2
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  have hmat : Matrix.reindex e.symm e.symm (Matrix.of fun i j : S => if j = σ i then ω else 0) =
      Matrix.blockDiagonal fun _ : Quotient st => shiftMat ℓ ω := by
    ext ⟨i, q⟩ ⟨i', q'⟩
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Matrix.of_apply, he,
      e.apply_eq_iff_eq, Prod.mk.injEq, Matrix.blockDiagonal_apply, shiftMat]
    by_cases hq : q = q' <;> simp [hq, eq_comm]
  have hcard : Fintype.card (Quotient st) = Fintype.card S / ℓ := by
    have h1 := Fintype.card_congr e
    rw [Fintype.card_prod, ZMod.card] at h1
    rw [← h1, Nat.mul_div_cancel_left _ hℓ]
  rw [← Matrix.charpoly_reindex e.symm, hmat, charpoly_blockDiagonal_const, charpoly_shiftMat,
    hcard]

end FreePerm

namespace Walk

variable (W : Walk)

/-! ### Levels of frequencies -/

/-- The level of a frequency: `lev θ = a - v(θ)`, so that `χ_θ` is a function of
`r mod p ^ lev θ`. -/
def lev (θ : ZMod W.N) : ℕ := W.a - W.v θ

theorem lev_le (θ : ZMod W.N) : W.lev θ ≤ W.a := Nat.sub_le _ _

theorem lev_eq_zero_iff (θ : ZMod W.N) : W.lev θ = 0 ↔ θ = 0 := by
  rw [← W.v_eq_a_iff]
  have := W.v_le θ
  unfold lev
  omega

theorem v_inv_mul (θ : ZMod W.N) : W.v ((W.d : ZMod W.N)⁻¹ * θ) = W.v θ := by
  have h : (W.d : ZMod W.N) * ((W.d : ZMod W.N)⁻¹ * θ) = θ := by
    rw [← mul_assoc, W.d_mul_inv, one_mul]
  conv_rhs => rw [← h, W.v_mul_of_isUnit W.isUnit_d]

/-- `d ^ n θ = θ` iff `L_{lev θ} ∣ n`: multiplication by `d` acts freely on each level. -/
theorem d_pow_mul_eq_iff_lev (θ : ZMod W.N) (n : ℕ) :
    (W.d : ZMod W.N) ^ n * θ = θ ↔ W.L (W.lev θ) ∣ n := by
  constructor
  · intro h
    have h2 : ((W.d : ZMod W.N) ^ n - 1) * θ = 0 := by linear_combination h
    rw [W.mul_eq_zero_iff] at h2
    exact (W.L_dvd_iff (Nat.sub_le _ _) n).mpr (by omega)
  · exact W.d_pow_mul_eq

/-- The number of frequencies of level at most `j` is `p ^ j`. -/
theorem card_lev_le {j : ℕ} (hj : j ≤ W.a) :
    (Finset.univ.filter fun θ : ZMod W.N => W.lev θ ≤ j).card = W.p ^ j := by
  have h1 : ∀ θ : ZMod W.N, W.lev θ ≤ j ↔ W.p ^ (W.a - j) ∣ θ.val := by
    intro θ
    rw [← le_capVal_iff (Nat.sub_le _ _)]
    have := W.v_le θ
    unfold lev v at *
    omega
  have h2 : (Finset.univ.filter fun θ : ZMod W.N => W.lev θ ≤ j).card =
      ((Finset.range W.N).filter fun x => W.p ^ (W.a - j) ∣ x).card := by
    apply Finset.card_bij (fun θ _ => θ.val)
    · intro θ hθ
      rw [Finset.mem_filter] at hθ ⊢
      exact ⟨Finset.mem_range.mpr (ZMod.val_lt θ), (h1 θ).mp hθ.2⟩
    · intro θ _ θ' _ h
      exact ZMod.val_injective _ h
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      refine ⟨(x : ZMod W.N), ?_, ZMod.val_cast_of_lt hx.1⟩
      rw [Finset.mem_filter, h1, ZMod.val_cast_of_lt hx.1]
      exact ⟨Finset.mem_univ _, hx.2⟩
  have h3 : ((Finset.range W.N).filter fun x => W.p ^ (W.a - j) ∣ x) =
      (Finset.range (W.p ^ j)).image (fun y => W.p ^ (W.a - j) * y) := by
    have hN : W.N = W.p ^ (W.a - j) * W.p ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, y, rfl⟩
      rw [hN] at hx
      exact ⟨y, lt_of_mul_lt_mul_left hx (Nat.zero_le _), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [hN]
      exact ⟨Nat.mul_lt_mul_of_pos_left hy (pow_pos W.prime.pos _), dvd_mul_right _ _⟩
  rw [h2, h3, Finset.card_image_of_injective _
    (mul_right_injective₀ (pow_pos W.prime.pos _).ne'), Finset.card_range]

/-- The number of frequencies of level `j` is `φ(p ^ j)`, for `1 ≤ j ≤ a`. -/
theorem card_lev {j : ℕ} (hj : 1 ≤ j) (hja : j ≤ W.a) :
    Fintype.card {θ : ZMod W.N // W.lev θ = j} = Nat.totient (W.p ^ j) := by
  rw [Fintype.card_subtype, Nat.totient_prime_pow W.prime hj]
  have h1 := W.card_lev_le hja
  have h2 := W.card_lev_le (j := j - 1) (by omega)
  have h3 : (Finset.univ.filter fun θ : ZMod W.N => W.lev θ ≤ j) =
      (Finset.univ.filter fun θ : ZMod W.N => W.lev θ ≤ j - 1) ∪
        (Finset.univ.filter fun θ : ZMod W.N => W.lev θ = j) := by
    ext θ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have h4 : Disjoint (Finset.univ.filter fun θ : ZMod W.N => W.lev θ ≤ j - 1)
      (Finset.univ.filter fun θ : ZMod W.N => W.lev θ = j) := by
    rw [Finset.disjoint_filter]
    intro θ _ h
    omega
  rw [h3, Finset.card_union_of_disjoint h4, h2] at h1
  have h5 : W.p ^ j = W.p ^ (j - 1) * W.p := by rw [← pow_succ, Nat.sub_add_cancel hj]
  rw [h5] at h1
  rw [Nat.mul_sub_one]
  omega

/-! ### The matrix of `P_ω` in the basis of characters -/

/-- The matrix of `P_ω` in the basis of characters. -/
noncomputable def PwMat (ω₀ ω₁ : ℂ) : Matrix (ZMod W.N) (ZMod W.N) ℂ :=
  LinearMap.toMatrix W.chiBasis W.chiBasis (W.Pw ℂ ω₀ ω₁)

theorem PwMat_apply (ω₀ ω₁ : ℂ) (i j : ZMod W.N) :
    W.PwMat ω₀ ω₁ i j = (if j = W.d * i then ω₀ else 0) +
      (if i = W.m * ((W.d : ZMod W.N)⁻¹ * j) then
        ω₁ * W.ee ((W.d : ZMod W.N)⁻¹ * j * W.c) else 0) := by
  have hj : j = (W.d : ZMod W.N) * ((W.d : ZMod W.N)⁻¹ * j) := by
    rw [← mul_assoc, W.d_mul_inv, one_mul]
  have hiff : (W.d : ZMod W.N)⁻¹ * j = i ↔ j = W.d * i := by
    constructor
    · rintro rfl
      exact hj
    · rintro rfl
      rw [← mul_assoc, W.inv_mul_d, one_mul]
  have hP : W.Pw ℂ ω₀ ω₁ (W.chi j) = ω₀ • W.chi ((W.d : ZMod W.N)⁻¹ * j) +
      (ω₁ * W.ee ((W.d : ZMod W.N)⁻¹ * j * W.c)) •
        W.chi ((W.m : ZMod W.N) * ((W.d : ZMod W.N)⁻¹ * j)) := by
    rw [← W.Pw_chi, ← hj]
  rw [PwMat, LinearMap.toMatrix_apply, W.chiBasis_apply, hP, ← W.chiBasis_apply,
    ← W.chiBasis_apply, map_add, map_smul, map_smul, Module.Basis.repr_self,
    Module.Basis.repr_self]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, hiff, eq_comm (a := i)]

/-- In the basis of characters ordered by level, `P_ω` is block triangular. -/
theorem PwMat_blockTriangular (ω₀ ω₁ : ℂ) : (W.PwMat ω₀ ω₁).BlockTriangular W.lev := by
  intro i j hij
  have h1 : ¬ j = W.d * i := by
    rintro rfl
    rw [lev, lev, W.v_mul_of_isUnit W.isUnit_d] at hij
    omega
  have h2 : ¬ i = W.m * ((W.d : ZMod W.N)⁻¹ * j) := by
    rintro rfl
    rw [lev, lev, W.v_mul, W.v_m, W.v_inv_mul] at hij
    omega
  simp [W.PwMat_apply, h1, h2]

/-- The diagonal block of level `0` is the `1 × 1` block `ω₀ + ω₁`. -/
theorem charpoly_block_zero (ω₀ ω₁ : ℂ) :
    ((W.PwMat ω₀ ω₁).toSquareBlock W.lev 0).charpoly = X - C (ω₀ + ω₁) := by
  have : Unique {θ : ZMod W.N // W.lev θ = 0} :=
    { default := ⟨0, (W.lev_eq_zero_iff 0).mpr rfl⟩
      uniq := fun θ => Subtype.ext ((W.lev_eq_zero_iff θ.1).mp θ.2) }
  have hdef : ((default : {θ : ZMod W.N // W.lev θ = 0}) : ZMod W.N) = 0 :=
    (W.lev_eq_zero_iff _).mp (default : {θ : ZMod W.N // W.lev θ = 0}).2
  rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq, Matrix.toSquareBlock_def,
    Matrix.of_apply, W.PwMat_apply, hdef]
  simp

/-- Multiplication by `d` on the frequencies of level `j`. -/
def mulD (j : ℕ) : Equiv.Perm {θ : ZMod W.N // W.lev θ = j} where
  toFun θ := ⟨W.d * θ.1, by rw [lev, W.v_mul_of_isUnit W.isUnit_d]; exact θ.2⟩
  invFun θ := ⟨(W.d : ZMod W.N)⁻¹ * θ.1, by rw [lev, W.v_inv_mul]; exact θ.2⟩
  left_inv θ := Subtype.ext (by simp [← mul_assoc, W.inv_mul_d])
  right_inv θ := Subtype.ext (by simp [← mul_assoc, W.d_mul_inv])

theorem mulD_apply (j : ℕ) (θ : {θ : ZMod W.N // W.lev θ = j}) :
    (W.mulD j θ : ZMod W.N) = W.d * θ := rfl

theorem mulD_pow_apply (j n : ℕ) (θ : {θ : ZMod W.N // W.lev θ = j}) :
    ((W.mulD j ^ n) θ : ZMod W.N) = (W.d : ZMod W.N) ^ n * θ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, W.mulD_apply, ih, pow_succ', mul_assoc]

/-- The diagonal block of level `j ≥ 1` is `ω₀` times the permutation matrix of the
multiplication by `d`, whose cycles all have length `L_j`. -/
theorem charpoly_block (ω₀ ω₁ : ℂ) {j : ℕ} (hj : 1 ≤ j) (hja : j ≤ W.a) :
    ((W.PwMat ω₀ ω₁).toSquareBlock W.lev j).charpoly =
      (X ^ W.L j - C (ω₀ ^ W.L j)) ^ (Nat.totient (W.p ^ j) / W.L j) := by
  have hmat : (W.PwMat ω₀ ω₁).toSquareBlock W.lev j =
      Matrix.of fun i i' => if i' = W.mulD j i then ω₀ else 0 := by
    ext i i'
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.of_apply, W.PwMat_apply]
    have h2 : ¬ (i : ZMod W.N) = W.m * ((W.d : ZMod W.N)⁻¹ * i') := by
      intro h
      have h1 := congrArg W.v h
      rw [W.v_mul, W.v_m, W.v_inv_mul] at h1
      have hi := i.2
      have hi' := i'.2
      have he := W.one_le_e
      unfold lev at hi hi'
      omega
    simp [h2, Subtype.ext_iff, mulD_apply]
  rw [hmat, charpoly_free_perm (W.mulD j) (W.L_pos j) ?_ ω₀, W.card_lev hj hja]
  intro θ n
  rw [Subtype.ext_iff, W.mulD_pow_apply, W.d_pow_mul_eq_iff_lev, θ.2]

/-- Proposition 2.3 (characteristic polynomial), with weights:
`det(x - P_ω) = (x - (ω₀ + ω₁)) ∏_{j=1}^{a} (x^{L_j} - ω₀^{L_j})^{φ(p^j)/L_j}`. -/
theorem charpoly_Pw (ω₀ ω₁ : ℂ) :
    (W.Pw ℂ ω₀ ω₁).charpoly =
      (X - C (ω₀ + ω₁)) *
        ∏ j ∈ Finset.Icc 1 W.a, (X ^ W.L j - C (ω₀ ^ W.L j)) ^ (Nat.totient (W.p ^ j) / W.L j) := by
  rw [← LinearMap.charpoly_toMatrix _ W.chiBasis]
  change (W.PwMat ω₀ ω₁).charpoly = _
  have hsub : Finset.image W.lev Finset.univ ⊆ Finset.range (W.a + 1) := by
    intro j hj
    obtain ⟨θ, -, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (W.lev_le θ))
  have hr : Finset.range (W.a + 1) = insert 0 (Finset.Icc 1 W.a) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [(W.PwMat_blockTriangular ω₀ ω₁).charpoly, Finset.prod_subset hsub (fun j _ hj => ?_)]
  · rw [hr, Finset.prod_insert (by simp), W.charpoly_block_zero]
    congr 1
    exact Finset.prod_congr rfl fun j hj =>
      W.charpoly_block ω₀ ω₁ (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  · have : IsEmpty {θ : ZMod W.N // W.lev θ = j} :=
      ⟨fun θ => hj (Finset.mem_image.mpr ⟨θ.1, Finset.mem_univ _, θ.2⟩)⟩
    exact Matrix.charpoly_isEmpty

/-- The unweighted case: `det(x - P) = (x - 2) ∏_{j=1}^{a} (x^{L_j} - 1)^{φ(p^j)/L_j}`. -/
theorem charpoly_P :
    (W.P ℂ).charpoly =
      (X - C 2) * ∏ j ∈ Finset.Icc 1 W.a, (X ^ W.L j - 1) ^ (Nat.totient (W.p ^ j) / W.L j) := by
  rw [P, W.charpoly_Pw, one_add_one_eq_two]
  simp only [one_pow, C_1]

/-- `L_j = ord_{p^j}(d)` divides `φ(p^j)`. -/
theorem L_dvd_totient (j : ℕ) : W.L j ∣ Nat.totient (W.p ^ j) := by
  have hcop : Nat.Coprime W.d (W.p ^ j) :=
    Nat.Coprime.pow_right j ((W.prime.coprime_iff_not_dvd.2 W.not_dvd_d).symm)
  have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ W.d_pos)).1 (Nat.ModEq.pow_totient hcop).symm
  exact (pow_dvd_pow_sub_one_iff W.d_pos j _).1 h

/-- Theorem 1.2(1), the spectrum: the eigenvalues of `P_ω` are `ω₀ + ω₁` and the `μ` with
`μ ^ L = ω₀ ^ L`, where `L = ord_{p^a}(d)`. -/
theorem hasEigenvalue_Pw_iff (ω₀ ω₁ μ : ℂ) :
    (W.Pw ℂ ω₀ ω₁).HasEigenvalue μ ↔ μ = ω₀ + ω₁ ∨ μ ^ W.ord = ω₀ ^ W.ord := by
  have hexp : ∀ j, Nat.totient (W.p ^ j) / W.L j ≠ 0 := fun j =>
    (Nat.div_pos (Nat.le_of_dvd (Nat.totient_pos.2 (pow_pos W.prime.pos j)) (W.L_dvd_totient j))
      (W.L_pos j)).ne'
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, W.charpoly_Pw, IsRoot.def, eval_mul,
    eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff]
  simp only [eval_sub, eval_X, eval_C, eval_pow, pow_eq_zero_iff (hexp _), sub_eq_zero]
  refine or_congr_right ⟨?_, fun h => ⟨W.a, Finset.mem_Icc.mpr ⟨W.one_le_a, le_rfl⟩, h⟩⟩
  rintro ⟨j, hj, h⟩
  obtain ⟨k, hk⟩ := W.L_dvd_L (Finset.mem_Icc.mp hj).2
  rw [ord, hk, pow_mul, pow_mul, h]

end Walk

end AffineWalk
