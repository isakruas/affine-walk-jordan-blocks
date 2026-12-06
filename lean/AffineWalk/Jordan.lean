/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  Jordan blocks via the minimal polynomial: the size of the largest Jordan block of an
  endomorphism at an eigenvalue is the multiplicity of that eigenvalue as a root of the minimal
  polynomial, and (over an algebraically closed field) an endomorphism is diagonalizable iff its
  minimal polynomial is squarefree, iff all its Jordan blocks have size at most one. These are
  the linear-algebra facts behind Theorem 1.2(3),(4) of the paper.
-/
import Mathlib

namespace AffineWalk
open Polynomial Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The size of the largest Jordan block of `T` at `μ`: the least `k` such that
`ker (T - μ)^k = ker (T - μ)^(k+1)` (the nilpotency index of `T - μ` on the generalized
eigenspace of `μ`; it is `0` iff `μ` is not an eigenvalue). -/
noncomputable def jordanIndex (T : End K V) (μ : K) : ℕ :=
  sInf {k : ℕ | LinearMap.ker ((T - algebraMap K (End K V) μ) ^ k) =
    LinearMap.ker ((T - algebraMap K (End K V) μ) ^ (k + 1))}

omit [FiniteDimensional K V] in
private lemma aeval_X_sub_C_pow_jordan (T : End K V) (μ : K) (k : ℕ) :
    aeval T ((X - C μ) ^ k) = (T - algebraMap K (End K V) μ) ^ k := by
  simp [map_pow, map_sub, aeval_X, aeval_C]

private lemma minpoly_ne_zero_jordan (T : End K V) : minpoly K T ≠ 0 :=
  minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)

/-- The kernels of the powers of `T - μ` stabilize at step `k` iff `k` is at least the root
multiplicity of `μ` in the minimal polynomial. -/
private lemma ker_stable_iff (T : End K V) (μ : K) (k : ℕ) :
    LinearMap.ker ((T - algebraMap K (End K V) μ) ^ k) =
      LinearMap.ker ((T - algebraMap K (End K V) μ) ^ (k + 1)) ↔
    (minpoly K T).rootMultiplicity μ ≤ k := by
  set N := T - algebraMap K (End K V) μ with hN
  set m := (minpoly K T).rootMultiplicity μ with hm
  obtain ⟨R, hR, hRdvd⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly K T) (minpoly_ne_zero_jordan T) μ
  rw [← hm] at hR
  have hcop : IsCoprime (X - C μ) R := (irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr hRdvd
  -- `ker N^j ≤ ker N^m` for every `j`
  have key : ∀ j, LinearMap.ker (N ^ j) ≤ LinearMap.ker (N ^ m) := by
    intro j v hv
    obtain ⟨a, b, hab⟩ := hcop.pow_left (m := j)
    have hpoly : (X - C μ) ^ m = (a * (X - C μ) ^ m) * (X - C μ) ^ j + b * minpoly K T := by
      rw [hR]
      linear_combination (-(X - C μ) ^ m) * hab
    rw [LinearMap.mem_ker] at hv ⊢
    have := congrArg (fun p => aeval T p v) hpoly
    simp only [map_add, map_mul, minpoly.aeval, mul_zero, add_zero, mul_apply_eq_comp,
      aeval_X_sub_C_pow_jordan, ← hN, hv, map_zero] at this
    exact this
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hstab : LinearMap.ker (N ^ m) = LinearMap.ker (N ^ k) := by
      rw [Module.End.ker_pow_constant h (m - k), Nat.add_sub_cancel' hlt.le]
    have hann : aeval T ((X - C μ) ^ k * R) = 0 := by
      ext v
      rw [map_mul, mul_apply_eq_comp, aeval_X_sub_C_pow_jordan, ← hN, LinearMap.zero_apply,
        ← LinearMap.mem_ker, ← hstab, LinearMap.mem_ker, ← aeval_X_sub_C_pow_jordan,
        ← mul_apply_eq_comp, ← map_mul, ← hR, minpoly.aeval, LinearMap.zero_apply]
    have hdvd := minpoly.dvd K T hann
    have hR0 : R ≠ 0 := by
      rintro rfl
      exact hRdvd (dvd_zero _)
    have hne : (X - C μ) ^ k * R ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero μ)) hR0
    have h1 : m ≤ ((X - C μ) ^ k * R).rootMultiplicity μ :=
      (le_rootMultiplicity_iff hne).mpr
        ((le_rootMultiplicity_iff (minpoly_ne_zero_jordan T)).mp le_rfl |>.trans hdvd)
    rw [rootMultiplicity_mul hne, rootMultiplicity_X_sub_C_pow,
      rootMultiplicity_eq_zero (fun h => hRdvd (dvd_iff_isRoot.mpr h))] at h1
    omega
  · intro hk
    refine le_antisymm (fun v hv => ?_) ?_
    · rw [LinearMap.mem_ker] at hv ⊢
      rw [pow_succ', mul_apply_eq_comp, hv, map_zero]
    · intro v hv
      have hv' := key (k + 1) hv
      rw [LinearMap.mem_ker] at hv' ⊢
      rw [← Nat.sub_add_cancel hk, pow_add, mul_apply_eq_comp, hv', map_zero]

/-- Fact used in the proof of Theorem 1.2 (minimal polynomial and Jordan blocks): the
largest Jordan block at an eigenvalue has size equal to its multiplicity in the minimal
polynomial. -/
theorem jordanIndex_eq_rootMultiplicity (T : End K V) (μ : K) :
    jordanIndex T μ = (minpoly K T).rootMultiplicity μ := by
  have hset : {k : ℕ | LinearMap.ker ((T - algebraMap K (End K V) μ) ^ k) =
      LinearMap.ker ((T - algebraMap K (End K V) μ) ^ (k + 1))} =
      {k | (minpoly K T).rootMultiplicity μ ≤ k} := by
    ext k
    exact ker_stable_iff T μ k
  rw [jordanIndex, hset]
  exact csInf_Ici

/-- `jordanIndex T μ ≤ k` iff the kernels of the powers of `T - μ` have stabilized at `k`. -/
theorem jordanIndex_le_iff (T : End K V) (μ : K) (k : ℕ) :
    jordanIndex T μ ≤ k ↔ LinearMap.ker ((T - algebraMap K (End K V) μ) ^ k) =
      LinearMap.ker ((T - algebraMap K (End K V) μ) ^ (k + 1)) := by
  rw [jordanIndex_eq_rootMultiplicity, ker_stable_iff]

/-- The largest Jordan block at `μ` has size `0` iff `μ` is not an eigenvalue. -/
theorem jordanIndex_eq_zero_iff (T : End K V) (μ : K) :
    jordanIndex T μ = 0 ↔ ¬ T.HasEigenvalue μ := by
  rw [jordanIndex_eq_rootMultiplicity, Module.End.hasEigenvalue_iff_isRoot,
    rootMultiplicity_eq_zero_iff]
  exact ⟨fun h hr => minpoly_ne_zero_jordan T (h hr), fun h hr => absurd hr h⟩

/-- `T` is diagonalizable: the eigenspaces span the whole space. -/
def IsDiagonalizable (T : End K V) : Prop := ⨆ μ : K, End.eigenspace T μ = ⊤

/-- Over an algebraically closed field, `T` is diagonalizable iff its minimal polynomial is
squarefree (used for the diagonalizability criterion of Theorem 1.2(4)). -/
theorem isDiagonalizable_iff_squarefree [IsAlgClosed K] (T : End K V) :
    IsDiagonalizable T ↔ Squarefree (minpoly K T) := by
  classical
  constructor
  · intro hT
    set S := (minpoly K T).roots.toFinset
    set p : K[X] := ∏ μ ∈ S, (X - C μ)
    have hsq : Squarefree p := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun a _ b _ hab => ?_)
        (fun μ _ => (irreducible_X_sub_C μ).squarefree)
      exact ((pairwise_coprime_X_sub_C (fun _ _ h => h)) hab).isRelPrime
    have hann : aeval T p = 0 := by
      have htop : ∀ v, aeval T p v = 0 := by
        intro v
        have hv : v ∈ ⨆ μ : K, End.eigenspace T μ := hT ▸ Submodule.mem_top
        induction hv using Submodule.iSup_induction' with
        | mem μ x hx =>
          by_cases hx0 : x = 0
          · rw [hx0, map_zero]
          · have hev : T.HasEigenvector μ x := ⟨hx, hx0⟩
            rw [Module.End.aeval_apply_of_hasEigenvector hev]
            have hroot : (minpoly K T).IsRoot μ := Module.End.hasEigenvalue_iff_isRoot.mp
              (Module.End.hasEigenvalue_of_hasEigenvector hev)
            have hμS : μ ∈ S := by
              rw [Multiset.mem_toFinset, mem_roots (minpoly_ne_zero_jordan T)]
              exact hroot
            rw [eval_prod, Finset.prod_eq_zero hμS (by simp), zero_smul]
        | zero => exact map_zero _
        | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      ext v
      exact htop v
    exact hsq.squarefree_of_dvd (minpoly.dvd K T hann)
  · intro h
    exact (Module.End.isSemisimple_of_squarefree_aeval_eq_zero h (minpoly.aeval K T))
      |>.iSup_eigenspace_eq_top

/-- Over an algebraically closed field, `T` is diagonalizable iff all its Jordan blocks have
size at most `1`. -/
theorem isDiagonalizable_iff_forall_jordanIndex_le_one [IsAlgClosed K] (T : End K V) :
    IsDiagonalizable T ↔ ∀ μ, jordanIndex T μ ≤ 1 := by
  classical
  have h0 := minpoly_ne_zero_jordan T
  rw [isDiagonalizable_iff_squarefree, ← PerfectField.separable_iff_squarefree,
    ← nodup_roots_iff_of_splits h0 (IsAlgClosed.splits _), Multiset.nodup_iff_count_le_one]
  simp only [count_roots, jordanIndex_eq_rootMultiplicity]

end AffineWalk
