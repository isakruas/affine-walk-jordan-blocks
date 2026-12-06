/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  Largest Jordan blocks of affine random walks modulo prime powers: root module.

  This file imports the whole formalization and states nothing new. For each headline result of
  the paper it checks, with `#guard_msgs`, that the result depends only on the three standard
  axioms `propext`, `Classical.choice` and `Quot.sound` (no `sorryAx`, no extra axiom, no
  `native_decide`). See `README.md` for the correspondence with the paper.
-/
import AffineWalk.Defs
import AffineWalk.Val
import AffineWalk.Order
import AffineWalk.Fourier
import AffineWalk.Levels
import AffineWalk.Upper
import AffineWalk.Gauss
import AffineWalk.Lower
import AffineWalk.MinPoly
import AffineWalk.CharPoly
import AffineWalk.Jordan
import AffineWalk.Lifting
import AffineWalk.Rings
import AffineWalk.Spaces
import AffineWalk.Spectrum
import AffineWalk.Witness
import AffineWalk.Examples
import AffineWalk.Multi
import AffineWalk.Intro
import AffineWalk.Literature

namespace AffineWalk

/-! ### Section 1 -/

/--
info: 'AffineWalk.Walk.kappa_eq_min' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.kappa_eq_min

/--
info: 'AffineWalk.Examples.P_single_eq_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Examples.P_single_eq_card

/--
info: 'AffineWalk.Examples.collatz_P_single_eq_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Examples.collatz_P_single_eq_card

/--
info: 'AffineWalk.Walk.norm_eq_one_of_hasEigenvalue_P' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.norm_eq_one_of_hasEigenvalue_P

/--
info: 'AffineWalk.Walk.norm_eq_half_of_hasEigenvalue_Q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.norm_eq_half_of_hasEigenvalue_Q

/-! ### Section 1, two examples modulo 9 -/

/--
info: 'AffineWalk.Intro.collatzNine_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Intro.collatzNine_invariants

/--
info: 'AffineWalk.Intro.collatzNine_minpoly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Intro.collatzNine_minpoly

/--
info: 'AffineWalk.Intro.collatzNine_charpoly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Intro.collatzNine_charpoly

/--
info: 'AffineWalk.Intro.collatzNine_diag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Intro.collatzNine_diag

/--
info: 'AffineWalk.Intro.collatzNine_restart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Intro.collatzNine_restart

/--
info: 'AffineWalk.Intro.collatzNine_restart_ring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Intro.collatzNine_restart_ring

/--
info: 'AffineWalk.Intro.collatzNine_rank_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Intro.collatzNine_rank_one

/--
info: 'AffineWalk.Intro.tenWalk_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Intro.tenWalk_invariants

/--
info: 'AffineWalk.Intro.tenWalk_D_sq_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Intro.tenWalk_D_sq_apply

/--
info: 'AffineWalk.Intro.tenWalk_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Intro.tenWalk_witness

/--
info: 'AffineWalk.Intro.tenWalk_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Intro.tenWalk_index

/--
info: 'AffineWalk.Intro.tenWalk_minpoly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Intro.tenWalk_minpoly

/--
info: 'AffineWalk.Intro.tenWalk_charpoly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Intro.tenWalk_charpoly

/--
info: 'AffineWalk.Intro.tenWalk_jordan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Intro.tenWalk_jordan

/--
info: 'AffineWalk.Intro.tenWalk_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Intro.tenWalk_finrank

/-! ### Theorem 1.1 -/

/--
info: 'AffineWalk.Walk.index_tfae' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.index_tfae

/--
info: 'AffineWalk.Walk.isLeast_index_P' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.isLeast_index_P

/--
info: 'AffineWalk.Walk.index_upper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.index_upper

/--
info: 'AffineWalk.Walk.index_P_lower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.index_P_lower

/--
info: 'AffineWalk.Walk.index_Pw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.index_Pw

/--
info: 'AffineWalk.Walk.index_tfae_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.index_tfae_of_odd

/--
info: 'AffineWalk.Walk.isLeast_index_P_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.isLeast_index_P_of_odd

/--
info: 'AffineWalk.Walk.index_upper_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.index_upper_of_odd

/-! ### Theorem 1.2 -/

/--
info: 'AffineWalk.Walk.jordan_charpoly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.jordan_charpoly

/--
info: 'AffineWalk.Walk.hasEigenvalue_P_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.hasEigenvalue_P_iff

/--
info: 'AffineWalk.Walk.eigenspace_P_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.eigenspace_P_two

/--
info: 'AffineWalk.Walk.jordan_two_simple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.jordan_two_simple

/--
info: 'AffineWalk.Walk.minpoly_P_cyclotomic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.minpoly_P_cyclotomic

/--
info: 'AffineWalk.Walk.jordanIndex_P_primitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.jordanIndex_P_primitive

/--
info: 'AffineWalk.Walk.isGreatest_jordanIndex_P' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.isGreatest_jordanIndex_P

/--
info: 'AffineWalk.Walk.isDiagonalizable_P_iff'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.isDiagonalizable_P_iff'

/--
info: 'AffineWalk.Walk.jordan_structure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.jordan_structure

/-! ### Equations (1)-(3) -/

/--
info: 'AffineWalk.Walk.V_eq_V_pred_oplus_F' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.V_eq_V_pred_oplus_F

/--
info: 'AffineWalk.Walk.iSupIndep_levelPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.iSupIndep_levelPiece

/--
info: 'AffineWalk.Walk.iSup_levelPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.iSup_levelPiece

/--
info: 'AffineWalk.Walk.P_pow_ord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.P_pow_ord

/--
info: 'AffineWalk.Walk.D_eq_sum_Psi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.D_eq_sum_Psi

/--
info: 'AffineWalk.Walk.Psi_telescope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.Psi_telescope

/-! ### Lemma 2.1 -/

/--
info: 'AffineWalk.Walk.Xg_mem_V' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.Xg_mem_V

/--
info: 'AffineWalk.Walk.Xg_mem_F' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.Xg_mem_F

/--
info: 'AffineWalk.Walk.Psi_mem_V' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.Psi_mem_V

/--
info: 'AffineWalk.Walk.D_mem_V' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.D_mem_V

/-! ### Lemma 2.2 -/

/--
info: 'AffineWalk.Walk.L_eq_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.L_eq_of_odd

/--
info: 'AffineWalk.Walk.L_eq_mul_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.L_eq_mul_iff

/--
info: 'AffineWalk.Walk.residues_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.residues_eq

/--
info: 'AffineWalk.Walk.L_eq_L_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.L_eq_L_one

/--
info: 'AffineWalk.Walk.injOn_castHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.injOn_castHom

/-! ### Proposition 2.3 -/

/--
info: 'AffineWalk.Walk.charpoly_Pw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.charpoly_Pw

/--
info: 'AffineWalk.Walk.charpoly_P' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.charpoly_P

/--
info: 'AffineWalk.Walk.rootMultiplicity_two_charpoly_P' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.rootMultiplicity_two_charpoly_P

/--
info: 'AffineWalk.Walk.P_eq_two_smul_iff_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.P_eq_two_smul_iff_rat

/--
info: 'AffineWalk.Walk.P_sub_two_mul_D_pow_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.P_sub_two_mul_D_pow_eq_zero_iff

/-! ### Lemma 3.1 -/

/--
info: 'AffineWalk.Walk.fibre_sweep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.fibre_sweep

/--
info: 'AffineWalk.Walk.sweep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.sweep

/-! ### Lemma 3.2 -/

/--
info: 'AffineWalk.Walk.periodicity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.periodicity

/--
info: 'AffineWalk.Walk.Psi_ord_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.Psi_ord_eq_zero

/--
info: 'AffineWalk.Walk.Cu_periodic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.Cu_periodic

/-! ### Theorem 3.3 -/

/--
info: 'AffineWalk.Walk.level_drop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.level_drop

/--
info: 'AffineWalk.Walk.D_pow_kappa_mem_V_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.D_pow_kappa_mem_V_zero

/--
info: 'AffineWalk.Walk.P_sub_two_mul_D_pow_kappa' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.P_sub_two_mul_D_pow_kappa

/-! ### Equation (4) -/

/--
info: 'AffineWalk.Walk.eq_leading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.eq_leading

/--
info: 'AffineWalk.Walk.D1_pow_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.D1_pow_apply

/-! ### Lemma 4.1 -/

/--
info: 'AffineWalk.Walk.digits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.digits

/-! ### Theorem 4.2 -/

/--
info: 'AffineWalk.Walk.explicit_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.explicit_witness

/--
info: 'AffineWalk.Walk.explicit_witness_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.explicit_witness_index

/--
info: 'AffineWalk.Walk.explicit_witness_P_sub_two_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.explicit_witness_P_sub_two_rat

/-! ### Proposition 4.3 -/

/--
info: 'AffineWalk.Walk.prop_czero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.prop_czero

/-! ### Lemma 4.4 -/

/--
info: 'AffineWalk.Walk.gauss_sum_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.gauss_sum_ne_zero

/-! ### Theorem 4.5 -/

/--
info: 'AffineWalk.Walk.minpoly_Pw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.minpoly_Pw

/--
info: 'AffineWalk.Walk.minpoly_P' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.minpoly_P

/-! ### Remark 4.6 -/

/--
info: 'AffineWalk.Walk.rem_gauss' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.rem_gauss

/--
info: 'AffineWalk.Walk.rem_gauss_cos_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.rem_gauss_cos_witness

/-! ### Corollary 5.1 -/

/--
info: 'AffineWalk.Walk.existsUnique_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.existsUnique_stationary

/--
info: 'AffineWalk.Walk.restart_tfae' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.restart_tfae

/--
info: 'AffineWalk.Walk.restartExample_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.restartExample_invariants

/--
info: 'AffineWalk.Examples.restartExample_restart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Examples.restartExample_restart

/-! ### Corollary 5.2 -/

/--
info: 'AffineWalk.Walk.collatz_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.collatz_invariants

/--
info: 'AffineWalk.Walk.collatz_minpoly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.collatz_minpoly

/--
info: 'AffineWalk.Walk.collatz_isDiagonalizable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.collatz_isDiagonalizable

/--
info: 'AffineWalk.Walk.collatz_restart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.collatz_restart

/--
info: 'AffineWalk.Examples.collatz_two_restart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Examples.collatz_two_restart

/--
info: 'AffineWalk.Examples.pi63_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Examples.pi63_sum

/--
info: 'AffineWalk.Examples.pi63_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Examples.pi63_stationary

/--
info: 'AffineWalk.syracLaw_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms syracLaw_two

/--
info: 'AffineWalk.syracLaw_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms syracLaw_three

/--
info: 'AffineWalk.collatz_two_stationary_eq_syracLaw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collatz_two_stationary_eq_syracLaw

/--
info: 'AffineWalk.collatz_three_stationary_eq_syracLaw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collatz_three_stationary_eq_syracLaw

/-! ### Corollary 5.3 -/

/--
info: 'AffineWalk.Walk.wief_kappa' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.wief_kappa

/--
info: 'AffineWalk.Walk.wief_two_le_w_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.wief_two_le_w_iff

/--
info: 'AffineWalk.Walk.wiefWalk_isDiagonalizable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.wiefWalk_isDiagonalizable_iff

/--
info: 'AffineWalk.Walk.forall_wiefWalk_isDiagonalizable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.forall_wiefWalk_isDiagonalizable_iff

/--
info: 'AffineWalk.Walk.not_isDiagonalizable_iff_of_a_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.not_isDiagonalizable_iff_of_a_two

/--
info: 'AffineWalk.wieferich_1093' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wieferich_1093

/--
info: 'AffineWalk.wieferich_3511' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wieferich_3511

/--
info: 'AffineWalk.Walk.wiefWalk_1093' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.wiefWalk_1093

/--
info: 'AffineWalk.Walk.wiefWalk_3511' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.wiefWalk_3511

/-! ### Remark 5.4 -/

/--
info: 'AffineWalk.Walk.index_P_upper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.index_P_upper

/--
info: 'AffineWalk.Examples.collatz_two_upper_F7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Examples.collatz_two_upper_F7

/--
info: 'AffineWalk.Examples.collatz_two_finrank_maxGenEigenspace_F7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Examples.collatz_two_finrank_maxGenEigenspace_F7

/--
info: 'AffineWalk.Examples.collatz_two_finrank_eigenspace_F7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Examples.collatz_two_finrank_eigenspace_F7

/--
info: 'AffineWalk.Walk.isLeast_index_Pw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.isLeast_index_Pw

/--
info: 'AffineWalk.Walk.isLeast_index_Pw_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.isLeast_index_Pw_pos

/--
info: 'AffineWalk.Walk.eigenspace_Pw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.eigenspace_Pw

/--
info: 'AffineWalk.Walk.LTE_of_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.LTE_of_two

/--
info: 'AffineWalk.Walk.jordan_structure_of_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.jordan_structure_of_two

/--
info: 'AffineWalk.Walk.jordan_structure_of_dvd_c' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.jordan_structure_of_dvd_c

/--
info: 'AffineWalk.Walk.index_tfae_of_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.index_tfae_of_two

/--
info: 'AffineWalk.Walk.index_tfae_of_dvd_c' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.index_tfae_of_dvd_c

/--
info: 'AffineWalk.Walk.minpoly_Pw_of_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.minpoly_Pw_of_two

/--
info: 'AffineWalk.Walk.minpoly_Pw_of_dvd_c' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.minpoly_Pw_of_dvd_c

/--
info: 'AffineWalk.Walk.twoExample_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.twoExample_invariants

/--
info: 'AffineWalk.Examples.twoExample_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Examples.twoExample_index

/-! ### Corollary 5.5 -/

/--
info: 'AffineWalk.Walk.jordanIndex_P_exponents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.jordanIndex_P_exponents

/--
info: 'AffineWalk.Walk.jordanIndex_P_one_eq_max' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.jordanIndex_P_one_eq_max

/--
info: 'AffineWalk.Walk.jordanIndex_P_eq_one_of_s_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.jordanIndex_P_eq_one_of_s_le

/--
info: 'AffineWalk.Walk.mu_eq_min' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Walk.mu_eq_min

/-! ### Proposition 6.1 -/

/--
info: 'AffineWalk.Branches.level_drop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Branches.level_drop

/--
info: 'AffineWalk.Branches.annihilate_kStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Branches.annihilate_kStar

/--
info: 'AffineWalk.Branches.annihilate_ring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Branches.annihilate_ring

/--
info: 'AffineWalk.Branches.annihilate_kStar_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Branches.annihilate_kStar_odd

/--
info: 'AffineWalk.Branches.annihilate_ofWalk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Branches.annihilate_ofWalk

/--
info: 'AffineWalk.Branches.annihilate_weak_ring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Branches.annihilate_weak_ring

/--
info: 'AffineWalk.Branches.level_drop_weak_ring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Branches.level_drop_weak_ring

/--
info: 'AffineWalk.Branches.level_drop_weak_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Branches.level_drop_weak_odd

/--
info: 'AffineWalk.Branches.annihilate_weak_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Branches.annihilate_weak_odd

/--
info: 'AffineWalk.Branches.Pm_single_eq_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Branches.Pm_single_eq_card

/-! ### Example 6.2 and the (S)-counterexamples -/

/--
info: 'AffineWalk.Branches.example_genuine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Branches.example_genuine

/--
info: 'AffineWalk.Branches.example_other' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Branches.example_other

/--
info: 'AffineWalk.Branches.counterexamples' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Branches.counterexamples

/--
info: 'AffineWalk.Branches.exGenuine_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Branches.exGenuine_dvd

/--
info: 'AffineWalk.Branches.exOther_no_assignment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Branches.exOther_no_assignment

/-! ### Section 7 (related work) -/

/--
info: 'AffineWalk.matthewsQ_eq_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matthewsQ_eq_card

/--
info: 'AffineWalk.matthewsQ_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matthewsQ_pow

/--
info: 'AffineWalk.collatz_one_halfP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collatz_one_halfP

/--
info: 'AffineWalk.collatz_one_halfP_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collatz_one_halfP_pow

/--
info: 'AffineWalk.matthewsPow_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matthewsPow_two

/--
info: 'AffineWalk.fmrMatrix_pow_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fmrMatrix_pow_self

/--
info: 'AffineWalk.fmrMatrix_annihilate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fmrMatrix_annihilate

/--
info: 'AffineWalk.minpoly_fmrMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms minpoly_fmrMatrix

/--
info: 'AffineWalk.fmrMatrix_pow_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fmrMatrix_pow_of_le

/--
info: 'AffineWalk.tao_congruence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tao_congruence

end AffineWalk
