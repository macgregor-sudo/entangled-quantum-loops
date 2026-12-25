/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Spin.Bound

/-!
# Reversing a link in a zero of an optimal square test

A sign reversal preserves the values of the three determinant differences. For an initial zero of an
optimal test, the remaining contribution after reversal is the rank-eight test on the two product
differences.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Matrix

open Challenge.EntangledLoops QuantumLoops.Core QuantumLoops.Square QuantumLoops.Tools

namespace QuantumLoops.LinkSign

/-- Change the sign of the indicated block and keep the other three blocks. -/
def reverseSquareLink (i : Fin 4) (x : Space 4 2) : Space 4 2 :=
  ofBlocks (fun l => if l = i then -block x l else block x l)

private theorem block_reverse (i l : Fin 4) (x : Space 4 2) :
    block (reverseSquareLink i x) l = if l = i then -block x l else block x l := by
  ext a b
  simp [reverseSquareLink, block, ofBlocks]

private theorem det_reverse (i l : Fin 4) (x : Space 4 2) :
    (block (reverseSquareLink i x) l).det = (block x l).det := by
  rw [block_reverse]
  split_ifs <;> simp [Matrix.det_neg]

private theorem norm_reverse (i : Fin 4) (x : Space 4 2) :
    ‖reverseSquareLink i x‖ = ‖x‖ := by
  have hf (l : Fin 4) : frob (block (reverseSquareLink i x) l) = frob (block x l) := by
    rw [block_reverse]
    split_ifs <;> simp [frob]
  have h := congrArg Real.sqrt (show ‖reverseSquareLink i x‖ ^ 2 = ‖x‖ ^ 2 by
    simp only [norm_sq_eq_frob_blocks, hf])
  simpa using h

/-- The projection onto the three determinant differences does not change under a link reversal. -/
private theorem determinantProjection_reverse (i : Fin 4) (x : Space 4 2) :
    (Pi11 - Pi8) (tpow 2 (reverseSquareLink i x) - tpow 2 x) = 0 := by
  simp only [map_sub, sub_apply]
  rw [Pi11_apply, Pi11_apply, Pi8_apply, Pi8_apply]
  simp only [Fintype.sum_sum_type, (represents_formVec _).2, Fin.sum_univ_two,
    Finset.univ_unique, Finset.sum_singleton]
  simp [forms11, forms10, rho1, rho2, rho0, formNormSq, det_reverse]
  abel

/-- At a zero of an optimal square test, only the rank-eight contribution of the product differences
remains after reversing a link. -/
theorem reverseSquareLink_detectionProbability_eq (E : Op 4 2 2)
    (h8 : Pi8 ≤ E) (h11 : E ≤ Pi11) (x : Space 4 2)
    (hzero : detectionProbability E x = 0) (i : Fin 4) :
    detectionProbability E (reverseSquareLink i x) =
      detectionProbability Pi8 (reverseSquareLink i x) := by
  have h8pos : 0 ≤ Pi8 := isTest_Pi8.1
  have hEx := (apply_tpow_eq_zero_iff (h8pos.trans h8) x).mpr hzero
  have hP8x : Pi8 (tpow 2 x) = 0 := by
    apply (apply_tpow_eq_zero_iff h8pos x).mpr
    exact le_antisymm ((detectionProbability_mono h8 x).trans_eq hzero)
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp h8pos).re_inner_nonneg_right _)
  let w := tpow 2 (reverseSquareLink i x) - tpow 2 x
  have hD : 0 ≤ E - Pi8 := sub_nonneg.mpr h8
  have hDle : E - Pi8 ≤ Pi11 - Pi8 := sub_le_sub_right h11 Pi8
  have hDzero : (E - Pi8) w = 0 := by
    apply apply_eq_zero_of_re_inner_eq_zero hD
    apply le_antisymm (le_trans (re_inner_le_of_le hDle w) ?_)
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hD).re_inner_nonneg_right _)
    rw [show (Pi11 - Pi8) w = 0 from determinantProjection_reverse i x, inner_zero_right]
    rfl
  have hEq : E (tpow 2 (reverseSquareLink i x)) =
      Pi8 (tpow 2 (reverseSquareLink i x)) := by
    simpa [w, hEx, hP8x, sub_eq_zero] using hDzero
  simp only [detectionProbability, hEq]

/-- The third assertion of prop:square-reflection. Reversing a link at a unit zero of an optimal
square test gives detection probability at most 1/8. The order interval between the rank-eight and
rank-eleven projectors classifies optimal square tests. -/
theorem reverseSquareLink_detectionProbability (E : Op 4 2 2)
    (h8 : Pi8 ≤ E) (h11 : E ≤ Pi11) (x : Space 4 2) (hx : ‖x‖ = 1)
    (hzero : detectionProbability E x = 0) (i : Fin 4) :
    detectionProbability E (reverseSquareLink i x) =
      detectionProbability Pi8 (reverseSquareLink i x) ∧
    detectionProbability E (reverseSquareLink i x) ≤ 1 / 8 := by
  have hEqProb := reverseSquareLink_detectionProbability_eq E h8 h11 x hzero i
  refine ⟨hEqProb, ?_⟩
  rw [hEqProb]
  exact (detectionProbability_mono Pi8_le_Pi10 _).trans
    (QuantumLoops.Spin.square_detectionProbability_le _ ((norm_reverse i x).trans hx))

/-- Two equal real diagonal blocks followed by two equal adjugate blocks. -/
def diagonalTuple (s t : ℝ) : Space 4 2 :=
  ofBlocks ![!![(s : ℂ), 0; 0, (t : ℂ)], !![(s : ℂ), 0; 0, (t : ℂ)],
    !![(t : ℂ), 0; 0, (s : ℂ)], !![(t : ℂ), 0; 0, (s : ℂ)]]

/-- From a nonzero real diagonal matrix with entries s and t, form (M,M,adj M,adj M)
and divide by twice the Frobenius norm of M. -/
def diagonalSquareState (s t : ℝ) : Space 4 2 :=
  diagonalTuple (s / (2 * Real.sqrt (s ^ 2 + t ^ 2))) (t / (2 * Real.sqrt (s ^ 2 + t ^ 2)))

private theorem diagonalTuple_norm_sq (s t : ℝ) :
    ‖diagonalTuple s t‖ ^ 2 = 4 * (s ^ 2 + t ^ 2) := by
  rw [norm_sq_eq_frob_blocks]
  simp [diagonalTuple, frob_fin_two, ofBlocks, block, Complex.norm_real]
  ring

private theorem diagonalTuple_zero (s t : ℝ) : detectionProbability Pi11 (diagonalTuple s t) = 0 := by
  have hp : pForm (diagonalTuple s t) = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pForm, diagonalTuple, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        block, ofBlocks]
  have hr : rForm (diagonalTuple s t) = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rForm, diagonalTuple, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        block, ofBlocks]
  rw [detectionProbability_Pi11, hp, hr]
  simp [rho0, rho1, rho2, diagonalTuple, Matrix.det_fin_two, block, ofBlocks, frob, mul_comm]

private theorem diagonalTuple_reverse_detection (s t : ℝ) :
    detectionProbability Pi8 (reverseSquareLink 0 (diagonalTuple s t)) =
      2 * (s ^ 2 + t ^ 2) ^ 2 := by
  let x := reverseSquareLink 0 (diagonalTuple s t)
  have hp : pForm x = !![((-2 * s ^ 2 : ℝ) : ℂ), 0; 0, ((-2 * t ^ 2 : ℝ) : ℂ)] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pForm, x, block_reverse, diagonalTuple, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, block, ofBlocks] <;> ring
  have hr : rForm x = !![((2 * s * t : ℝ) : ℂ), 0; 0, ((2 * s * t : ℝ) : ℂ)] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rForm, x, block_reverse, diagonalTuple, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, block, ofBlocks] <;> ring
  change detectionProbability Pi8 x = _
  rw [detectionProbability_Pi8, hp, hr]
  simp [frob_fin_two, Complex.norm_real]
  ring_nf
  simp
  ring

/-- The nonzero real-diagonal family consists of unit zeros of every optimal square test and
reaches detection probability 1/8 on reversing the first link. -/
theorem diagonalSquareState_sharp (E : Op 4 2 2) (h8 : Pi8 ≤ E) (h11 : E ≤ Pi11)
    (s t : ℝ) (hst : s ≠ 0 ∨ t ≠ 0) :
    ‖diagonalSquareState s t‖ = 1 ∧
      detectionProbability E (diagonalSquareState s t) = 0 ∧
      detectionProbability E (reverseSquareLink 0 (diagonalSquareState s t)) = 1 / 8 := by
  have hpos : 0 < s ^ 2 + t ^ 2 := by
    rcases hst with hs | ht
    · have := sq_pos_of_ne_zero hs
      positivity
    · have := sq_pos_of_ne_zero ht
      positivity
  set a := s / (2 * Real.sqrt (s ^ 2 + t ^ 2))
  set b := t / (2 * Real.sqrt (s ^ 2 + t ^ 2))
  change ‖diagonalTuple a b‖ = 1 ∧
    detectionProbability E (diagonalTuple a b) = 0 ∧
    detectionProbability E (reverseSquareLink 0 (diagonalTuple a b)) = 1 / 8
  have hab : a ^ 2 + b ^ 2 = 1 / 4 := by
    change (s / (2 * Real.sqrt (s ^ 2 + t ^ 2))) ^ 2 +
      (t / (2 * Real.sqrt (s ^ 2 + t ^ 2))) ^ 2 = 1 / 4
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hpos.le, ← add_div]
    field_simp
    norm_num
  have hnorm : ‖diagonalTuple a b‖ = 1 := by
    have h := congrArg Real.sqrt (show ‖diagonalTuple a b‖ ^ 2 = 1 by
      rw [diagonalTuple_norm_sq, hab]
      norm_num)
    simpa using h
  have hzero : detectionProbability E (diagonalTuple a b) = 0 := by
    apply le_antisymm ((detectionProbability_mono h11 _).trans_eq (diagonalTuple_zero a b))
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (isTest_Pi8.1.trans h8)).re_inner_nonneg_right _
  refine ⟨hnorm, hzero, ?_⟩
  rw [reverseSquareLink_detectionProbability_eq E h8 h11 _ hzero 0,
    diagonalTuple_reverse_detection, hab]
  norm_num

end QuantumLoops.LinkSign
