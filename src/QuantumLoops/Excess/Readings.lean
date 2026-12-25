/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Excess.Weighted
public import QuantumLoops.Measure.Symmetry

/-! The triangle's detection probabilities at `p`, `e`, `y` and the reversal of `p`. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Excess

open Challenge.EntangledLoops Measure
open Core (block_ofBlocks block_smul block_add block_sub block_neg inner_eq_sum_trace ext_block)

theorem p_eq_reference : p = refState (fun _ => 1) := by
  rw [Triangle.refState_eq_signed]
  apply ext_block
  intro j
  simp [p, Triangle.link_eq]

theorem pReverse_eq_reversal : pReverse = revState 0 (fun _ => 1) := by
  rw [Triangle.revState_eq_signed]
  apply ext_block
  intro j
  fin_cases j <;> norm_num [pReverse, Triangle.link_eq]

theorem qMap_p : qMap p = 0 := by rw [p_eq_reference, Triangle.qMap_refState]

theorem rDet_p : rDet p = 0 := by rw [p_eq_reference, Triangle.rDet_refState]

theorem rDet_pReverse : rDet pReverse = 16 / 135 := by
  rw [pReverse_eq_reversal, Triangle.rDet_revState]

private theorem sqrt_inv_sq (n : ℝ) (hn : 0 < n) :
    ((Real.sqrt n : ℂ)⁻¹) ^ 2 = (n : ℂ)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hn.le]

private theorem qMap_y : qMap y =
    ofBlocks ![(-1 / 6 : ℂ) • 1, (1 / 6 : ℂ) • 1, (1 / 6 : ℂ) • 1] := by
  have h6 : ((Real.sqrt 6 : ℂ)⁻¹) ^ 2 = 1 / 6 := by
    simpa only [one_div, Complex.ofReal_ofNat] using sqrt_inv_sq 6 (by norm_num)
  have h6' : (Real.sqrt 6 : ℂ)⁻¹ * (Real.sqrt 6 : ℂ)⁻¹ = 1 / 6 := by rwa [← pow_two]
  apply ext_block
  intro j
  rw [Triangle.block_qMap]
  fin_cases j <;>
    simp [y, Matrix.adjugate_smul, smul_smul, h6, h6', ← neg_smul, one_div] ; norm_num [div_eq_mul_inv]

theorem rDet_y : rDet y = 1 / 10 := by
  rw [Triangle.rDet_eq, qMap_y, Triangle.norm_sq_eq_sum_blocks]
  norm_num [Fin.sum_univ_three, Matrix.one_apply]

theorem inner_e_y : ⟪e, y⟫_ℂ = 0 := by
  rw [inner_eq_sum_trace]
  simp [e0, Challenge.EntangledLoops.one, y, Fin.sum_univ_three]

theorem norm_y : ‖y‖ = 1 := by
  have h6 : ‖(Real.sqrt 6 : ℂ)⁻¹‖ ^ 2 = 1 / 6 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq : ‖y‖ ^ 2 = 1 := by
    rw [Triangle.norm_sq_eq_sum_blocks]
    norm_num [y, Fin.sum_univ_three, Matrix.one_apply, h6]
  nlinarith [norm_nonneg y]

private theorem weighted_sqrt_coefficients :
    ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = 1 / 3 ∧
      (Real.sqrt 2 : ℂ) * (Real.sqrt 6 : ℂ)⁻¹ = (Real.sqrt 3 : ℂ)⁻¹ := by
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  constructor
  · simpa only [one_div, Complex.ofReal_ofNat] using sqrt_inv_sq 3 (by norm_num)
  · rw [h6, Complex.ofReal_mul, mul_inv_rev, ← mul_assoc, mul_comm (Real.sqrt 2 : ℂ),
      mul_assoc, mul_inv_cancel₀ h2, mul_one]

/-- The four detection probabilities and the two superpositions (lem:readings). -/
theorem readings :
    rDet p = 0 ∧ rDet e = 2 / 15 ∧ rDet y = 1 / 10 ∧ rDet pReverse = 16 / 135 ∧
    p = (Real.sqrt 3 : ℂ)⁻¹ • (e + (Real.sqrt 2 : ℂ) • y) ∧
    -pReverse = (Real.sqrt 3 : ℂ)⁻¹ • (e - (Real.sqrt 2 : ℂ) • y) := by
  obtain ⟨h3, h23⟩ := weighted_sqrt_coefficients
  have h3' : (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ = 1 / 3 := by rwa [← pow_two]
  refine ⟨rDet_p, rDet_e0, rDet_y, rDet_pReverse, ?_, ?_⟩
  · apply ext_block
    intro j
    simp only [block_smul, block_add]
    fin_cases j <;> simp [p, e0, Challenge.EntangledLoops.one, y, smul_smul, h23, h3']
  · apply ext_block
    intro j
    simp only [block_neg, block_smul, block_sub]
    fin_cases j <;> norm_num [pReverse, e0, Challenge.EntangledLoops.one, y, smul_sub, smul_smul, h23, h3',
      ← neg_smul]

end QuantumLoops.Excess
