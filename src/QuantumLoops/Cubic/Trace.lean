/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

@[expose] public section
open scoped Matrix

namespace QuantumLoops.Cubic

/-- The coefficient of degree two in the polarization of the fourth trace power
on traceless `3 × 3` matrices. -/
theorem trace_mixed_fourth (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.trace = 0) (hB : B.trace = 0) :
    (A * B * (A * B)).trace + 2 * (A * A * (B * B)).trace - (A * B).trace ^ 2 =
      (A * A).trace * (B * B).trace / 2 := by
  simp only [Matrix.trace_fin_three] at hA hB
  have ha : A 2 2 = -(A 0 0 + A 1 1) := eq_neg_of_add_eq_zero_right hA
  have hb : B 2 2 = -(B 0 0 + B 1 1) := eq_neg_of_add_eq_zero_right hB
  simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, ha, hb]
  ring

/-- Newton's third trace identity on `3 × 3` matrices. -/
theorem six_det (A : Matrix (Fin 3) (Fin 3) ℂ) :
    6 * A.det = A.trace ^ 3 - 3 * A.trace * (A * A).trace + 2 * (A * A * A).trace := by
  simp only [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  ring

end QuantumLoops.Cubic
