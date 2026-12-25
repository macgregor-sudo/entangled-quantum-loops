/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Waves.Operations
public import QuantumLoops.Cubic.Trace

@[expose] public section
noncomputable section
open scoped Matrix

namespace QuantumLoops.Cubic

open QuantumLoops.Waves

private theorem trace_traceless_mul (A B : Mat3) :
    (traceless A * traceless B).trace = (A * B).trace - A.trace * B.trace / 3 := by
  simp only [traceless, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    Matrix.trace_sub, Matrix.trace_smul, Waves.trace_one, smul_eq_mul, smul_smul]
  ring

private theorem trace_ABBA (A B : Mat3) :
    (A * B * (B * A)).trace = (A * A * (B * B)).trace := by
  calc
    (A * B * (B * A)).trace = (A * (B * B) * A).trace := by simp only [Matrix.mul_assoc]
    _ = _ := Matrix.trace_mul_cycle _ _ _

private theorem trace_BABA (A B : Mat3) :
    (B * A * (B * A)).trace = (A * B * (A * B)).trace := by
  calc
    (B * A * (B * A)).trace = (B * (A * B) * A).trace := by simp only [Matrix.mul_assoc]
    _ = _ := Matrix.trace_mul_cycle _ _ _

/-- `lem:norm`: the quadratic form `ν` on traceless three-by-three matrices is
multiplicative for Okubo's product. -/
theorem nu_okubo (A B : Mat3) (hA : A.trace = 0) (hB : B.trace = 0) :
    nu (okubo A B) = nu A * nu B := by
  let a := (sqrt3 + Complex.I) / 2
  let b := (sqrt3 - Complex.I) / 2
  have hab : a * b = 1 := by
    dsimp [a, b]
    linear_combination (1 / 4 : ℂ) * sqrt3_sq - (1 / 4 : ℂ) * Complex.I_sq
  have hsum : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    linear_combination (1 / 2 : ℂ) * sqrt3_sq + (1 / 2 : ℂ) * Complex.I_sq
  have hAA := trace_mixed_fourth A B hA hB
  rw [nu, okubo_eq_coeff]
  change ((a • traceless (A * B) + b • traceless (B * A)) * _).trace / 2 = _
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, trace_traceless_mul,
    Matrix.trace_mul_comm B A, Matrix.trace_mul_comm (B * A) (A * B), trace_BABA, trace_ABBA]
  unfold nu
  linear_combination (1 / 2 : ℂ) * hAA +
    (((A * B * (A * B)).trace - (A * B).trace ^ 2 / 3) / 2) * hsum +
    ((A * A * (B * B)).trace - (A * B).trace ^ 2 / 3) * hab

end QuantumLoops.Cubic
