/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Cubic.Trace
public import QuantumLoops.Waves.Modes

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
open Challenge.EntangledLoops

namespace QuantumLoops.Cubic

open QuantumLoops.Waves

/-- The cube-root average keeps the pure-mode and three-distinct-mode traces. -/
private theorem fourier_expansion (A B C : Mat3) :
    (A + B + C).det + (A + omega • B + omega ^ 2 • C).det +
      (A + omega ^ 2 • B + omega • C).det -
      ((A + B + C) * (A + omega • B + omega ^ 2 • C) *
        (A + omega ^ 2 • B + omega • C)).trace =
    (A.trace ^ 3 - 3 * A.trace * (A * A).trace +
      (B.trace ^ 3 - 3 * B.trace * (B * B).trace) +
      (C.trace ^ 3 - 3 * C.trace * (C * C).trace)) / 2 +
      3 * (A.trace * B.trace * C.trace - A.trace * (B * C).trace -
        B.trace * (A * C).trace - C.trace * (A * B).trace +
        (1 - omega ^ 2) * (A * B * C).trace + (1 - omega) * (A * C * B).trace) := by
  have hd (M : Mat3) : M.det =
      (M.trace ^ 3 - 3 * M.trace * (M * M).trace + 2 * (M * M * M).trace) / 6 := by
    linear_combination (1 / 6 : ℂ) * six_det M
  have hω : omega ^ 2 = -omega - 1 := by
    linear_combination omega_sq_add_omega_add_one
  simp only [hd, hω, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  simp only [Matrix.trace_mul_comm B A, Matrix.trace_mul_comm C A, Matrix.trace_mul_comm C B,
    Matrix.trace_mul_cycle B A A, Matrix.trace_mul_cycle A B A,
    Matrix.trace_mul_cycle C A A, Matrix.trace_mul_cycle A C A,
    Matrix.trace_mul_cycle A B B, Matrix.trace_mul_cycle B A B,
    Matrix.trace_mul_cycle C B B, Matrix.trace_mul_cycle B C B,
    Matrix.trace_mul_cycle A C C, Matrix.trace_mul_cycle C A C,
    Matrix.trace_mul_cycle B C C, Matrix.trace_mul_cycle C B C,
    Matrix.trace_mul_cycle B C A, Matrix.trace_mul_cycle C A B,
    Matrix.trace_mul_cycle C B A, Matrix.trace_mul_cycle B A C]
  ring_nf
  simp only [hω]
  ring

private theorem fourier_expansion_split (a b c : ℂ) (A B C : Mat3)
    (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0) :
    let X := A + a • 1
    let Y := B + b • 1
    let Z := C + c • 1
    (X + Y + Z).det + (X + omega • Y + omega ^ 2 • Z).det +
      (X + omega ^ 2 • Y + omega • Z).det -
      ((X + Y + Z) * (X + omega • Y + omega ^ 2 • Z) *
        (X + omega ^ 2 • Y + omega • Z)).trace =
    27 * a * b * c - 9 * (a * nu A + b * nu B + c * nu C) +
      3 * ((1 - omega ^ 2) * (A * B * C).trace + (1 - omega) * (A * C * B).trace) := by
  dsimp only
  rw [fourier_expansion]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
    mul_one, Matrix.trace_add, Matrix.trace_smul, Waves.trace_one, smul_eq_mul, ha, hb, hc, Matrix.trace_mul_comm C B, nu]
  ring_nf
  have hω : omega ^ 2 = -omega - 1 := by
    linear_combination omega_sq_add_omega_add_one
  simp only [hω]
  ring

private theorem block_zero (M : Fin 3 → Mat3) :
    block (ofModes M) 0 = sqrt3⁻¹ • (M 0 + M 1 + M 2) := by
  simp [block_ofModes, Fin.sum_univ_three, phase]

private theorem block_one (M : Fin 3 → Mat3) :
    block (ofModes M) 1 = sqrt3⁻¹ • (M 0 + omega • M 1 + omega ^ 2 • M 2) := by
  simp [block_ofModes, Fin.sum_univ_three, phase]

private theorem block_two (M : Fin 3 → Mat3) :
    block (ofModes M) 2 = sqrt3⁻¹ • (M 0 + omega ^ 2 • M 1 + omega • M 2) := by
  simp [block_ofModes, Fin.sum_univ_three, phase]

theorem trace_mul_traceless (A B : Mat3) (hA : A.trace = 0) :
    (A * traceless B).trace = (A * B).trace := by
  simp [traceless, mul_sub, Matrix.trace_sub, hA]

/-- `thm:determinant`, the cubic in the scalar and traceless mode coordinates. -/
theorem Ncubic_fourier (x : Space 3 3) :
    Ncubic x = alpha x 0 * alpha x 1 * alpha x 2 - ∑ s : Fin 3, alpha x s * nu (U x s) +
      (U x 0 * okubo (U x 1) (U x 2)).trace := by
  conv_lhs => rw [← ofModes_mode x]
  simp only [Ncubic, block_zero, block_one, block_two, Matrix.det_smul,
    Fintype.card_fin, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, Fin.sum_univ_three]
  rw [show sqrt3⁻¹ * (sqrt3⁻¹ * sqrt3⁻¹) = sqrt3⁻¹ ^ 3 by ring,
    ← mul_add, ← mul_add, ← mul_sub]
  simp only [mode_eq_split]
  rw [add_comm ((alpha x 0 / sqrt3) • (1 : Mat3)) (U x 0),
    add_comm ((alpha x 1 / sqrt3) • (1 : Mat3)) (U x 1),
    add_comm ((alpha x 2 / sqrt3) • (1 : Mat3)) (U x 2),
    fourier_expansion_split _ _ _ _ _ _ (by simp [U]) (by simp [U]) (by simp [U])]
  simp only [okubo, mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    trace_mul_traceless (U x 0) _ (by simp [U]), ← Matrix.mul_assoc]
  have hcube : sqrt3 ^ 3 = 3 * sqrt3 := by rw [pow_succ, sqrt3_sq]
  rw [inv_pow, hcube]
  field_simp [sqrt3_ne_zero]
  ring_nf
  have hfour : sqrt3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sqrt3_sq]
    norm_num
  simp only [sqrt3_sq, hfour]
  ring

end QuantumLoops.Cubic
