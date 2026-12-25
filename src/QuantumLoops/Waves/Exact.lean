/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Waves.Modes
public import QuantumLoops.Triangle.Q

/-! The product differences and detection probability on the two nonconstant modes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators InnerProductSpace Matrix
open Challenge.EntangledLoops

namespace QuantumLoops.Waves

/-- The product difference at link `j`, with the sign convention of `thm:waves`. -/
def Omega (x : Space 3 3) (j : Fin 3) : Mat3 := -block (qMap x) j

private theorem adjugate_eq (A : Mat3) :
    A.adjugate = A * A - A.trace • A + ((A.trace ^ 2 - (A * A).trace) / 2) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_three, Matrix.trace_fin_three, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

private theorem adjugate_of_trace_zero (A : Mat3) (hA : A.trace = 0) :
    A.adjugate = A * A - nu A • (1 : Mat3) := by
  simp [adjugate_eq, hA, nu, neg_div, sub_eq_add_neg]

private def wave (A B : Mat3) (j : Fin 3) : Mat3 :=
  sqrt3⁻¹ • (phase j 1 • A + phase j 2 • B)

private theorem wave_mul (A B : Mat3) (j k : Fin 3) :
    wave A B j * wave A B k =
      (phase j 1 * phase k 1 / 3) • (A * A) +
      (phase j 1 * phase k 2 / 3) • (A * B) +
      ((phase j 2 * phase k 1 / 3) • (B * A) +
      (phase j 2 * phase k 2 / 3) • (B * B)) := by
  simp only [wave, smul_add, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  have h (a b : ℂ) : sqrt3⁻¹ * b * (sqrt3⁻¹ * a) = a * b / 3 := by
    rw [div_eq_mul_inv, ← sqrt3_inv_mul_inv]
    ring
  simp only [h]
  abel

private theorem omega_sq_mul_self : omega ^ 2 * omega ^ 2 = omega := by
  rw [← pow_two, omega_sq_sq]

private theorem phase_mul_self_one (j : Fin 3) : phase j 1 * phase j 1 = phase j 2 := by
  fin_cases j <;> norm_num [phase, ← pow_two, omega_sq_sq]

private theorem phase_mul_self_two (j : Fin 3) : phase j 2 * phase j 2 = phase j 1 := by
  fin_cases j <;> norm_num [phase, ← pow_two, omega_sq_sq]

private theorem phase_mul_mixed (j : Fin 3) : phase j 1 * phase j 2 = 1 := by
  fin_cases j <;> norm_num [phase]

private theorem phase_mul_next_one (j : Fin 3) :
    phase (j + 1) 1 * phase (j + 2) 1 = phase j 2 := by
  fin_cases j
  · change omega * omega ^ 2 = 1; simp
  · change omega ^ 2 * 1 = omega ^ 2; simp
  · change 1 * omega = omega; simp

private theorem phase_mul_next_two (j : Fin 3) :
    phase (j + 1) 2 * phase (j + 2) 2 = phase j 1 := by
  fin_cases j
  · change omega ^ 2 * omega = 1; simp
  · change omega * 1 = omega; simp
  · change 1 * omega ^ 2 = omega ^ 2; simp

private theorem phase_mul_next_mixed (j : Fin 3) :
    phase (j + 1) 1 * phase (j + 2) 2 = omega ^ 2 := by
  fin_cases j
  · change omega * omega = omega ^ 2; rw [pow_two]
  · change omega ^ 2 * 1 = omega ^ 2; simp
  · change 1 * omega ^ 2 = omega ^ 2; simp

private theorem phase_mul_next_mixed' (j : Fin 3) :
    phase (j + 1) 2 * phase (j + 2) 1 = omega := by
  fin_cases j
  · change omega ^ 2 * omega ^ 2 = omega; exact omega_sq_mul_self
  · change omega * 1 = omega; simp
  · change 1 * omega = omega; simp

private theorem wave_mul_sub (A B : Mat3) (j : Fin 3) :
    wave A B (j + 1) * wave A B (j + 2) - wave A B j * wave A B j =
      ((omega ^ 2 - 1) / 3) • (A * B) + ((omega - 1) / 3) • (B * A) := by
  rw [wave_mul, wave_mul, phase_mul_next_one, phase_mul_next_two, phase_mul_next_mixed,
    phase_mul_next_mixed', phase_mul_self_one, phase_mul_self_two, phase_mul_mixed,
    mul_comm (phase j 2) (phase j 1), phase_mul_mixed, sub_div, sub_div, sub_smul, sub_smul]
  abel

private theorem wave_nu (A B : Mat3) (j : Fin 3) :
    nu (wave A B j) = (phase j 2 * nu A + phase j 1 * nu B + (A * B).trace) / 3 := by
  rw [nu, wave_mul, phase_mul_self_one, phase_mul_self_two, phase_mul_mixed,
    mul_comm (phase j 2) (phase j 1), phase_mul_mixed]
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm B A, nu]
  ring

theorem omega_on_tangent (x : Space 3 3) (hx : Tangent x) (j : Fin 3) :
    Omega x j = (-sqrt3⁻¹) • okubo (U x 1) (U x 2) +
      ((phase j 2 * nu (U x 1) + phase j 1 * nu (U x 2)) / 3) • (1 : Mat3) := by
  let A := U x 1
  let B := U x 2
  have hblock (j : Fin 3) : block x j = wave A B j := block_tangent x hx j
  rw [Omega, Triangle.block_qMap, adjugate_of_trace_zero _ (hx.2 j)]
  simp only [hblock]
  rw [neg_sub]
  calc
    _ = (wave A B (j + 1) * wave A B (j + 2) - wave A B j * wave A B j) +
        nu (wave A B j) • (1 : Mat3) := by abel
    _ = _ := by
      change _ = (-sqrt3⁻¹) • okubo A B +
        ((phase j 2 * nu A + phase j 1 * nu B) / 3) • (1 : Mat3)
      rw [wave_mul_sub, wave_nu, okubo, smul_add, smul_smul, smul_smul]
      have h (z : ℂ) : -sqrt3⁻¹ * ((1 - z) / sqrt3) = (z - 1) / 3 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← sqrt3_inv_mul_inv]
        ring
      rw [h, h, traceless, traceless, smul_sub, smul_sub, smul_smul, smul_smul,
        Matrix.trace_mul_comm B A]
      rw [add_div, add_smul]
      have he :
          ((omega ^ 2 - 1) / 3) * ((A * B).trace / 3) +
          ((omega - 1) / 3) * ((A * B).trace / 3) = -((A * B).trace / 3) := by
        linear_combination ((A * B).trace / 9) * omega_sq_add_omega_add_one
      have hm :
          ((A * B).trace / 3) • (1 : Mat3) =
            -(((omega ^ 2 - 1) / 3) * ((A * B).trace / 3)) • (1 : Mat3) -
            (((omega - 1) / 3) * ((A * B).trace / 3)) • (1 : Mat3) := by
        rw [neg_smul, sub_eq_add_neg, ← neg_add, ← add_smul, he, neg_smul, neg_neg]
      rw [hm]
      simp only [neg_smul, sub_eq_add_neg]
      abel

private theorem omega_eq_ofModes (x : Space 3 3) (hx : Tangent x) :
    -qMap x = ofModes ![-okubo (U x 1) (U x 2),
      (nu (U x 2) / sqrt3) • (1 : Mat3), (nu (U x 1) / sqrt3) • 1] := by
  apply Core.ext_block
  intro j
  rw [Core.block_neg]
  change Omega x j = _
  rw [omega_on_tangent x hx, block_ofModes, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ,
    phase_zero_right, one_smul, smul_add, smul_smul]
  have hc (a b : ℂ) : sqrt3⁻¹ * (a * (b / sqrt3)) = a * b / 3 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← sqrt3_inv_mul_inv]
    ring
  rw [hc, hc, add_div, add_smul]
  simp only [smul_neg, neg_smul]
  abel

private theorem frob_scalar (a : ℂ) :
    frob ((a / sqrt3) • (1 : Mat3)) ((a / sqrt3) • (1 : Mat3)) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [frob_smul_smul, frob_one_left, trace_one, star_div₀, star_sqrt3,
    div_mul_div_comm, ← pow_two, sqrt3_sq, Complex.star_def, Complex.conj_mul']
  push_cast
  ring

theorem rDet_on_tangent (x : Space 3 3) (hx : Tangent x) :
    rDet x = (2 / 5) * (frobSq (okubo (U x 1) (U x 2)) +
      ‖nu (U x 1)‖ ^ 2 + ‖nu (U x 2)‖ ^ 2) := by
  rw [Triangle.rDet_eq]
  congr 1
  have hnorm : (((‖qMap x‖ ^ 2 : ℝ) : ℂ)) = ⟪-qMap x, -qMap x⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, norm_neg]
    push_cast; rfl
  rw [omega_eq_ofModes x hx, inner_ofModes, Fin.sum_univ_three] at hnorm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at hnorm
  have hn (A : Mat3) : frob (-A) (-A) = frob A A := by
    simp [frob]
  rw [hn, frob_frobSq, frob_scalar, frob_scalar, add_right_comm] at hnorm
  exact_mod_cast hnorm

end QuantumLoops.Waves
