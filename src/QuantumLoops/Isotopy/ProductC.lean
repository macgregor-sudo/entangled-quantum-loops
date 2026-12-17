/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Isotopy.Coordinates

/-! The two Okubo multiplications by the chosen idempotent in complex coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Challenge.EntangledLoops
open QuantumLoops.Waves QuantumLoops.Square
open scoped Matrix ComplexConjugate

namespace QuantumLoops.Isotopy

/-- The compact real Okubo idempotent `diag(-1,-1,2)/√3`. -/
def h : Mat3 := matrixOf ![1, 0, 0, 0, 0, 0, 0, 0]

/-- The first input is translated by right Okubo multiplication by `h`. -/
def rightInputC (A : Mat3) : OctC := outputC (okubo A h)

/-- The second input is translated by left Okubo multiplication by `h`. -/
def leftInputC (A : Mat3) : OctC := outputC (okubo h A)

/-- The two translations negate three coordinates and rotate each of the last two
coordinate planes through opposite angles. -/
def twist (s : ℂ) (a : Coords) : Coords :=
  ![a 0, -a 1, -a 2, -a 3, (a 4 + s * a 5) / 2, (a 5 - s * a 4) / 2,
    (a 6 + s * a 7) / 2, (a 7 - s * a 6) / 2]

private theorem sqrt3_fourth : sqrt3 ^ 4 = 9 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Waves.sqrt3_sq]
  norm_num

private theorem I_cube : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq, neg_one_mul]

private theorem I_fourth : Complex.I ^ 4 = 1 := by
  rw [pow_succ, I_cube, neg_mul, ← pow_two, Complex.I_sq, neg_neg]

private theorem I_fifth : Complex.I ^ 5 = Complex.I := by
  rw [pow_succ, I_fourth, one_mul]

theorem coords_okubo_right_h (a : Coords) :
    coords (okubo (matrixOf a) h) = twist sqrt3 a := by
  funext k
  fin_cases k <;> simp [h, coords, twist, okubo_eq_coeff, traceless, matrixOf, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;> simp (config := { failIfUnchanged := false }) only
      [Waves.sqrt3_sq, sqrt3_fourth, Complex.I_sq] <;> ring

theorem coords_okubo_left_h (a : Coords) :
    coords (okubo h (matrixOf a)) = twist (-sqrt3) a := by
  funext k
  fin_cases k <;> simp [h, coords, twist, okubo_eq_coeff, traceless, matrixOf, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;> simp (config := { failIfUnchanged := false }) only
      [Waves.sqrt3_sq, sqrt3_fourth, Complex.I_sq] <;> ring

theorem rightInputC_matrixOf (a : Coords) :
    rightInputC (matrixOf a) = octOf (twist sqrt3 a) := by
  simp [rightInputC, outputC, coords_okubo_right_h]

theorem leftInputC_matrixOf (a : Coords) :
    leftInputC (matrixOf a) = octOf (twist (-sqrt3) a) := by
  simp [leftInputC, outputC, coords_okubo_left_h]

theorem twist_inv (s : ℂ) (hs : s ^ 2 = 3) (a : Coords) : twist (-s) (twist s a) = a := by
  funext k
  fin_cases k <;> simp [twist] <;> ring_nf <;> rw [hs] <;> ring

private theorem outputC_okubo_matrixOf (a b : Coords) :
    outputC (okubo (matrixOf a) (matrixOf b)) =
      octCMul (octOf (twist sqrt3 a)) (octOf (twist (-sqrt3) b)) := by
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [outputC, octOf, quatMatrix, coords, twist, okubo_eq_coeff, traceless, matrixOf,
      octCMul, Matrix.adjugate_fin_two, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_three] <;>
    ring_nf <;> simp (config := { failIfUnchanged := false }) only
      [Waves.sqrt3_sq, sqrt3_fourth, Complex.I_sq, I_cube, I_fourth, I_fifth] <;> ring

theorem outputC_okubo (A B : Mat3) (hA : A.trace = 0) (hB : B.trace = 0) :
    outputC (okubo A B) = octCMul (rightInputC A) (leftInputC B) := by
  rw [← matrixOf_coords A hA, ← matrixOf_coords B hB,
    rightInputC_matrixOf, leftInputC_matrixOf, outputC_okubo_matrixOf]

theorem frob_outputC (A : Mat3) (hA : A.trace = 0) :
    frob (outputC A).1 + frob (outputC A).2 = frob A := by
  rw [← matrixOf_coords A hA]
  simp [outputC, coords_matrixOf, frob_octOf, frob_matrixOf]

private theorem twist_frob (r : ℝ) (hr : r ^ 2 = 3) (a : Coords) :
    (∑ k, ‖twist (r : ℂ) a k‖ ^ 2) = ∑ k, ‖a k‖ ^ 2 := by
  simp [twist, Fin.sum_univ_eight, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im]
  ring_nf
  rw [hr]
  ring

theorem frob_rightInputC (A : Mat3) (hA : A.trace = 0) :
    frob (rightInputC A).1 + frob (rightInputC A).2 = frob A := by
  rw [← matrixOf_coords A hA, rightInputC_matrixOf, frob_octOf, frob_matrixOf]
  rw [Waves.sqrt3, twist_frob _ (Real.sq_sqrt (by norm_num))]

theorem frob_leftInputC (A : Mat3) (hA : A.trace = 0) :
    frob (leftInputC A).1 + frob (leftInputC A).2 = frob A := by
  rw [← matrixOf_coords A hA, leftInputC_matrixOf, frob_octOf, frob_matrixOf]
  rw [Waves.sqrt3, ← Complex.ofReal_neg, twist_frob]
  rw [neg_sq, Real.sq_sqrt (by norm_num)]

private theorem twist_sum_sq (s : ℂ) (hs : s ^ 2 = 3) (a : Coords) :
    (∑ k, twist s a k ^ 2) = ∑ k, a k ^ 2 := by
  simp [twist, Fin.sum_univ_eight]
  ring_nf
  rw [hs]
  ring

theorem octCNorm_outputC (A : Mat3) (hA : A.trace = 0) : octCNorm (outputC A) = nu A := by
  rw [← matrixOf_coords A hA]
  simp [outputC, coords_matrixOf, octCNorm_octOf, nu_matrixOf]

theorem octCNorm_rightInputC (A : Mat3) (hA : A.trace = 0) :
    octCNorm (rightInputC A) = nu A := by
  rw [← matrixOf_coords A hA, rightInputC_matrixOf, octCNorm_octOf, nu_matrixOf,
    twist_sum_sq _ Waves.sqrt3_sq]

theorem octCNorm_leftInputC (A : Mat3) (hA : A.trace = 0) :
    octCNorm (leftInputC A) = nu A := by
  rw [← matrixOf_coords A hA, leftInputC_matrixOf, octCNorm_octOf, nu_matrixOf,
    twist_sum_sq _ (by rw [neg_sq, Waves.sqrt3_sq])]

end QuantumLoops.Isotopy
