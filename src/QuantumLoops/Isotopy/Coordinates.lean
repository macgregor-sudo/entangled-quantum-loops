/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Waves.Operations
public import QuantumLoops.Square.Composition

/-! Coordinates for the traceless real form and its complexification.

The first basis vector is the Okubo idempotent `diag(-1,-1,2)/√3`. The next three
form the imaginary quaternion basis. The last four are obtained by multiplying the
first four on the right by the second Cayley–Dickson generator in the unital
isotope, the product made unital by means of that idempotent.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Challenge.EntangledLoops
open QuantumLoops.Waves QuantumLoops.Square
open scoped Matrix ComplexConjugate

namespace QuantumLoops.Isotopy

abbrev Coords := Fin 8 → ℂ

/-- Coordinates of the traceless part of a matrix in the Hermitian basis. -/
def coords (A : Mat3) : Coords :=
  ![sqrt3 * A 2 2 / 2, (A 0 0 - A 1 1) / 2,
    (A 0 1 + A 1 0) / 2, -Complex.I * (A 0 1 - A 1 0) / 2,
    (A 0 2 + A 2 0) / 2, Complex.I * (A 0 2 - A 2 0) / 2,
    Complex.I * (A 1 2 - A 2 1) / 2, -(A 1 2 + A 2 1) / 2]

/-- The Hermitian basis, with coefficients extended to the complex numbers. -/
def matrixOf (a : Coords) : Mat3 :=
  !![-sqrt3 / 3 * a 0 + a 1, a 2 + Complex.I * a 3, a 4 - Complex.I * a 5;
      a 2 - Complex.I * a 3, -sqrt3 / 3 * a 0 - a 1, -a 7 - Complex.I * a 6;
      a 4 + Complex.I * a 5, -a 7 + Complex.I * a 6, 2 * sqrt3 / 3 * a 0]

/-- One complexified quaternion in the square's matrix convention. -/
def quatMatrix (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a + Complex.I * b, c + Complex.I * d;
    -c + Complex.I * d, a - Complex.I * b]

/-- The same coefficients written in the square's basis of the complexified octonions. -/
def octOf (a : Coords) : OctC :=
  (quatMatrix (a 0) (a 1) (a 2) (a 3), quatMatrix (a 4) (a 5) (a 6) (a 7))

private def octCoords (u : OctC) : Coords :=
  ![(u.1 0 0 + u.1 1 1) / 2, -Complex.I * (u.1 0 0 - u.1 1 1) / 2,
    (u.1 0 1 - u.1 1 0) / 2, -Complex.I * (u.1 0 1 + u.1 1 0) / 2,
    (u.2 0 0 + u.2 1 1) / 2, -Complex.I * (u.2 0 0 - u.2 1 1) / 2,
    (u.2 0 1 - u.2 1 0) / 2, -Complex.I * (u.2 0 1 + u.2 1 0) / 2]

/-- The output factor of the isotopy, extended complex linearly. -/
def outputC (A : Mat3) : OctC := octOf (coords A)

theorem matrixOf_trace (a : Coords) : (matrixOf a).trace = 0 := by
  simp [matrixOf, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  ring

theorem coords_matrixOf (a : Coords) : coords (matrixOf a) = a := by
  funext k
  fin_cases k <;> simp [coords, matrixOf] <;>
    ring_nf <;> simp only [Waves.sqrt3_sq, Complex.I_sq] <;> ring

theorem matrixOf_coords (A : Mat3) (hA : A.trace = 0) : matrixOf (coords A) = A := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at hA
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixOf, coords] <;>
    ring_nf <;> simp only [Waves.sqrt3_sq, Complex.I_sq]
  all_goals first | (ring; done) | linear_combination (-1 / 2 : ℂ) * hA

private theorem octCoords_octOf (a : Coords) : octCoords (octOf a) = a := by
  funext k
  fin_cases k <;> simp [octCoords, octOf, quatMatrix] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

private theorem octOf_octCoords (u : OctC) : octOf (octCoords u) = u := by
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [octCoords, octOf, quatMatrix] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem octOf_injective : Function.Injective octOf :=
  (show Function.LeftInverse octCoords octOf from octCoords_octOf).injective

theorem octOf_surjective : Function.Surjective octOf :=
  (show Function.RightInverse octCoords octOf from octOf_octCoords).surjective

theorem outputC_injOn : Set.InjOn outputC {A : Mat3 | A.trace = 0} := by
  intro A hA B hB h
  rw [← matrixOf_coords A hA, ← matrixOf_coords B hB, octOf_injective h]

theorem outputC_onto : ∀ u, ∃ A : Mat3, A.trace = 0 ∧ outputC A = u := by
  intro u
  obtain ⟨a, rfl⟩ := octOf_surjective u
  exact ⟨matrixOf a, matrixOf_trace a, by simp [outputC, coords_matrixOf]⟩

/-- The squared Frobenius length is twice the octonion norm
on the compact real form. This equality also holds for all complex coefficients. -/
theorem frob_octOf (a : Coords) :
    frob (octOf a).1 + frob (octOf a).2 = 2 * ∑ k, ‖a k‖ ^ 2 := by
  simp [frob, octOf, quatMatrix, Fin.sum_univ_two, Fin.sum_univ_eight, Complex.sq_norm,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem frob_matrixOf (a : Coords) : frob (matrixOf a) = 2 * ∑ k, ‖a k‖ ^ 2 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [frob, matrixOf, Fin.sum_univ_three, Fin.sum_univ_eight, Complex.sq_norm,
    Complex.normSq_apply, Waves.sqrt3, Complex.mul_re, Complex.mul_im]
  ring_nf
  rw [h]
  ring

theorem nu_matrixOf (a : Coords) : nu (matrixOf a) = ∑ k, a k ^ 2 := by
  simp [nu, Matrix.trace, Matrix.diag, Matrix.mul_apply, matrixOf, Fin.sum_univ_three,
    Fin.sum_univ_eight]
  ring_nf
  rw [Waves.sqrt3_sq, Complex.I_sq]
  ring

theorem octCNorm_octOf (a : Coords) : octCNorm (octOf a) = ∑ k, a k ^ 2 := by
  simp [octCNorm, octOf, quatMatrix, Matrix.det_fin_two, Fin.sum_univ_eight]
  ring_nf
  rw [Complex.I_sq]
  ring

end QuantumLoops.Isotopy
