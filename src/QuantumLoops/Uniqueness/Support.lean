/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.Structure

/-! The support of the polarized product differences on matrix units. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Challenge.EntangledLoops QuantumLoops.Measure
open scoped BigOperators Matrix

namespace QuantumLoops.Uniqueness

abbrev Index := Idx 3 3

def e (i : Index) : Space 3 3 := EuclideanSpace.single i 1

theorem e_apply (i j : Index) : e i j = if j = i then 1 else 0 := by
  simp [e, PiLp.single_apply, eq_comm]

def twoPolar (x y : Space 3 3) : Space 3 3 := (2 : ℂ) • qPolar x y

theorem twoPolar_comm (x y : Space 3 3) : twoPolar x y = twoPolar y x := by
  rw [twoPolar, qPolar_comm, ← twoPolar]

theorem block_e (l m i j : Fin 3) :
    block (e (l,i,j)) m = if m = l then Matrix.single i j 1 else 0 := by
  ext p q
  by_cases h : m = l
  · subst m
    simp [block, e_apply, Matrix.single_apply, eq_comm]
  · simp [block, e_apply, h]

private theorem adjPol_zero_right (A : Matrix (Fin 3) (Fin 3) ℂ) : adjPol A 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjPol, Matrix.adjugate_fin_three]

private theorem adjPol_zero_left (A : Matrix (Fin 3) (Fin 3) ℂ) : adjPol 0 A = 0 := by
  rw [adjPol_comm, adjPol_zero_right]

theorem adjPol_same_row (r c d : Fin 3) :
    adjPol (Matrix.single r c 1) (Matrix.single r d 1) = 0 := by
  ext i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [adjPol, Matrix.single_apply, Matrix.adjugate_fin_three]

theorem adjPol_same_col (c r s : Fin 3) :
    adjPol (Matrix.single r c 1) (Matrix.single s c 1) = 0 := by
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [adjPol, Matrix.single_apply, Matrix.adjugate_fin_three]

/-- If two consecutive links are matrix units with matching indices, their contribution to the
polarized product differences is, up to sign, again a matrix unit; otherwise it is zero. -/
theorem twoPolar_forward (l r c d t : Fin 3) :
    twoPolar (e (l + 1,r,c)) (e (l + 2,d,t)) =
      if c = d then -e (l,r,t) else 0 := by
  ext ⟨m,i,j⟩
  change block (twoPolar _ _) m i j = _
  by_cases hcd : c = d <;>
    fin_cases l <;> fin_cases m <;>
    simp [twoPolar, Core.block_smul, block_qPolar_zero, block_qPolar_one, block_qPolar_two,
      block_e, e_apply, adjPol_zero_right, adjPol_zero_left,
      hcd, Matrix.single_apply, eq_comm, neg_ite]

private theorem twoPolar_same (l r c s t : Fin 3)
    (h : adjPol (Matrix.single r c 1) (Matrix.single s t 1) = 0) :
    twoPolar (e (l,r,c)) (e (l,s,t)) = 0 := by
  ext ⟨m,i,j⟩
  change block (twoPolar _ _) m i j = _
  fin_cases l <;> fin_cases m <;>
    simp [twoPolar, Core.block_smul, block_qPolar_zero, block_qPolar_one, block_qPolar_two,
      block_e, adjPol_zero_right, h]

theorem twoPolar_same_row (l r c d : Fin 3) :
    twoPolar (e (l,r,c)) (e (l,r,d)) = 0 :=
  twoPolar_same l r c r d (adjPol_same_row r c d)

theorem twoPolar_same_col (l c r s : Fin 3) :
    twoPolar (e (l,r,c)) (e (l,s,c)) = 0 :=
  twoPolar_same l r c s c (adjPol_same_col c r s)

end QuantumLoops.Uniqueness
