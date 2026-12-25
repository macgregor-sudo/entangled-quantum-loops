/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Routes.Return

@[expose] public section
noncomputable section
open scoped Matrix

open QuantumLoops.Count.TriangleK

namespace QuantumLoops.Routes

/-- Complementary column placement with identity columns reduces to the principal
minor on the first block of indices. -/
theorem det_colSplit_left_principal {c b : ℕ} (F : RouteMatrix (c + b)) :
    (colSplit c F 1).det = (F.submatrix (Fin.castAdd b) (Fin.castAdd b)).det := by
  let e : Fin c ⊕ Fin b ≃ Fin (c + b) := finSumFinEquiv
  have hmat : (colSplit c F 1).submatrix e e =
      Matrix.fromBlocks (F.submatrix (Fin.castAdd b) (Fin.castAdd b)) 0
        (F.submatrix (Fin.natAdd c) (Fin.castAdd b)) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [e, colSplit_apply, j.isLt]
    · simp [e, colSplit_apply, Matrix.one_apply, show ¬ c + (j : ℕ) < c by omega]
      intro h
      have hval := congrArg Fin.val h
      simp at hval
      omega
    · simp [e, colSplit_apply, j.isLt]
    · simp [e, colSplit_apply, Matrix.one_apply, show ¬ c + (j : ℕ) < c by omega]
  rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, mul_one]

/-- Complementary column placement with identity columns reduces to the principal
minor on the final block of indices. -/
theorem det_colSplit_right_principal {c b : ℕ} (B : RouteMatrix (c + b)) :
    (colSplit c 1 B).det = (B.submatrix (Fin.natAdd c) (Fin.natAdd c)).det := by
  let e : Fin c ⊕ Fin b ≃ Fin (c + b) := finSumFinEquiv
  have hmat : (colSplit c 1 B).submatrix e e =
      Matrix.fromBlocks 1 (B.submatrix (Fin.castAdd b) (Fin.natAdd c)) 0
        (B.submatrix (Fin.natAdd c) (Fin.natAdd c)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [e, colSplit_apply, j.isLt, Matrix.one_apply]
    · simp [e, colSplit_apply, show ¬ c + (j : ℕ) < c by omega]
    · simp [e, colSplit_apply, j.isLt, Matrix.one_apply]
      intro h
      have hval := congrArg Fin.val h
      simp at hval
      omega
    · simp [e, colSplit_apply, show ¬ c + (j : ℕ) < c by omega]
  rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul]

/-- The complementary-minor comparison is the difference of the two complementary principal
minors. -/
theorem gradedComparison_eq_principal {c b : ℕ} (F B : RouteMatrix (c + b)) :
    gradedComparison c F B = (F.submatrix (Fin.castAdd b) (Fin.castAdd b)).det -
      (B.submatrix (Fin.natAdd c) (Fin.natAdd c)).det := by
  rw [gradedComparison, det_colSplit_left_principal, det_colSplit_right_principal]

/-- Complementary principal minors of mutually inverse matrices, in the precise
principal-index form used for the complementary-minor comparison. -/
theorem complementaryPrincipalMinors {c b : ℕ} (F B : RouteMatrix (c + b))
    (hBF : B * F = 1) (hB : B.det ≠ 0) :
    (F.submatrix (Fin.castAdd b) (Fin.castAdd b)).det =
      (B.submatrix (Fin.natAdd c) (Fin.natAdd c)).det / B.det := by
  have e : B * colSplit c F 1 = colSplit c 1 B := by
    rw [mul_colSplit, hBF, mul_one]
  have h := congrArg Matrix.det e
  rw [Matrix.det_mul, det_colSplit_left_principal, det_colSplit_right_principal, mul_comm] at h
  exact (eq_div_iff hB).mpr h

/-- The first complementary-minor comparison is the first diagonal entry of the product difference.
-/
theorem gradedComparison_one {b : ℕ} (F B : RouteMatrix (1 + b)) :
    gradedComparison 1 F B = routeDifference F B 0 0 := by
  have hF : (colSplit 1 F 1).det = F 0 0 := by
    rw [det_colSplit_left_principal, Matrix.det_unique]
    rfl
  have hmat : (colSplit 1 1 B)ᵀ = Bᵀ.updateRow 0 (Pi.single 0 1) := by
    ext i j
    have hi : (i : ℕ) < 1 ↔ i = 0 := by
      constructor
      · intro h
        apply Fin.ext
        change (i : ℕ) = 0
        omega
      · rintro rfl
        simp
    simp only [Matrix.transpose_apply, colSplit_apply, hi, Matrix.updateRow_apply]
    split_ifs with h
    · subst i
      simp [Matrix.one_apply, Pi.single_apply]
    · rfl
  have hB : (colSplit 1 1 B).det = B.adjugate 0 0 := by
    rw [← Matrix.det_transpose, hmat, ← Matrix.adjugate_apply, ← Matrix.adjugate_transpose]
    rfl
  rw [gradedComparison, hF, hB, routeDifference, Matrix.sub_apply]

/-- The complementary-minor comparison, without scaling, for the products `−I` of the first run
and `I` of the second. -/
theorem gradedComparison_identity_sign {d c : ℕ} (hc : c ≤ d) :
    gradedComparison c (-(1 : RouteMatrix d)) 1 = (-1 : ℂ) ^ c - 1 := by
  rw [gradedComparison, ← neg_one_smul ℂ (1 : RouteMatrix d), det_colSplit_smul_left hc,
    colSplit_one_one, Matrix.det_one, mul_one]

end QuantumLoops.Routes
