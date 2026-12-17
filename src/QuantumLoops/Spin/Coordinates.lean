/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Square.Composition
public import QuantumLoops.Square.Sphere

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix
open Challenge.EntangledLoops QuantumLoops.Square

namespace QuantumLoops.Spin

/-- The eight complex coefficients of an octonion in the real Cayley–Dickson basis. -/
abbrev OctVec := Fin 8 → ℂ

/-- The sixteen spinor coordinates, grouped by octonion. -/
abbrev SpinIndex := Fin 8 ⊕ Fin 8

/-- A real quaternion basis written in the complex matrix model. -/
def quaternionMatrix (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a + Complex.I * b, c + Complex.I * d;
    -c + Complex.I * d, a - Complex.I * b]

def octFromVec (z : OctVec) : OctC :=
  (quaternionMatrix (z 0) (z 1) (z 2) (z 3),
    quaternionMatrix (z 4) (z 5) (z 6) (z 7))

def octToVec (s : OctC) : OctVec :=
  ![(s.1 0 0 + s.1 1 1) / 2, (s.1 0 0 - s.1 1 1) * (-Complex.I / 2),
    (s.1 0 1 - s.1 1 0) / 2, (s.1 0 1 + s.1 1 0) * (-Complex.I / 2),
    (s.2 0 0 + s.2 1 1) / 2, (s.2 0 0 - s.2 1 1) * (-Complex.I / 2),
    (s.2 0 1 - s.2 1 0) / 2, (s.2 0 1 + s.2 1 0) * (-Complex.I / 2)]

theorem octToVec_octFromVec (z : OctVec) : octToVec (octFromVec z) = z := by
  funext j
  fin_cases j <;> simp [octToVec, octFromVec, quaternionMatrix] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem octFromVec_octToVec (s : OctC) : octFromVec (octToVec s) = s := by
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [octToVec, octFromVec, quaternionMatrix] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem octCNorm_octFromVec (z : OctVec) : octCNorm (octFromVec z) = z ⬝ᵥ z := by
  simp [octCNorm, octFromVec, quaternionMatrix, Matrix.det_fin_two, dotProduct,
    Fin.sum_univ_succ]
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem frob_quaternionMatrix (a b c d : ℂ) :
    frob (quaternionMatrix a b c d) =
      2 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  rw [frob_fin_two]
  simp only [quaternionMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [show -c + Complex.I * d = -(c - Complex.I * d) by ring, norm_neg]
  rw [norm_add_sq_real, norm_add_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  simp only [norm_mul, Complex.norm_I, one_mul]
  ring

theorem bryantNormSq_octFromVec (z : OctVec) :
    bryantNormSq (octFromVec z) = ∑ i, ‖z i‖ ^ 2 := by
  simp only [bryantNormSq, octFromVec, frob_quaternionMatrix, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero]
  change (2 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 + ‖z 3‖ ^ 2) +
      2 * (‖z 4‖ ^ 2 + ‖z 5‖ ^ 2 + ‖z 6‖ ^ 2 + ‖z 7‖ ^ 2)) / 2 =
    ‖z 0‖ ^ 2 + (‖z 1‖ ^ 2 + (‖z 2‖ ^ 2 + (‖z 3‖ ^ 2 + (‖z 4‖ ^ 2 +
      (‖z 5‖ ^ 2 + (‖z 6‖ ^ 2 + ‖z 7‖ ^ 2))))))
  ring

def octVecLinear : OctC ≃ₗ[ℂ] OctVec where
  toFun := octToVec
  invFun := octFromVec
  left_inv := octFromVec_octToVec
  right_inv := octToVec_octFromVec
  map_add' := by
    intro s t
    funext j
    fin_cases j <;> simp [octToVec] <;> ring
  map_smul' := by
    intro a s
    funext j
    fin_cases j <;> simp [octToVec] <;> ring

def octVecMul (u v : OctVec) : OctVec := octToVec (octCMul (octFromVec u) (octFromVec v))

theorem adjugate_add_two (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    (a + b).adjugate = a.adjugate + b.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, add_comm]

theorem adjugate_smul_two (c : ℂ) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    (c • a).adjugate = c • a.adjugate := by
  simp [Matrix.adjugate_smul]

theorem octCMul_add_left (a b c : OctC) :
    octCMul (a + b) c = octCMul a c + octCMul b c := by
  simp [octCMul, add_mul, mul_add, sub_eq_add_neg, add_add_add_comm, add_comm]

theorem octCMul_add_right (a b c : OctC) :
    octCMul a (b + c) = octCMul a b + octCMul a c := by
  simp [octCMul, add_mul, mul_add, adjugate_add_two, sub_eq_add_neg,
    add_add_add_comm, add_comm]

theorem octCMul_smul_left (a b : OctC) (c : ℂ) :
    octCMul (c • a) b = c • octCMul a b := by
  simp [octCMul, smul_sub, smul_add]

theorem octCMul_smul_right (a b : OctC) (c : ℂ) :
    octCMul a (c • b) = c • octCMul a b := by
  simp [octCMul, adjugate_smul_two, smul_sub, smul_add]

theorem octVecMul_add_left (u v w : OctVec) :
    octVecMul (u + v) w = octVecMul u w + octVecMul v w := by
  change octVecLinear (octCMul (octVecLinear.symm (u + v)) _) = _
  rw [map_add, octCMul_add_left, map_add]
  rfl

theorem octVecMul_add_right (u v w : OctVec) :
    octVecMul u (v + w) = octVecMul u v + octVecMul u w := by
  change octVecLinear (octCMul _ (octVecLinear.symm (v + w))) = _
  rw [map_add, octCMul_add_right, map_add]
  rfl

theorem octVecMul_smul_left (u v : OctVec) (c : ℂ) :
    octVecMul (c • u) v = c • octVecMul u v := by
  change octVecLinear (octCMul (octVecLinear.symm (c • u)) _) = _
  rw [map_smul, octCMul_smul_left, map_smul]
  rfl

theorem octVecMul_smul_right (u v : OctVec) (c : ℂ) :
    octVecMul u (c • v) = c • octVecMul u v := by
  change octVecLinear (octCMul _ (octVecLinear.symm (c • v))) = _
  rw [map_smul, octCMul_smul_right, map_smul]
  rfl

def octVecBilin : OctVec →ₗ[ℂ] OctVec →ₗ[ℂ] OctVec where
  toFun u :=
    { toFun := octVecMul u
      map_add' := octVecMul_add_right u
      map_smul' := fun c v => octVecMul_smul_right u v c }
  map_add' := fun u v => LinearMap.ext (octVecMul_add_left u v)
  map_smul' := fun c u => LinearMap.ext fun v => octVecMul_smul_left u v c

theorem dotProduct_octVecMul (u v : OctVec) :
    octVecMul u v ⬝ᵥ octVecMul u v = (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  rw [← octCNorm_octFromVec, octVecMul, octFromVec_octToVec, octCNorm_mul,
    octCNorm_octFromVec, octCNorm_octFromVec]

def octVecOne : OctVec := Pi.single 0 1

theorem octFromVec_octVecOne : octFromVec octVecOne = octCOne := by
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [octVecOne, octFromVec, quaternionMatrix, octCOne]

theorem octVecMul_one_left (v : OctVec) : octVecMul octVecOne v = v := by
  rw [octVecMul, octFromVec_octVecOne, octCMul_one_left, octToVec_octFromVec]

theorem octVecMul_one_right (v : OctVec) : octVecMul v octVecOne = v := by
  rw [octVecMul, octFromVec_octVecOne, octCMul_one_right, octToVec_octFromVec]

private theorem quaternionMatrix_isReal {a b c d : ℂ}
    (ha : conj a = a) (hb : conj b = b) (hc : conj c = c) (hd : conj d = d) :
    IsRealQuat (quaternionMatrix a b c d) := by
  simp [IsRealQuat, quaternionMatrix, ha, hb, hc, hd, sub_eq_add_neg, add_comm]

theorem octFromVec_isReal {z : OctVec} (h : ∀ j, conj (z j) = z j) :
    IsRealOct (octFromVec z) := by
  exact ⟨quaternionMatrix_isReal (h 0) (h 1) (h 2) (h 3),
    quaternionMatrix_isReal (h 4) (h 5) (h 6) (h 7)⟩

theorem octToVec_conj_eq_of_isReal {s : OctC} (h : IsRealOct s) (j : Fin 8) :
    conj (octToVec s j) = octToVec s j := by
  obtain ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ := h
  have ht : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  fin_cases j <;> simp [octToVec, ha, hb, hc, hd, ht] <;> ring

theorem octVecMul_conj_eq {u v : OctVec} (hu : ∀ j, conj (u j) = u j)
    (hv : ∀ j, conj (v j) = v j) (j : Fin 8) : conj (octVecMul u v j) = octVecMul u v j :=
  octToVec_conj_eq_of_isReal ((octFromVec_isReal hu).octCMul (octFromVec_isReal hv)) j

end QuantumLoops.Spin
