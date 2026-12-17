/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Spin.Coordinates

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate Matrix
open Challenge.EntangledLoops QuantumLoops.Square QuantumLoops.Core

namespace QuantumLoops.Spin

abbrev SpinSpace := EuclideanSpace ℂ SpinIndex
abbrev NormalIndex := Unit ⊕ (Unit ⊕ Fin 8)
abbrev NormalSpace := EuclideanSpace ℂ NormalIndex

def spinorPair : Space 4 2 ≃ₗ[ℂ] OctC × OctC :=
  LinearEquiv.ofBijective
    { toFun := fun x => (spinorU x, spinorV x)
      map_add' := by
        intro x y
        apply Prod.ext <;> simp [spinorU, spinorV, adjugate_add_two, smul_add]
      map_smul' := by
        intro c x
        apply Prod.ext <;> simp [spinorU, spinorV, adjugate_smul_two, smul_comm c] }
    spinor_bijective

def sqrtTwoC : ℂ := (Real.sqrt 2 : ℝ)

theorem sqrtTwoC_ne_zero : sqrtTwoC ≠ 0 := by
  unfold sqrtTwoC
  exact_mod_cast Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)

theorem sqrtTwoC_mul : sqrtTwoC * sqrtTwoC = 2 := by
  unfold sqrtTwoC
  exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem sqrtTwoC_norm_sq : ‖sqrtTwoC‖ ^ 2 = 2 := by
  change ‖((Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 2
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num)]

def spinPairScaled (x : Space 4 2) : SpinIndex → ℂ :=
  Sum.elim (sqrtTwoC • octToVec (spinorU x)) (sqrtTwoC • octToVec (spinorV x))

def spinScaledLinear : OctC →ₗ[ℂ] OctVec := sqrtTwoC • octVecLinear.toLinearMap

def spinCoordLinear : Space 4 2 ≃ₗ[ℂ] SpinSpace :=
  LinearEquiv.ofBijective
    { toFun := fun x => WithLp.toLp 2 (spinPairScaled x)
      map_add' := by
        intro x y
        ext j
        cases j with
        | inl i =>
          change spinScaledLinear (spinorPair (x + y)).1 i =
            spinScaledLinear (spinorPair x).1 i + spinScaledLinear (spinorPair y).1 i
          rw [map_add]
          exact congrFun (spinScaledLinear.map_add (spinorPair x).1 (spinorPair y).1) i
        | inr i =>
          change spinScaledLinear (spinorPair (x + y)).2 i =
            spinScaledLinear (spinorPair x).2 i + spinScaledLinear (spinorPair y).2 i
          rw [map_add]
          exact congrFun (spinScaledLinear.map_add (spinorPair x).2 (spinorPair y).2) i
      map_smul' := by
        intro c x
        ext j
        cases j with
        | inl i =>
          change spinScaledLinear (spinorPair (c • x)).1 i =
            c * spinScaledLinear (spinorPair x).1 i
          rw [map_smul]
          exact congrFun (spinScaledLinear.map_smul c (spinorPair x).1) i
        | inr i =>
          change spinScaledLinear (spinorPair (c • x)).2 i =
            c * spinScaledLinear (spinorPair x).2 i
          rw [map_smul]
          exact congrFun (spinScaledLinear.map_smul c (spinorPair x).2) i }
    (by
      have ha : Function.Bijective (fun u : OctVec => sqrtTwoC • u) :=
        (LinearEquiv.smulOfNeZero ℂ OctVec sqrtTwoC sqrtTwoC_ne_zero).bijective
      have hb : Function.Bijective
          (fun (u : OctC) => sqrtTwoC • octToVec u) := ha.comp octVecLinear.bijective
      exact (WithLp.equiv 2 _).symm.bijective.comp <|
        (Equiv.sumArrowEquivProdArrow _ _ _).symm.bijective.comp <|
          (hb.prodMap hb).comp spinorPair.bijective)

/-- The square state in Hilbert-normalized real octonion coordinates. -/
def spinCoordinates : Space 4 2 ≃ₗᵢ[ℂ] SpinSpace where
  toLinearEquiv := spinCoordLinear
  norm_map' := by
    intro x
    have h : ‖spinCoordLinear x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      change (∑ j, ‖spinPairScaled x j‖ ^ 2) = _
      simp only [spinPairScaled, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, sqrtTwoC_norm_sq,
        ← Finset.mul_sum, ← bryantNormSq_octFromVec, octFromVec_octToVec, bryantNormSq]
      linarith [frob_spinor x]
    nlinarith [norm_nonneg (spinCoordLinear x), norm_nonneg x]

theorem spinCoordinates_inl (x : Space 4 2) (j : Fin 8) :
    spinCoordinates x (Sum.inl j) = sqrtTwoC * octToVec (spinorU x) j := rfl

theorem spinCoordinates_inr (x : Space 4 2) (j : Fin 8) :
    spinCoordinates x (Sum.inr j) = sqrtTwoC * octToVec (spinorV x) j := rfl

theorem spinCoordinates_xStar :
    (spinCoordinates xStar : SpinSpace) = WithLp.toLp 2 (Sum.elim octVecOne 0) := by
  ext j
  cases j with
  | inl j =>
    rw [spinCoordinates_inl]
    have hu : spinorU xStar = sqrtTwoC⁻¹ • octCOne := by
      simp [spinorU, xStar, octCOne, sqrtTwoC, Core.block_ofBlocks, Matrix.adjugate_zero]
    rw [hu]
    change sqrtTwoC * octVecLinear (sqrtTwoC⁻¹ • octCOne) j = octVecOne j
    rw [map_smul, ← octFromVec_octVecOne]
    change sqrtTwoC * (sqrtTwoC⁻¹ * octToVec (octFromVec octVecOne) j) = _
    rw [octToVec_octFromVec, ← mul_assoc, mul_inv_cancel₀ sqrtTwoC_ne_zero, one_mul]
  | inr j =>
    rw [spinCoordinates_inr]
    have hv : spinorV xStar = 0 := by
      simp [spinorV, xStar, Core.block_ofBlocks]
    rw [hv]
    change sqrtTwoC * octVecLinear 0 j = 0
    rw [map_zero]
    simp

/-- The rank-ten quadratic map in coordinates with complex bilinear square zero. -/
def spinQuadratic (z : SpinIndex → ℂ) : NormalIndex → ℂ :=
  let u := z ∘ Sum.inl
  let v := z ∘ Sum.inr
  Sum.elim (fun _ => u ⬝ᵥ u + v ⬝ᵥ v)
    (Sum.elim (fun _ => Complex.I * (u ⬝ᵥ u - v ⬝ᵥ v))
      (fun j => 2 * Complex.I * octVecMul u v j))

theorem spinQuadratic_null (z : SpinIndex → ℂ) :
    spinQuadratic z ⬝ᵥ spinQuadratic z = 0 := by
  rw [spinQuadratic, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
  simp only [dotProduct, Fintype.sum_unique]
  rw [show (∑ j, (2 * Complex.I * octVecMul (z ∘ Sum.inl) (z ∘ Sum.inr) j) *
      (2 * Complex.I * octVecMul (z ∘ Sum.inl) (z ∘ Sum.inr) j)) =
      (-4) * (octVecMul (z ∘ Sum.inl) (z ∘ Sum.inr) ⬝ᵥ
          octVecMul (z ∘ Sum.inl) (z ∘ Sum.inr)) by
    rw [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    linear_combination (4 * octVecMul (z ∘ Sum.inl) (z ∘ Sum.inr) j ^ 2) * Complex.I_sq]
  rw [dotProduct_octVecMul]
  have halg (a b : ℂ) :
      (a + b) * (a + b) + (Complex.I * (a - b) * (Complex.I * (a - b)) +
        -4 * (a * b)) = 0 := by
    linear_combination (a - b) ^ 2 * Complex.I_sq
  exact halg _ _

theorem spinQuadratic_norm_sq (x : Space 4 2) :
    ‖(WithLp.toLp 2 (spinQuadratic (spinCoordinates x)) : NormalSpace)‖ ^ 2 =
      16 * detectionProbability Pi10 x := by
  have hu : (fun j => spinCoordinates x (Sum.inl j)) =
      sqrtTwoC • octToVec (spinorU x) := rfl
  have hv : (fun j => spinCoordinates x (Sum.inr j)) =
      sqrtTwoC • octToVec (spinorV x) := rfl
  have hnorm (a : OctC) : (sqrtTwoC • octToVec a) ⬝ᵥ
      (sqrtTwoC • octToVec a) = 2 * octCNorm a := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, sqrtTwoC_mul, ← octCNorm_octFromVec, octFromVec_octToVec]
  have hmul (a b : OctC) :
      octVecMul (sqrtTwoC • octToVec a) (sqrtTwoC • octToVec b) =
        octToVec ((2 : ℂ) • octCMul a b) := by
    rw [octVecMul_smul_left, octVecMul_smul_right, smul_smul, sqrtTwoC_mul]
    change (2 : ℂ) • octVecLinear (octCMul (octFromVec (octToVec a))
      (octFromVec (octToVec b))) = octVecLinear _
    rw [octFromVec_octToVec, octFromVec_octToVec, map_smul]
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ j, ‖spinQuadratic (spinCoordinates x) j‖ ^ 2) = _
  simp only [spinQuadratic, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique, Function.comp_def, hu, hv, hnorm, hmul, ← mul_add, ← mul_sub,
    norm_mul, Complex.norm_I, Complex.norm_ofNat, one_mul, mul_one, mul_pow,
    ← Finset.mul_sum, ← bryantNormSq_octFromVec, octFromVec_octToVec]
  rw [detectionProbability_Pi10]
  linarith [four_detection_eq_bryant x]

end QuantumLoops.Spin
