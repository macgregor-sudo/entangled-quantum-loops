/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Model.Gradient
public import TauCeti.Algebra.AlbertAlgebra.Determinant

/-! # The characteristic identity in the Fourier Albert model -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

open Challenge.EntangledLoops
open AlbertLean.Generic.C1Coordinates AlbertLean.Generic.TitsLinear

namespace QuantumLoops.Model

private def splitCoord (x : Space 3 3) : TauCeti.AlbertAlgebra ℂ :=
  toTau (Measure.toFT x)

private theorem splitCoord_injective : Function.Injective splitCoord :=
  toTau.injective.comp Measure.toFT_injective

private theorem splitCoord_add (x y : Space 3 3) :
    splitCoord (x + y) = splitCoord x + splitCoord y := by
  rw [splitCoord, Measure.toFT_add, map_add]
  rfl

private theorem splitCoord_sub (x y : Space 3 3) :
    splitCoord (x - y) = splitCoord x - splitCoord y := by
  rw [splitCoord, Measure.toFT_sub, map_sub]
  rfl

private theorem splitCoord_smul (c : ℂ) (x : Space 3 3) :
    splitCoord (c • x) = c • splitCoord x := by
  rw [splitCoord, Measure.toFT_smul, map_smul]
  rfl

private theorem splitCoord_one :
    splitCoord one = 1 := toTau_firstTitsOne

private theorem splitCoord_jmul (x y : Space 3 3) :
    splitCoord (jmul x y) = splitCoord x * splitCoord y := Measure.Albert.toTau_toFT_jmul x y

private theorem splitCoord_trace (x : Space 3 3) :
    TauCeti.AlbertAlgebra.trace (splitCoord x) = ⟪one, x⟫_ℂ := by
  rw [splitCoord, tauTrace_toTau]
  exact (Measure.trUnit_eq_trace x).symm

private theorem splitCoord_spur (x : Space 3 3) :
    TauCeti.AlbertAlgebra.spur (splitCoord x) =
      (⟪one, x⟫_ℂ ^ 2 - ⟪one, jmul x x⟫_ℂ) / 2 := by
  have h := TauCeti.AlbertAlgebra.two_mul_spur (splitCoord x)
  simp only [← splitCoord_jmul, splitCoord_trace] at h
  linear_combination h / 2

private theorem splitCoord_det (x : Space 3 3) :
    TauCeti.AlbertAlgebra.det (splitCoord x) = Ncubic x := by
  have h := TauCeti.AlbertAlgebra.six_mul_det (splitCoord x)
  simp only [← splitCoord_jmul, splitCoord_trace] at h
  rw [Measure.inner_one_jmul, Measure.inner_one_jmul, Measure.jmul_self] at h
  linear_combination (h - Measure.Albert.Ncubic_eq x) / 6

/-- The cubic characteristic identity of the triangle Jordan algebra. -/
theorem triangle_cubic_identity (x : Space 3 3) :
    jmul x (jmul x x) = ⟪one, x⟫_ℂ • jmul x x -
      ((⟪one, x⟫_ℂ ^ 2 - ⟪one, jmul x x⟫_ℂ) / 2) • x + Ncubic x • one := by
  apply splitCoord_injective
  have h := TauCeti.AlbertAlgebra.mul_mul_self (splitCoord x)
  simp only [← splitCoord_jmul, splitCoord_trace, splitCoord_spur, splitCoord_det] at h
  simpa only [splitCoord_add, splitCoord_sub, splitCoord_smul, splitCoord_one, splitCoord_jmul]
    using h

private theorem jmul_sub_right (x y z : Space 3 3) :
    jmul x (y - z) = jmul x y - jmul x z := by
  rw [sub_eq_add_neg, Measure.Albert.jmul_add_right, ← neg_one_smul ℂ z,
    Measure.Albert.jmul_smul_right, neg_one_smul, ← sub_eq_add_neg]

/-- The product of `x` with `x^#`, the sharp map, is `N(x)` times the identity element. -/
theorem triangle_mul_sharp (x : Space 3 3) : jmul x (sharpMap x) = Ncubic x • one := by
  have hunit : jmul x one = x := by
    apply splitCoord_injective
    rw [splitCoord_jmul, splitCoord_one, mul_one]
  rw [sharp_eq_coefficients, Measure.Albert.jmul_add_right, jmul_sub_right,
    Measure.Albert.jmul_smul_right, Measure.Albert.jmul_smul_right, triangle_cubic_identity, hunit]
  abel

/-- The Fourier Albert matrix times its Jordan adjugate equals its determinant times the
identity. -/
theorem albert_mul_adjoint (z : Measure.AlbertC) :
    Measure.complexAlbertMul z (albertAdjoint z) =
      albertComplexSmul (Measure.complexAlbertDet z) (hermitianOne, 0) := by
  obtain ⟨x, rfl⟩ := thetaComplex_bijective.surjective z
  rw [← thetaComplex_sharp, ← thetaComplex_jmul, triangle_mul_sharp, thetaComplex_det,
    thetaComplex_smul, thetaComplex_one, albertComplexSmul]

end QuantumLoops.Model
