/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Geometry.Gauss
public import QuantumLoops.Waves.Identification
public import QuantumLoops.Spin.Bound

@[expose] public section
noncomputable section
open scoped InnerProductSpace
open Challenge.EntangledLoops QuantumLoops.Waves

namespace QuantumLoops.Geometry

/-- The square test gives the same Gauss expression through the Fourier isometry. -/
theorem gaussCurvatureHalfTrace_eq_square (x y : Space 3 3) (hx : RealTangent x)
    (hy : RealTangent y) (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) (hxy : (⟪x, y⟫_ℂ).re = 0) :
    gaussCurvatureHalfTrace x y = 4 - 24 * detectionProbability Pi10
      (tangentToSquare ⟨complexPlaneInput x y,
        (tangent_iff_mem_Tp _).1 (complexPlaneInput_tangent x y hx.1 hy.1)⟩) := by
  let z : Excess.Tp := ⟨complexPlaneInput x y,
    (tangent_iff_mem_Tp _).1 (complexPlaneInput_tangent x y hx.1 hy.1)⟩
  change gaussCurvatureHalfTrace x y = 4 - 24 * detectionProbability Pi10 (tangentToSquare z)
  rw [gaussCurvatureHalfTrace_eq x y hx hy hx1 hy1 hxy]
  change 4 - 30 * rDet (z : Space 3 3) = _
  rw [rDet_tangentToSquare]
  ring

/-- The Gauss expression `gaussCurvatureHalfTrace` lies in the closed interval `[1, 4]` on every
real orthonormal tangent pair. -/
theorem gaussCurvatureHalfTrace_bounds (x y : Space 3 3) (hx : RealTangent x)
    (hy : RealTangent y) (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) (hxy : (⟪x, y⟫_ℂ).re = 0) :
    1 ≤ gaussCurvatureHalfTrace x y ∧ gaussCurvatureHalfTrace x y ≤ 4 := by
  let z : Excess.Tp := ⟨complexPlaneInput x y,
    (tangent_iff_mem_Tp _).1 (complexPlaneInput_tangent x y hx.1 hy.1)⟩
  have hn : ‖tangentToSquare z‖ = 1 := by
    rw [tangentToSquare.norm_map]
    exact norm_complexPlaneInput x y hx hy hx1 hy1
  have hhi := Spin.square_detectionProbability_le (tangentToSquare z) hn
  have hlo := Core.detectionProbability_nonneg Square.isTest_Pi10.1 (tangentToSquare z)
  have hg := gaussCurvatureHalfTrace_eq_square x y hx hy hx1 hy1 hxy
  change gaussCurvatureHalfTrace x y = 4 - 24 * detectionProbability Pi10 (tangentToSquare z) at hg
  rw [hg]
  constructor <;> linarith

end QuantumLoops.Geometry
