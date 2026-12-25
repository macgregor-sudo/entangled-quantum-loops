/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Geometry.MetricJet

/-! The coordinate expression for sectional curvature in the chart with vanishing first metric
derivatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
open Challenge.EntangledLoops QuantumLoops.Waves

namespace QuantumLoops.Geometry

theorem pullbackMetric_zero (u v : Space 3 3) : pullbackMetric 0 u v = tracePair u v / 2 := by
  rw [pullbackMetric, chartDifferential_zero, chartDifferential_zero]

/-- The trace-one coordinates have vanishing first metric derivatives at their origin. -/
theorem pullbackMetric_first_zero (w u v : Space 3 3) (hu : Tangent u) (hv : Tangent v) :
    HasDerivAt (fun t : ℝ => pullbackMetric (t • w) u v) 0 0 := by
  have hu' : tracePair u (secondFundamental w v) = 0 := by
    simp [tracePair, secondFundamental_normal u w v hu]
  have hv' : tracePair (secondFundamental w u) v = 0 := by
    rw [tracePair_comm, tracePair, secondFundamental_normal v w u hv]
    simp
  simpa [hu', hv'] using metric_first_jet w u v

/-- Second directional derivative of a metric coefficient at the chart origin. -/
def metricDirectionalSecond (w u v : Space 3 3) : ℝ :=
  deriv (deriv (fun t : ℝ => pullbackMetric (t • w) u v)) 0

theorem metricDirectionalSecond_eq (w u v : Space 3 3) :
    metricDirectionalSecond w u v =
      tracePair (secondFundamental w u) (secondFundamental w v) -
        ‖w‖ ^ 2 * tracePair u v - 2 * tracePair w u * tracePair w v :=
  (metric_second_jet w u v).deriv

/-- The mixed second derivative of a metric coefficient, by polarization of the directional
second derivative. -/
def metricMixedSecond (x y u v : Space 3 3) : ℝ :=
  (metricDirectionalSecond (x + y) u v - metricDirectionalSecond x u v -
    metricDirectionalSecond y u v) / 2

/-- The sectional-curvature coordinate formula at a point with vanishing first metric
derivatives. The directions are trace-orthonormal, so the determinant of their metric Gram
matrix is one quarter. -/
def intrinsicCurvatureHalfTrace (x y : Space 3 3) : ℝ :=
  4 * (metricMixedSecond x y x y -
    (metricDirectionalSecond x y y + metricDirectionalSecond y x x) / 2)

private theorem secondFundamental_comm (x y : Space 3 3) :
    secondFundamental x y = secondFundamental y x := by
  rw [secondFundamental, secondFundamental, chartPolar_comm]
  have h := tracePair_comm x y
  unfold tracePair at h
  rw [h]

private theorem secondFundamental_add_left (x y z : Space 3 3) :
    secondFundamental (x + y) z = secondFundamental x z + secondFundamental y z := by
  have ht := tracePair_add_left x y z
  unfold tracePair at ht
  rw [secondFundamental, secondFundamental, secondFundamental, chartPolar_add_left, ht,
    Complex.ofReal_add, add_smul]
  abel

/-- The intrinsic metric derivatives give the same scalar as the normal quadratic form. This
identity follows by cancellation of the tangential second jets of the differential. -/
theorem intrinsicCurvatureHalfTrace_eq_gauss (x y : Space 3 3)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : (⟪x, y⟫_ℂ).re = 0) :
    intrinsicCurvatureHalfTrace x y = gaussCurvatureHalfTrace x y := by
  have hxy' : tracePair x y = 0 := hxy
  have hyx : tracePair y x = 0 := (tracePair_comm y x).trans hxy'
  have hxx : tracePair x x = 1 := by rw [tracePair_self, hx, one_pow]
  have hyy : tracePair y y = 1 := by rw [tracePair_self, hy, one_pow]
  have hsym : secondFundamental y x = secondFundamental x y := secondFundamental_comm y x
  unfold intrinsicCurvatureHalfTrace metricMixedSecond gaussCurvatureHalfTrace
  simp only [metricDirectionalSecond_eq, secondFundamental_add_left, tracePair_add_left,
    tracePair_add_right, hsym, hxy', hyx, hxx, hyy, tracePair_self, hx, hy]
  change _ = 2 * (tracePair (secondFundamental x x) (secondFundamental y y) -
    ‖secondFundamental x y‖ ^ 2)
  ring

/-- The triangle's detection probability gives the coordinate expression
`intrinsicCurvatureHalfTrace`, formed from second derivatives at the chart origin of the pullback
of half the trace form. Its interpretation as sectional curvature is not formalized. -/
theorem intrinsicCurvatureHalfTrace_eq (x y : Space 3 3) (hx : RealTangent x) (hy : RealTangent y)
    (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) (hxy : (⟪x, y⟫_ℂ).re = 0) :
    intrinsicCurvatureHalfTrace x y = 4 - 30 * rDet (complexPlaneInput x y) := by
  rw [intrinsicCurvatureHalfTrace_eq_gauss x y hx1 hy1 hxy,
    gaussCurvatureHalfTrace_eq x y hx hy hx1 hy1 hxy]

end QuantumLoops.Geometry
