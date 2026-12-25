/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Geometry.SquareGauss
public import QuantumLoops.Cubic.Diagonal
public import QuantumLoops.Measure.Transport
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
open scoped InnerProductSpace
open Challenge.EntangledLoops QuantumLoops.Waves QuantumLoops.Cubic

namespace QuantumLoops.Geometry

/-- The actual directional derivatives of the transported chart are the images of the
original directional derivatives under the ambient linear isometry. -/
theorem transported_chart_line_derivatives (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (w : Space 3 3) :
    HasDerivAt (fun t : ℝ => g (traceOneChart (t • w))) (g w) 0 ∧
      HasDerivAt (deriv (fun t : ℝ => g (traceOneChart (t • w)))) (g (secondFundamental w w)) 0 := by
  let f : ℝ → Space 3 3 := fun t => traceOneChart (t • w)
  let L : Space 3 3 →L[ℝ] Space 3 3 := g.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hmaps (t : ℝ) : deriv (fun t : ℝ => g (f t)) t = g (deriv f t) := by
    exact (L.hasFDerivAt.comp_hasDerivAt t ((differentiable_chart_line w) t).hasDerivAt).deriv
  constructor
  · exact L.hasFDerivAt.comp_hasDerivAt 0 (chart_line_derivatives w).1
  · rw [show deriv (fun t : ℝ => g (traceOneChart (t • w))) = fun t => g (deriv f t) from funext hmaps]
    exact L.hasFDerivAt.comp_hasDerivAt 0 (secondFundamental_diag w)

/-- A compact Jordan symmetry takes the real trace-one chart into the same set of
idempotents of trace one. -/
theorem transported_chart_idempotent (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (hg : g ∈ compactE6)
    (he : g e0 = e0) (w : Space 3 3) (hw : RealTangent w) :
    g (traceOneChart w) ∈ Jset ∧
      jmul (g (traceOneChart w)) (g (traceOneChart w)) = g (traceOneChart w) ∧
      ⟪one, g (traceOneChart w)⟫_ℂ = 1 := by
  obtain ⟨u, hu, hue, hchart⟩ :=
    (trace_one_idempotent_iff_real_orbit_pPhase _).1 (traceOneChart_idempotent w hw)
  apply (trace_one_idempotent_iff_real_orbit_pPhase _).2
  exact ⟨u.trans g, Measure.compactE6_trans hu hg, by simp [hue, he], by simp [hchart]⟩

/-- The Gauss formula for half the trace form transports to every idempotent of trace one through
the compact Jordan symmetries; `trace_one_idempotent_iff_real_orbit_pPhase` supplies such a symmetry
for each of them. -/
theorem transported_gaussCurvature (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (hg : g ∈ compactE6)
    (x y : Space 3 3) (hx : RealTangent x) (hy : RealTangent y) (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1)
    (hxy : (⟪x, y⟫_ℂ).re = 0) :
    2 * ((⟪g (secondFundamental x x), g (secondFundamental y y)⟫_ℂ).re -
        ‖g (secondFundamental x y)‖ ^ 2) = 4 - 30 * rDet (g (complexPlaneInput x y)) := by
  rw [g.inner_map_map, g.norm_map, ← gaussCurvatureHalfTrace]
  simpa only [one_smul] using (gaussCurvatureHalfTrace_eq x y hx hy hx1 hy1 hxy).trans
    (congrArg (fun r : ℝ => 4 - 30 * r) (Measure.rDet_phase hg (ζ := 1) (by simp) _).symm)

end QuantumLoops.Geometry
