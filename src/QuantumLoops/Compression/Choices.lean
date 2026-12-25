/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Compression.Transport
public import QuantumLoops.Geometry.RealChart
public import QuantumLoops.Geometry.Transport

/-!
# Transport for every choice of octonion coordinates

The same inverse map from the square works in the operator identity and in
the curvature calculation. Changing the unit zero changes only the last
unitary in that map.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
open Challenge.EntangledLoops QuantumLoops.Measure QuantumLoops.Maximum
open QuantumLoops.Geometry QuantumLoops.Waves QuantumLoops.Cubic

namespace QuantumLoops.Compression

variable (h : Excess.realTraceZero) (hh : Triality.modeNormSq h = 1)
  (ψ : Excess.realTraceZero ≃ₗ[ℝ] Octonion)
  (hψ : ∀ A B, ψ (Triality.hProduct h hh A B) = octMul (ψ A) (ψ B))

/-- The inverse of the transported square coordinates has range exactly the
directions of zero excess. In this chart the two eigenspaces have dimensions
ten and 126, independently of the choice of `h` and `ψ`. -/
theorem isotope_transport {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6) :
    let T := Variable.isotopeTriple h hh ψ hψ
    let j := (g.trans (phaseIso ζ hζ)).toLinearIsometry.comp (Variable.squareToTangent T)
    (∀ y, y ∈ LinearMap.range j.toLinearMap ↔ y ∈ directions (ζ • g Excess.p)) ∧
      compressed j = (4 / 5 : ℂ) • Pi10 ∧
      Module.finrank ℂ (Module.End.eigenspace (onSym (compressed j)) (4 / 5 : ℂ)) = 10 ∧
      Module.finrank ℂ (Module.End.eigenspace (onSym (compressed j)) 0) = 126 := by
  let T := Variable.isotopeTriple h hh ψ hψ
  exact transport (Variable.squareToTangent T) (Variable.range_squareToTangent T)
    (Variable.rDet_squareToTangent T) (g.trans (phaseIso ζ hζ)) (rDet_phase hg hζ)

/-- At the image `g p` of the reference state `p` the inverse transport in the square map
cancels the transport of the two tangent vectors. -/
theorem isotope_curvature_transport (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (hg : g ∈ compactE6)
    (x y : Space 3 3) (hx : RealTangent x) (hy : RealTangent y)
    (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) (hxy : (⟪x, y⟫_ℂ).re = 0) :
    2 * ((⟪g (secondFundamental x x), g (secondFundamental y y)⟫_ℂ).re -
        ‖g (secondFundamental x y)‖ ^ 2) = 4 - 30 * rDet (g (complexPlaneInput x y)) ∧
    4 - 30 * rDet (g (complexPlaneInput x y)) = 4 - 24 * detectionProbability Pi10
      (Variable.tangentToSquare (Variable.isotopeTriple h hh ψ hψ) ⟨complexPlaneInput x y,
        (tangent_iff_mem_Tp _).1 (complexPlaneInput_tangent x y hx.1 hy.1)⟩) := by
  have ht := transported_gaussCurvature g hg x y hx hy hx1 hy1 hxy
  refine ⟨ht, ?_⟩
  rw [← ht, g.inner_map_map, g.norm_map, ← gaussCurvatureHalfTrace]
  exact gaussCurvatureHalfTrace_eq_isotope_square h hh ψ hψ x y hx hy hx1 hy1 hxy

end QuantumLoops.Compression
