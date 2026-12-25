/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EntangledLoops.Definitions
import QuantumLoops.Routes.Forms
import QuantumLoops.Excess.Converse
import QuantumLoops.Cubic.Expansion
import QuantumLoops.Compression.Operator
import QuantumLoops.Maximum.Polarization
import QuantumLoops.Spin.Maximum
import QuantumLoops.LinkSign.Square
import QuantumLoops.Recovery.Triangle

/-! # Real directions, tangents and preparations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix
open Challenge.EntangledLoops Challenge.EntangledLoops.Observation

namespace QuantumLoops.Main

/-- All quadratic forms vanishing on the reference states, for loops other than the two of Theorem
A. The free coefficients are the determinant differences for links with `d = 2`. -/
theorem vanishing_forms {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hmd : ¬ ((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2))) {v : Copies m d 2}
    (hv : v ∈ symSub m d 2) :
    (∀ g : Frames m d, ⟪v, tpow 2 (refState g)⟫_ℂ = 0) ↔
      ∃ c : Fin m → ℂ, (d ≠ 2 → c = 0) ∧ (∑ l, c l = 0) ∧
        ∀ x : Space m d, ⟪v, tpow 2 x⟫_ℂ = ∑ l, c l * (block x l).det :=
  QuantumLoops.Routes.nonexceptionalForms hm hd hmd hv

/-- Nonnegative excess in every orthogonal unit direction characterizes the two extremes. -/
theorem excess_extremes (a : Space 3 3) (ha : ‖a‖ = 1) :
    (∀ v : Space 3 3, ‖v‖ = 1 → ⟪a, v⟫_ℂ = 0 → 0 ≤ excess a v) ↔
      rDet a = 0 ∨ rDet a = 2 / 15 :=
  QuantumLoops.Excess.excess_nonnegative_all_iff ha

/-- The determinant in the three Fourier modes. The terms after the diagonal product
use the quadratic form `ν` and Okubo's product on traceless matrices. -/
theorem determinant_modes (x : Space 3 3) :
    Ncubic x = alpha x 0 * alpha x 1 * alpha x 2 - ∑ s : Fin 3, alpha x s * nu (U x s) +
      (U x 0 * okubo (U x 1) (U x 2)).trace :=
  QuantumLoops.Cubic.Ncubic_fourier x

/-- Compression at any unit zero of the triangle's test. Both multiplicities
refer to the symmetric square, whose dimension is 136. -/
theorem tangent_compression (x : Space 3 3) (hx : IsCoherent x) :
    ∃ ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3,
      (∀ y, y ∈ LinearMap.range ι.toLinearMap ↔
        qMap (x + y) - qMap x - qMap y = 0 ∧ ⟪x, y⟫_ℂ = 0) ∧
      compressed ι = (4 / 5 : ℂ) • Pi10 ∧
      Module.finrank ℂ (Module.End.eigenspace (onSym (compressed ι)) (4 / 5 : ℂ)) = 10 ∧
      Module.finrank ℂ (Module.End.eigenspace (onSym (compressed ι)) 0) = 126 :=
  QuantumLoops.Compression.compression_everywhere x hx

/-- At a maximizer the two weighted probabilities determine a cubic on 26 real
directions. Its polarization determines multiplication on the span with the identity element. -/
theorem measured_algebra (a : Space 3 3) (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15) :
    (∃ L : Submodule ℝ (Space 3 3), (L : Set (Space 3 3)) = directions a ∧
      Module.finrank ℝ L = 26) ∧
    (∀ v ∈ directions a, ‖v‖ = 1 → Rplus a v + Rminus a v = 16 / 135 ∧
      Rplus a v = 8 / 135 * (1 - contrast a v) ∧ Rminus a v = 8 / 135 * (1 + contrast a v)) ∧
    contrast a '' {v | v ∈ directions a ∧ ‖v‖ = 1} = Set.Icc (-1) 1 ∧
    (∀ x ∈ directions a, ∀ y ∈ directions a,
      (∃! w, components a x y w) ∧ components a x y (jmulE a x y)) ∧
    (∀ x, jmulE a (oneE a) x = x) ∧
    ∃ T : Space 3 3 →ₗ[ℝ] Hermitian3, Set.BijOn T (realSpan a) Set.univ ∧
      T (oneE a) = hermitianOne ∧
      ∀ x ∈ realSpan a, ∀ y ∈ realSpan a,
        jmulE a x y ∈ realSpan a ∧ T (jmulE a x y) = jordanMul (T x) (T y) ∧
          (jordanTrace (jordanMul (T x) (T y)) : ℂ) = ⟪x, y⟫_ℂ := by
  refine ⟨QuantumLoops.Maximum.directions_dimension ha hr,
    fun _ hv hn => QuantumLoops.Maximum.readings ha hr hv hn,
    QuantumLoops.Maximum.contrast_range ha hr, fun _ hx _ hy =>
      ⟨QuantumLoops.Maximum.product_unique ha hr hx hy,
        QuantumLoops.Maximum.components_product ha hr hx hy⟩,
    QuantumLoops.Maximum.unit_left ha hr, ?_⟩
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := QuantumLoops.Measure.exists_phase_of_rDet_max ha hr
  exact ⟨QuantumLoops.Maximum.toAlbert ζ g, QuantumLoops.Maximum.albert_isomorphism hζ hg⟩

/-- Every unit maximizer of the square test `Π₁₀` moves to the normalized first link
by a unitary that preserves detection probability on the whole space. -/
theorem square_extremum (a : Space 4 2) (ha : ‖a‖ = 1) :
    detectionProbability Pi10 a ≤ 1 / 8 ∧
      (detectionProbability Pi10 a = 1 / 8 ↔
        ∃ V : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2,
          (∀ x, detectionProbability Pi10 (V x) = detectionProbability Pi10 x) ∧
          V a = firstSquare) :=
  QuantumLoops.Spin.square_maximum_transport a ha

/-- On the square every optimal test gives probability at most one eighth after
the reversal of a link in a unit vector it annihilates. -/
theorem square_reversal (E : Op 4 2 2) (h8 : Pi8 ≤ E) (h11 : E ≤ Pi11)
    (x : Space 4 2) (hx : ‖x‖ = 1) (hz : detectionProbability E x = 0) (i : Fin 4) :
    detectionProbability E (reverseSquare i x) =
      detectionProbability Pi8 (reverseSquare i x) ∧
    detectionProbability E (reverseSquare i x) ≤ 1 / 8 :=
  QuantumLoops.LinkSign.reverseSquareLink_detectionProbability E h8 h11 x hx hz i

/-- Reversal of the first link and reflection along `e₀`, that is, in the hyperplane orthogonal to
`e₀`, are different operations. The first recovers the reference states up to phase. Requiring
equality for both selects those with first link equal to the identity, up to overall phase. -/
theorem preparations (x : Space 3 3) (hx : ‖x‖ = 1) (hz : rDet x = 0) :
    (rDet (reverseFirst x) ≤ 16 / 135 ∧
      (rDet (reverseFirst x) = 16 / 135 ↔
        ∃ (ζ : ℂ) (U V : SU3), ‖ζ‖ = 1 ∧ x = ζ • closedTriangle U V)) ∧
    ((rDet (x - (2 * ⟪e0, x⟫_ℂ) • e0) = 16 / 135 ∧ rDet (reverseFirst x) = 16 / 135) ↔
      ∃ (ζ : ℂ) (V : SU3), ‖ζ‖ = 1 ∧ x = ζ • closedTriangle 1 V) :=
  ⟨QuantumLoops.Recovery.triangle_recovery hx hz, QuantumLoops.Recovery.triangle_two_operations hx hz⟩

end QuantumLoops.Main
