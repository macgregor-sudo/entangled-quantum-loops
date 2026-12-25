/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.SquarePhase.Reflection
public import QuantumLoops.Spin.Maximum

@[expose] public section
noncomputable section
open scoped InnerProductSpace

open Challenge.EntangledLoops QuantumLoops.Core QuantumLoops.Square QuantumLoops.Spin

namespace QuantumLoops.SquarePhase

/-- The reflection along a unit vector `a` of the square's Hilbert space, in the hyperplane
orthogonal to `a`. -/
def reflect (a c : Space 4 2) : Space 4 2 := c - (2 * ⟪a, c⟫_ℂ) • a

theorem reflect_map (U : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2) (a c : Space 4 2) :
    U (reflect a c) = reflect (U a) (U c) := by
  simp [reflect, U.inner_map_map]

private theorem annihilates_iff_probability_zero (x : Space 4 2) :
    Pi10 (tpow 2 x) = 0 ↔ detectionProbability Pi10 x = 0 :=
  apply_tpow_eq_zero_iff isTest_Pi10.1 x

/-- Transport to the normalized first link by any unitary preserving the detection
probability of the square test `Π₁₀` and carrying the chosen unit maximizer to that link. -/
theorem reflection_transport (U : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2) {a : Space 4 2}
    (ha : U a = xStar) (hp : ∀ x, detectionProbability Pi10 (U x) = detectionProbability Pi10 x)
    (c : Space 4 2) :
    firstLinkOverlap (U c) = ‖⟪a, c⟫_ℂ‖ ^ 2 ∧
      (Pi10 (tpow 2 (U c)) = 0 ↔ Pi10 (tpow 2 c) = 0) ∧
      detectionProbability Pi10 (reflectAtXStar (U c)) =
        detectionProbability Pi10 (reflect a c) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [firstLinkOverlap, ← ha, U.inner_map_map]
  · rw [annihilates_iff_probability_zero, annihilates_iff_probability_zero, hp]
  · have h := reflect_map U a c
    rw [ha] at h
    change U (reflect a c) = reflectAtXStar (U c) at h
    rw [← h, hp]

/-- Parts (i) and (ii) of `prop:square-reflection` at an arbitrary unit maximizer. The coordinates
in the equality family are those of the transported input `U c`. -/
theorem square_reflection_at_maximum (a c : Space 4 2) (ha : ‖a‖ = 1)
    (hmax : detectionProbability Pi10 a = 1 / 8) (hc : ‖c‖ = 1) (h0 : Pi10 (tpow 2 c) = 0) :
    ∃ U : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2,
      U a = xStar ∧ (∀ x, detectionProbability Pi10 (U x) = detectionProbability Pi10 x) ∧
      let t := ‖⟪a, c⟫_ℂ‖ ^ 2
      let p := detectionProbability Pi10 (reflect a c)
      firstLinkOverlap (U c) = t ∧ Pi10 (tpow 2 (U c)) = 0 ∧
      detectionProbability Pi10 (reflectAtXStar (U c)) = p ∧ t ≤ 1 / 2 ∧
      p = t * secondSpinorNormSq (U c) ∧ t * secondSpinorNormSq (U c) ≤ t * (1 - 2 * t) ∧
      t * (1 - 2 * t) ≤ 1 / 8 ∧
      (p = 1 / 8 ↔ t = 1 / 4 ∧ ReflectionEquality (U c)) ∧ (t = 1 / 2 → p = 0) := by
  obtain ⟨U, hU, hUa⟩ := (square_maximum_transport a ha).2.mp hmax
  obtain ⟨ht, hUc, hprob⟩ := reflection_transport U hUa hU c
  have hUn : ‖U c‖ = 1 := (U.norm_map c).trans hc
  have hU0 := hUc.mpr h0
  obtain ⟨hle, hvalue, hmid, hbound, hnearest⟩ := reflectionAtXStar (U c) hUn hU0
  have heq := reflectionAtXStar_eq_iff (U c) hUn hU0
  rw [ht, hprob] at hvalue heq hnearest
  rw [ht] at hle hmid hbound
  exact ⟨U, hUa, hU, ht, hU0, hprob, hle, hvalue, hmid, hbound, heq, hnearest⟩

end QuantumLoops.SquarePhase
