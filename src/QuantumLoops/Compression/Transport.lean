/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Maximum.Readings
public import QuantumLoops.Excess.Details
public import QuantumLoops.Waves.Identification

/-!
# Transport of the compression to an arbitrary zero

The directions of zero excess move by the same unitary as
the zero. Thus the transported inverse Fourier map is a tangent isometry
and carries the same compressed operator, irrespective of the chosen symmetry.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
open Challenge.EntangledLoops QuantumLoops.Measure QuantumLoops.Excess
open QuantumLoops.Maximum QuantumLoops.Waves

namespace QuantumLoops.Compression

theorem directions_p (v : Space 3 3) : v ∈ directions p ↔ v ∈ Tp := by
  constructor
  · rintro ⟨hv, rfl | hd⟩
    · exact Tp.zero_mem
    by_cases h0 : v = 0
    · exact h0.symm ▸ Tp.zero_mem
    have ht := (excess_p_eq_zero_iff (by rw [inner_smul_right, hv, mul_zero])).1 hd
    have h' := Tp.smul_mem (‖v‖ : ℂ) ht
    rwa [smul_inv_smul₀ (by exact_mod_cast norm_ne_zero_iff.mpr h0)] at h'
  · intro hv
    have ho := Tp_orthogonal_p hv
    exact ⟨ho, Or.inr ((excess_p_eq_zero_iff (by rw [inner_smul_right, ho, mul_zero])).2
      (Tp.smul_mem _ hv))⟩

theorem directions_map (u : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3)
    (hu : ∀ x, rDet (u x) = rDet x) (a v : Space 3 3) :
    u v ∈ directions (u a) ↔ v ∈ directions a := by
  simp only [directions, Set.mem_ofPred_eq, u.inner_map_map, map_eq_zero_iff _ u.injective,
    u.norm_map, ← map_smul, excess_invariant u hu]

/-- The conclusion holds for any tangent coordinates `ι` for which `r(ι x)` is 4/5 of the square's
detection probability. The inverse map from the square is such an `ι`. -/
theorem transport (ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3)
    (hi : LinearMap.range ι.toLinearMap = Tp)
    (hr : ∀ x, rDet (ι x) = 4 / 5 * detectionProbability Pi10 x)
    (u : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (hu : ∀ x, rDet (u x) = rDet x) :
    let j := u.toLinearIsometry.comp ι
    (∀ y, y ∈ LinearMap.range j.toLinearMap ↔ y ∈ directions (u p)) ∧
      compressed j = (4 / 5 : ℂ) • Pi10 ∧
      Module.finrank ℂ (Module.End.eigenspace (onSym (compressed j)) (4 / 5 : ℂ)) = 10 ∧
      Module.finrank ℂ (Module.End.eigenspace (onSym (compressed j)) 0) = 126 := by
  intro j
  have he : compressed j = (4 / 5 : ℂ) • Pi10 := by
    apply compressed_eq_of_probability
    intro x
    exact (hu (ι x)).trans (hr x)
  refine ⟨?_, he, compressed_multiplicities _ he⟩
  intro y
  obtain ⟨v, rfl⟩ := u.surjective y
  rw [directions_map u hu, directions_p, ← hi]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, u.injective hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg u hx⟩

/-- Apply the result to the actual inverse Fourier identification and a phase
times an element of the compact cubic group. -/
theorem fourier_transport {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6) :
    let j := (g.trans (phaseIso ζ hζ)).toLinearIsometry.comp squareToTangent
    (∀ y, y ∈ LinearMap.range j.toLinearMap ↔ y ∈ directions (ζ • g p)) ∧
      compressed j = (4 / 5 : ℂ) • Pi10 ∧
      Module.finrank ℂ (Module.End.eigenspace (onSym (compressed j)) (4 / 5 : ℂ)) = 10 ∧
      Module.finrank ℂ (Module.End.eigenspace (onSym (compressed j)) 0) = 126 :=
  transport squareToTangent range_squareToTangent rDet_squareToTangent
    (g.trans (phaseIso ζ hζ)) (rDet_phase hg hζ)

end QuantumLoops.Compression
