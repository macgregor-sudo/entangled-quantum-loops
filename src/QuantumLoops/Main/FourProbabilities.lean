/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.Extremes

/-!
# The compared theorem on four probabilities per direction

Assembles the compared theorem `four_probabilities` of the statement file, at equal weights, from
`QuantumLoops.Measure.Extremes`. The statement names `r₊`, `r₋`, `D` and the polarization `B` of
`q` by local definitions; they unfold to `Measure.rPlus`, `Measure.rMinus`, `Measure.fourPoint` and
`Measure.qPolarization`.

## Main results

* `QuantumLoops.Main.four_probabilities`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

open Challenge.EntangledLoops

namespace QuantumLoops.Main

/-- Four probabilities per direction at equal weights. With `r± = r((a ± v)/√2)`,
`D = 2r₊ + 2r₋ − r(a) − r(v)` and `B(a, v) = q(a + v) − q(a) − q(v)`: the identities
`D = (2/5)(2 Re⟪q a, q v⟫ + ‖B‖²)` and `r₋ − r₊ = −(2/5) Re⟪q a + q v, B⟫` for all `a`, `v`.
(a) At a unit zero `a` of `r` (`IsCoherent`), `D = (2/5)‖B‖²`, and an isometry `ι` from `ℂ¹⁶ = H₄,₂`
maps onto the vectors `v ⊥ a` with `D = 0`; on them `r₊ = r₋ = r(v)/4`, and `r₁₀(u) = 5 r±(a, ι u)`.
(b) At a unit maximizer `e`, `D = (1/15)‖v − τ_e v‖²` for `v ⊥ e`; the vectors `v ⊥ e` with `D = 0`
form a real subspace of dimension `26`, those with `τ_e v = v`; on it `F_e = (15/√2)(r₋ − r₊)`;
at `e₀`, `r₋ − r₊ = (2√3/5) N` on `J ∩ e₀⊥`. -/
theorem four_probabilities :
    let rp : Space 3 3 → Space 3 3 → ℝ := fun a v => rDet (((Real.sqrt 2 : ℂ)⁻¹) • (a + v))
    let rm : Space 3 3 → Space 3 3 → ℝ := fun a v => rDet (((Real.sqrt 2 : ℂ)⁻¹) • (a - v))
    let D : Space 3 3 → Space 3 3 → ℝ := fun a v => 2 * rp a v + 2 * rm a v - rDet a - rDet v
    let B : Space 3 3 → Space 3 3 → Space 3 3 := fun a v => qMap (a + v) - qMap a - qMap v
    (∀ a v, D a v = 2 / 5 * (2 * (⟪qMap a, qMap v⟫_ℂ).re + ‖B a v‖ ^ 2) ∧
      rm a v - rp a v = -(2 / 5) * (⟪qMap a + qMap v, B a v⟫_ℂ).re) ∧
    (∀ a, IsCoherent a → (∀ v, D a v = 2 / 5 * ‖B a v‖ ^ 2) ∧
      ∃ ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3, Module.finrank ℂ (LinearMap.range ι.toLinearMap) = 16 ∧
        (∀ v, v ∈ LinearMap.range ι.toLinearMap ↔ ⟪a, v⟫_ℂ = 0 ∧ D a v = 0) ∧
        (∀ v, v ∈ LinearMap.range ι.toLinearMap → rp a v = rDet v / 4 ∧ rm a v = rDet v / 4) ∧
        ∀ u, detectionProbability Pi10 u = 5 * rp a (ι u) ∧
          detectionProbability Pi10 u = 5 * rm a (ι u)) ∧
    (∀ e, ‖e‖ = 1 → rDet e = 2 / 15 →
      (∀ v, ⟪e, v⟫_ℂ = 0 → D e v = 1 / 15 * ‖v - tauE e v‖ ^ 2 ∧ (D e v = 0 ↔ tauE e v = v)) ∧
      (∃ W : Submodule ℝ (Space 3 3), Module.finrank ℝ W = 26 ∧
        ∀ v, v ∈ W ↔ ⟪e, v⟫_ℂ = 0 ∧ D e v = 0) ∧
      ∀ v, tauE e v = v → ⟪e, v⟫_ℂ = 0 →
        FE e v = ((15 / Real.sqrt 2 * (rm e v - rp e v) : ℝ) : ℂ)) ∧
    ∀ v, tauMap v = v → ⟪e0, v⟫_ℂ = 0 →
      ((rm e0 v - rp e0 v : ℝ) : ℂ) = ((2 * Real.sqrt 3 / 5 : ℝ) : ℂ) * Ncubic v := by
  intro rp rm D B
  refine ⟨fun a v => ⟨Measure.fourPoint_eq a v, Measure.rMinus_sub_rPlus a v⟩, ?_, ?_,
    fun v hv h0 => Measure.rMinus_sub_rPlus_e0_eq_Ncubic hv h0⟩
  · -- at a unit zero `a = ζ g E₁₁`, take `ι = g ∘ ι₀` of `Measure.restriction_fourPoint`
    intro a ha
    have hq : qMap a = 0 := ((Triangle.isCoherent_iff a).1 ha).2
    obtain ⟨ζ, hζ, g, hg, rfl⟩ := (Measure.Null.isCoherent_iff_orbit_E11 a).1 ha
    obtain ⟨hrange, -, hpm, h10⟩ := Measure.restriction_fourPoint hζ hg
    refine ⟨Measure.fourPoint_eq_of_qMap_eq_zero hq, g.toLinearIsometry.comp Square.iotaE11,
      ?_, fun v => ?_, fun v hv => ?_, h10⟩
    · rw [LinearMap.finrank_range_of_inj (g.toLinearIsometry.comp Square.iotaE11).injective,
        finrank_euclideanSpace]
      simp
    · rw [hrange, and_comm]
      exact and_congr_right fun _ =>
        (Measure.fourPoint_eq_zero_iff_of_qMap_eq_zero hq v).symm
    · obtain ⟨u, rfl⟩ := hv
      exact hpm u
  · intro e he hr
    obtain ⟨I, hI, hdim, -⟩ := Measure.exists_fourPoint_zero_set he hr
    refine ⟨fun v hv => ⟨Measure.fourPoint_maximizer he hr hv,
        Measure.fourPoint_maximizer_eq_zero_iff he hr hv⟩,
      ⟨LinearMap.range I.toLinearMap, hdim, fun v => ?_⟩,
      fun v hv h0 => Measure.FE_eq_rMinus_sub_rPlus he hr hv h0⟩
    change v ∈ Set.range I ↔ _
    rw [hI]
    rfl

end QuantumLoops.Main
