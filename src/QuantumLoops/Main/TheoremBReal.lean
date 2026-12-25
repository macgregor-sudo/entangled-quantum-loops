/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.Real

/-!
# The compared theorem on the real form at a unit maximizer

Assembles the clauses of the compared theorem `theorem_B_real` of the statement file
(the real form at `e` and `thm:reflection`) from the library: the pairing laws and the base-point
identities (`QuantumLoops.Measure.Transport`), the clauses at a unit maximizer
(`QuantumLoops.Measure.Real`) and `F_{e₀} = 3√6 N` (`QuantumLoops.Measure.RealBase`).

## Main result

* `QuantumLoops.Main.theorem_B_real`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Main

/-- The real form and `thm:reflection`, at a unit vector `e` with `r(e) = 2/15`. (a) The
pairing law of `τ_e`; `τ_e` is additive, conjugate linear, isometric, an involution, fixes `e`,
preserves `r`, and its fixed space is invariant under the vector stabilizer of `e`; `τ_{e₀} = τ`.
(b) The pairing law of `x^{#_e}`; `x^{#_{e₀}} = x^#` and `∘_{e₀} = ∘`; the fixed space of `τ_e`
with `∘_e` is the Albert algebra (identity element, trace, product); its idempotents of trace one
are the unit zeros `c` of `r` with `⟪e, c⟫ = 1/√3`, equivalently the unit zeros `c` fixed by `τ_e`
with `⟪e, c⟫ > 0`.
(c) The unit zeros `c` with `|⟪e, c⟫|² = 1/3` exist, and their rays form one orbit of the vector
stabilizer of `e`. (d) The formula for `r(cos θ e + sin θ y)`, the range `[−1, 1]` of `F_e`,
`F_{e₀} = 3√6 N` on `J ∩ e₀⊥`, and `F_e` on `J_e ∩ e⊥` is Cartan's cubic with scale `√6`.
(e) The reflection `r(c − 2αe) = (8/15)|α|²(1 − |α|²)`, largest value `16/135` exactly at
`|α|² = 1/3`. -/
theorem theorem_B_real (e : Space 3 3) (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) :
    (∀ w z, ⟪tauE e w, z⟫_ℂ = trE e w * trE e z - 5 * ⟪tpow 2 (oneE e), Pi27 (symTensor w z)⟫_ℂ) ∧
    (∀ w z, tauE e (w + z) = tauE e w + tauE e z) ∧
    (∀ (c : ℂ) w, tauE e (c • w) = star c • tauE e w) ∧
    (∀ w, ‖tauE e w‖ = ‖w‖) ∧ (∀ w, tauE e (tauE e w) = w) ∧ tauE e e = e ∧
    (∀ x, rDet (tauE e x) = rDet x) ∧
    (∀ g ∈ compactE6, g e = e → ∀ x, tauE e x = x → tauE e (g x) = g x) ∧
    (∀ w, tauE e0 w = tauMap w) ∧
    (∀ x z, ⟪z, sharpE e x⟫_ℂ = (5 / 2 : ℂ) * ⟪z, oneE e⟫_ℂ * ⟪tpow 2 (oneE e), Pi27 (tpow 2 x)⟫_ℂ
      - 5 * ⟪symTensor (oneE e) z, Pi27 (tpow 2 x)⟫_ℂ) ∧
    (∀ x, sharpE e0 x = sharpMap x) ∧ (∀ x y, jmulE e0 x y = jmul x y) ∧
    (∃ Φ : Space 3 3 →ₗ[ℝ] Hermitian3, Set.BijOn Φ {x | tauE e x = x} Set.univ ∧
      Φ (oneE e) = hermitianOne ∧
      (∀ x y, tauE e x = x → tauE e y = y → tauE e (jmulE e x y) = jmulE e x y) ∧
      (∀ x, tauE e x = x → trE e x = (jordanTrace (Φ x) : ℂ)) ∧
      ∀ x y, tauE e x = x → tauE e y = y → Φ (jmulE e x y) = jordanMul (Φ x) (Φ y)) ∧
    (∀ c, (tauE e c = c ∧ jmulE e c c = c ∧ trE e c = 1) ↔
      (IsCoherent c ∧ ⟪e, c⟫_ℂ = (Real.sqrt 3 : ℂ)⁻¹)) ∧
    (∀ c, (IsCoherent c ∧ ⟪e, c⟫_ℂ = (Real.sqrt 3 : ℂ)⁻¹) ↔
      (IsCoherent c ∧ tauE e c = c ∧ 0 < (⟪e, c⟫_ℂ).re ∧ (⟪e, c⟫_ℂ).im = 0)) ∧
    (∃ c, IsCoherent c ∧ ‖⟪e, c⟫_ℂ‖ ^ 2 = 1 / 3) ∧
    (∀ c c', IsCoherent c → IsCoherent c' → ‖⟪e, c⟫_ℂ‖ ^ 2 = 1 / 3 → ‖⟪e, c'⟫_ℂ‖ ^ 2 = 1 / 3 →
      ∃ g ∈ compactE6, g e = e ∧ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ g c = ζ • c') ∧
    (∀ y, tauE e y = y → ⟪e, y⟫_ℂ = 0 → ‖y‖ = 1 → (FE e y).im = 0 ∧ ∀ θ : ℝ,
      rDet ((Real.cos θ : ℂ) • e + (Real.sin θ : ℂ) • y) =
        2 / 5 * (Real.cos θ ^ 4 / 3 + Real.sin θ ^ 4 / 4
          - Real.sqrt 2 / 3 * Real.cos θ * Real.sin θ ^ 3 * (FE e y).re)) ∧
    ((fun y => (FE e y).re) '' {y | tauE e y = y ∧ ⟪e, y⟫_ℂ = 0 ∧ ‖y‖ = 1} = Set.Icc (-1) 1) ∧
    (∀ y : J0, FE e0 y = 3 * Real.sqrt 6 * Ncubic y) ∧
    (∃ I : J0 →ₗᵢ[ℝ] Space 3 3, Set.range I = {x | tauE e x = x ∧ ⟪e, x⟫_ℂ = 0} ∧
      AlbertCartanForm (fun y : J0 => (FE e (I y)).re) (Real.sqrt 6)) ∧
    (∀ c, IsCoherent c →
      rDet (c - (2 * ⟪e, c⟫_ℂ) • e) = 8 / 15 * ‖⟪e, c⟫_ℂ‖ ^ 2 * (1 - ‖⟪e, c⟫_ℂ‖ ^ 2)) ∧
    IsGreatest ((fun c => rDet (c - (2 * ⟪e, c⟫_ℂ) • e)) '' {c | IsCoherent c}) (16 / 135) ∧
    (∀ c, IsCoherent c →
      (rDet (c - (2 * ⟪e, c⟫_ℂ) • e) = 16 / 135 ↔ ‖⟪e, c⟫_ℂ‖ ^ 2 = 1 / 3)) :=
  ⟨Measure.inner_tauE e, Measure.tauE_add e, Measure.tauE_smul e, Measure.norm_tauE he hr,
    Measure.tauE_tauE he hr, Measure.tauE_self he hr, Measure.rDet_tauE he hr,
    Measure.tauE_map_of_stab he hr, Measure.tauE_e0, fun x z => Measure.inner_sharpE e x z,
    Measure.sharpE_e0, Measure.jmulE_e0, Measure.albert_real_form_e he hr,
    Measure.idempotent_iff_coherent_e he hr, Measure.coherent_overlap_iff_e he hr,
    Measure.exists_coherent_overlap_e he hr, Measure.coherent_overlap_transitive_e he hr,
    Measure.FE_angular_e he hr, Measure.image_FE_e he hr, fun y => Measure.FE_e0_eq y,
    Measure.albertCartanForm_e he hr, Measure.reflection_e he hr⟩

end QuantumLoops.Main
