/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.Null

/-!
# The compared theorem on the unit zeros and the unit maximizers

Assembles the clauses of the compared theorem `theorem_B_null` of the statement file
(`thm:plane` (a) and (c), the stabilizer of `e₀` and the overlap bound) from
`QuantumLoops.Measure.Null`.

## Main result

* `QuantumLoops.Main.theorem_B_null`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Main

/-- The unit zeros (`IsCoherent`) and the unit maximizers of `r` (`thm:plane` (a) and (c),
`albert_real_form`).
(a) A vector satisfies `IsCoherent` iff it is a unit vector with `q(x) = 0`, iff it is a phase times
an element of compact `E₆` applied to `(E₁₁, 0, 0)`, iff it is a unit vector with `x^# = 0`. (b) On
unit vectors `r ≤ 2/15`, with equality exactly on the orbit of `e₀`; `albertC` is an injective real
linear map onto `J` sending the identity to `𝟏`, the Jordan product to `∘` and the trace form to
`⟪·,·⟫`; through it the stabilizer of `e₀` in compact `E₆` is the group of Jordan automorphisms
(compact `F₄`), each automorphism extending uniquely; a phase times an element of compact `E₆`
fixing the ray of `e₀` is a phase times an element fixing `e₀`, the phase being unique. (c) Every
unit vector has squared overlap `|⟪c, x⟫|²` at least `1/3` with some unit zero `c`, and all its
squared overlaps are at most `1/3` exactly when `r(x) = 2/15`. -/
theorem theorem_B_null :
    (∀ x, IsCoherent x ↔ ‖x‖ = 1 ∧ qMap x = 0) ∧
    (∀ x, IsCoherent x ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, x = ζ • g E11) ∧
    (∀ x, IsCoherent x ↔ ‖x‖ = 1 ∧ sharpMap x = 0) ∧
    (∀ x, ‖x‖ = 1 → rDet x ≤ 2 / 15) ∧
    (∀ x, ‖x‖ = 1 → (rDet x = 2 / 15 ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, x = ζ • g e0)) ∧
    Function.Injective albertC ∧ Set.range albertC = Jset ∧ albertC hermitianOne = one ∧
    (∀ a b, jmul (albertC a) (albertC b) = albertC (jordanMul a b)) ∧
    (∀ a b, ⟪albertC a, albertC b⟫_ℂ = (jordanTrace (jordanMul a b) : ℂ)) ∧
    (∀ g ∈ compactE6, g e0 = e0 → ∃ f : Hermitian3 ≃ₗ[ℝ] Hermitian3,
      (∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) ∧ ∀ y, g (albertC y) = albertC (f y)) ∧
    (∀ f : Hermitian3 ≃ₗ[ℝ] Hermitian3, (∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) →
      ∃! g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3,
        g ∈ compactE6 ∧ g e0 = e0 ∧ ∀ y, g (albertC y) = albertC (f y)) ∧
    (∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ g ∈ compactE6, (∃ c : ℂ, ζ • g e0 = c • e0) →
      ∃ ζ' : ℂ, ‖ζ'‖ = 1 ∧ ∃ h ∈ compactE6, h e0 = e0 ∧ ∀ x, ζ • g x = ζ' • h x) ∧
    (∀ (ζ ζ' : ℂ) (h h' : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3), ‖ζ‖ = 1 → ‖ζ'‖ = 1 → h ∈ compactE6 →
      h' ∈ compactE6 → h e0 = e0 → h' e0 = e0 → (∀ x, ζ • h x = ζ' • h' x) → ζ = ζ') ∧
    (∀ x, ‖x‖ = 1 → (∃ c, IsCoherent c ∧ 1 / 3 ≤ ‖⟪c, x⟫_ℂ‖ ^ 2) ∧
      ((∀ c, IsCoherent c → ‖⟪c, x⟫_ℂ‖ ^ 2 ≤ 1 / 3) ↔ rDet x = 2 / 15)) := by
  -- `albertC` is the map `albertCoord` of the library (an abbreviation)
  refine ⟨Triangle.isCoherent_iff, Measure.Null.isCoherent_iff_orbit_E11,
    Measure.Null.isCoherent_iff_sharpMap, fun x hx => Measure.Null.rDet_le hx,
    fun x hx => Measure.Null.rDet_eq_iff_orbit_e0 hx, ?_, ?_, ?_, ?_, ?_,
    Measure.Null.stab_e0_jordanAut, Measure.Null.jordanAut_extends_albertC,
    Measure.Null.ray_stab_e0, Measure.Null.phase_unique_of_stab_e0,
    fun x hx => ⟨Measure.Null.exists_overlap_ge hx, Measure.Null.overlap_le_iff hx⟩⟩
  · exact Measure.albertCoord_injective
  · exact Measure.range_albertCoord
  · exact Measure.albertCoord_one
  · exact Measure.jmul_albertCoord
  · exact Measure.inner_albertCoord

end QuantumLoops.Main
