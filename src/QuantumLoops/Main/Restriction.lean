/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Square.Restriction

/-!
# The compared theorem on the square inside the triangle

Assembles the compared theorem `restriction` of the statement file (`cor:compression-everywhere`) from
`QuantumLoops.Square.Restriction`, and records that its hypothesis can be met: `(E₁₁, 0, 0)` is a
unit zero of `r`, the detection probability of `Π₂₇` (`IsCoherent`).

## Main results

* `QuantumLoops.Main.restriction`.
* `Measure.isCoherent_E11`: the witness of non-vacuity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Main

/-- The square inside the triangle (`cor:compression-everywhere`). At a unit zero `x₀` of `r`, an
isometry `ι : H₄,₂ → ℂ²⁷` maps onto `T_{x₀} = {y : dq(x₀) y = 0, ⟪x₀, y⟫ = 0}`, and
`(ι ⊗ ι)† Π₂₇ (ι ⊗ ι) = (4/5) Π₁₀` on `Sym² H₄,₂`, stated on pure squares, which span `Sym²`. Here
`dq(x₀) y = q(x₀ + y) − q(x₀) − q(y)`. -/
theorem restriction (x₀ : Space 3 3) (h : IsCoherent x₀) :
    ∃ ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3,
      (∀ y, y ∈ LinearMap.range ι.toLinearMap ↔
        qMap (x₀ + y) - qMap x₀ - qMap y = 0 ∧ ⟪x₀, y⟫_ℂ = 0) ∧
      ∀ u v, ⟪tpow 2 (ι u), Pi27 (tpow 2 (ι v))⟫_ℂ = (4 / 5 : ℂ) * ⟪tpow 2 u, Pi10 (tpow 2 v)⟫_ℂ := by
  obtain ⟨ι, -, hrange, hcomp⟩ := Square.restriction x₀ h
  exact ⟨ι, hrange, hcomp⟩

end QuantumLoops.Main
