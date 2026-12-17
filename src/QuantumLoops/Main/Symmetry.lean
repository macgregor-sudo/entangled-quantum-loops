/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.Symmetry

/-!
# The compared theorem on the unitaries preserving the detection probability

Assembles the compared theorem `symmetry` of the statement file (`thm:symmetry`) from
`QuantumLoops.Measure.Symmetry`.

## Main results

* `QuantumLoops.Main.symmetry`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Challenge.EntangledLoops

namespace QuantumLoops.Main

/-- The unitaries preserving the detection probability (`thm:symmetry`). A unitary `V` of
`ℂ²⁷` satisfies `r(V x) = r(x)` for every unit vector `x` if and only if `V = ζ g` with `|ζ| = 1`
and `g` in compact `E₆`. -/
theorem symmetry (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) :
    (∀ x, ‖x‖ = 1 → rDet (V x) = rDet x) ↔
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, ∀ x, V x = ζ • g x :=
  Measure.rDet_map_unit_iff_exists_phase V

end QuantumLoops.Main
