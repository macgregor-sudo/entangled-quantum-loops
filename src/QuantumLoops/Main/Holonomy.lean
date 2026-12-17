/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Outlook.Holonomy
public import QuantumLoops.Square.Forms
public import QuantumLoops.Count.Two

/-!
# The compared theorem on holonomy

Assembles the three clauses of the compared theorem `holonomy` of the statement file
(`prop:wilson`) from the library: (a) on the triangle from
`QuantumLoops.Outlook.Holonomy`, (b) on the square from `QuantumLoops.Square.Forms`, and (c) on
every other loop from `QuantumLoops.Count.Two`.

## Main result

* `QuantumLoops.Main.holonomy`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Main

/-- Detecting holonomy (`prop:wilson`). For a loop state with arbitrary special unitary
links `V` and Wilson value `𝒲 = Re tr(V₁ ⋯ V_m)/d`: on the triangle `Π₂₇` detects with
probability `(4/45)(1 − 𝒲)`; on the square every `E` with `Π₈ ≤ E ≤ Π₁₁` detects with
probability `(1/16)(1 − 𝒲)`; on every other loop with `m ≥ 3`, every unambiguous two-copy test
annihilates the loop state. -/
theorem holonomy :
    (∀ V : Fin 3 → Matrix.specialUnitaryGroup (Fin 3) ℂ,
      detectionProbability Pi27 (loopState V) = 4 / 45 * (1 - wilson V)) ∧
    (∀ (V : Fin 4 → Matrix.specialUnitaryGroup (Fin 2) ℂ) (E : Op 4 2 2), Pi8 ≤ E → E ≤ Pi11 →
      detectionProbability E (loopState V) = 1 / 16 * (1 - wilson V)) ∧
    (∀ m d : ℕ, 3 ≤ m → ¬((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2)) →
      ∀ (V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ) (E : Op m d 2), IsUnambiguous E →
        E (tpow 2 (loopState V)) = 0) :=
  ⟨Outlook.detectionProbability_Pi27_loopState,
    fun V _ h1 h2 => Square.detectionProbability_loopState_of_le V h1 h2,
    Count.apply_tpow_loopState_eq_zero⟩

end QuantumLoops.Main
