/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Triangle.Unique
public import QuantumLoops.Core.Copies

/-!
# The compared theorem on the triangle

Assembles the clauses of the compared theorem `triangle` of the statement file from the library:
`thm:optimal` (a) (`QuantumLoops.Triangle.Q` and `QuantumLoops.Triangle.Unique`),
`thm:forms` (`QuantumLoops.Triangle.Space`) and `dim Sym²(ℂ²⁷) = 378`
(`QuantumLoops.Core.Copies`).

## Main result

* `QuantumLoops.Main.triangle`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Main

/-- The triangle (`thm:forms` (b), `thm:power` and `thm:optimal` (a)).
`Π₂₇` is unambiguous and detects every reversed state with probability `16/135`; this is the optimal
power, and `Π₂₇` is the only unambiguous test attaining it. The unambiguous space `W` is the span of
the vectors of the 27 entries of `q`, of dimension 27 inside `Sym² H` of dimension
378, and the detection probability of `Π₂₇` is `r(x) = (2/5)‖q(x)‖²`. -/
theorem triangle :
    IsUnambiguous Pi27 ∧ (∀ g i, detectionProbability Pi27 (revState i g) = 16 / 135) ∧
    pStar 3 3 2 = 16 / 135 ∧
    (∀ E : Op 3 3 2, IsUnambiguous E → power E = 16 / 135 → E = Pi27) ∧
    unambSpace 3 3 2 = formSpan qEntries ∧
    Module.finrank ℂ (formSpan qEntries) = 27 ∧ Module.finrank ℂ (symSub 3 3 2) = 378 ∧
    (∀ x, rDet x = 2 / 5 * ‖qMap x‖ ^ 2) :=
  ⟨Triangle.isUnambiguous_Pi27, fun g i => Triangle.detectionProbability_Pi27_revState g i,
    Triangle.pStar_triangle, fun E hE hp => Triangle.eq_Pi27_of_power E hE hp, Triangle.space_eq,
    Triangle.finrank_formSpan_qEntries, Core.finrank_symSub_three_three_two, Triangle.rDet_eq⟩

end QuantumLoops.Main
