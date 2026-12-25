/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Count.Two
public import QuantumLoops.Count.TriangleK
public import QuantumLoops.Square.Forms

/-!
# The compared theorem on the classification of loops

Assembles the clauses of the compared theorem `classification` of the statement file from the
library: `thm:two` and the uselessness of one copy (`QuantumLoops.Count.Two`), and
`note:threshold` (`QuantumLoops.Count.TriangleK`). The two positivity inputs are
`p*(3, 3) > 0` (`QuantumLoops.Count.pStar_three_three_two_pos`) and `p*(4, 2) ≥ 1/8 > 0`, attained
by `Π₁₀` (`QuantumLoops.Square.pStar_pos`); `QuantumLoops.Count.pStar_two_pos_iff` uses both.

## Main results

* `QuantumLoops.Main.classification`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Main

/-- The classification (`thm:two` and `note:threshold`). For
`m ≥ 3` and `d ≥ 2`: some unambiguous two-copy test has positive power exactly on the triangle
`(3, 3)` and the square `(4, 2)`; on every other loop every unambiguous two-copy test detects no
reversed state; one copy never has positive power; on the triangle with `d` even no number of
copies has positive power, and with `d ≥ 3` odd the least number of copies with positive power is
`2d/3` if `3 ∣ d` and `d` otherwise. -/
theorem classification :
    (∀ m d : ℕ, 3 ≤ m → 2 ≤ d → (0 < pStar m d 2 ↔ (m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2))) ∧
    (∀ m d : ℕ, 3 ≤ m → 2 ≤ d → ¬((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2)) →
      ∀ E : Op m d 2, IsUnambiguous E → ∀ g i, detectionProbability E (revState i g) = 0) ∧
    (∀ m d : ℕ, 3 ≤ m → 2 ≤ d → pStar m d 1 = 0) ∧
    (∀ d : ℕ, 2 ≤ d → Even d → ∀ k, pStar 3 d k = 0) ∧
    (∀ d : ℕ, 3 ≤ d → Odd d → IsLeast {k | 0 < pStar 3 d k} (if 3 ∣ d then 2 * d / 3 else d)) :=
  ⟨fun _ _ hm hd => Count.pStar_two_pos_iff hm hd,
    Count.detectionProbability_revState_eq_zero, fun _ _ hm hd => Count.pStar_one_eq_zero hm hd,
    Count.pStar_triangle_eq_zero_of_even, Count.isLeast_pStar_triangle⟩

end QuantumLoops.Main
