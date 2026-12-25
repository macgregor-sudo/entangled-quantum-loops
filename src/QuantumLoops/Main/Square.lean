/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Square.Optimal

/-!
# The compared theorem on the square

Assembles the clauses of the compared theorem `square` of the statement file from the library:
the projectors (`QuantumLoops.Square.Forms`: dimensions, `eq:square:r10`, the value `1/8`
of every `Π₈ ≤ E ≤ Π₁₁` on reversed states), the relation (`QuantumLoops.Square.Relation`:
`thm:relation`) and the optimal tests (`QuantumLoops.Square.Optimal`:
`thm:power` and `thm:optimal`) and the space (`QuantumLoops.Square.Space`: `thm:forms`).

## Main result

* `QuantumLoops.Main.square`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Main

/-- The square (`thm:forms`, `thm:optimal`, `thm:relation`,
`eq:square:r10`). The unambiguous space is the 11-dimensional span of the
eleven forms; the optimal power is `1/8`, attained by `Π₁₀`; an unambiguous test
is optimal exactly when `Π₈ ≤ E ≤ Π₁₁`, and each such test detects every reversed state with
probability `1/8`; `Π₁₁ − Π₈` detects nothing on reversed states; `det P − det R = ρ₁ρ₂`, and every
relation of degree at most two among the eleven forms is a multiple of `Γ₀`; the detection
probability of `Π₁₀` is `(‖P‖² + ‖R‖² + |ρ₁|² + |ρ₂|²)/2`. -/
theorem square :
    unambSpace 4 2 2 = formSpan forms11 ∧ Module.finrank ℂ (formSpan forms11) = 11 ∧
    pStar 4 2 2 = 1 / 8 ∧ IsUnambiguous Pi10 ∧ power Pi10 = 1 / 8 ∧
    (∀ E : Op 4 2 2, IsUnambiguous E → (power E = 1 / 8 ↔ Pi8 ≤ E ∧ E ≤ Pi11)) ∧
    (∀ E : Op 4 2 2, Pi8 ≤ E → E ≤ Pi11 → ∀ g i, detectionProbability E (revState i g) = 1 / 8) ∧
    (∀ g i, detectionProbability (Pi11 - Pi8) (revState i g) = 0) ∧
    (∀ x, (pForm x).det - (rForm x).det = rho1 x * rho2 x) ∧
    (∀ Γ : MvPolynomial Var11 ℂ, Γ.totalDegree ≤ 2 →
      (∀ x, MvPolynomial.eval (fun v => forms11 v x) Γ = 0) → ∃ c : ℂ, Γ = c • Gamma0) ∧
    (∀ x, detectionProbability Pi10 x =
      (frob (pForm x) + frob (rForm x) + ‖rho1 x‖ ^ 2 + ‖rho2 x‖ ^ 2) / 2) :=
  ⟨Square.unambSpace_four_two_two_eq, Square.finrank_formSpan_forms11, Square.pStar_eq_one_eighth,
    Square.isUnambiguous_Pi10, Square.power_Pi10, fun E hE => Square.power_eq_one_eighth_iff E hE,
    fun _ h1 h2 g i => Square.detectionProbability_revState_of_le h1 h2 i g,
    fun g i => Square.detectionProbability_Pi11_sub_Pi8_revState i g,
    Square.det_pForm_sub_det_rForm,
    fun Γ hΓ h => Square.eq_smul_Gamma0_of_eval_forms11 Γ hΓ h,
    Square.detectionProbability_Pi10⟩

end QuantumLoops.Main
