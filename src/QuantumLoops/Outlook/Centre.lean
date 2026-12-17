/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Outlook.Holonomy
public import QuantumLoops.Measure.Null

/-!
# Central holonomy on the triangle (the central holonomy example)

Let `ω` be a primitive cube root of unity. A triangle configuration `V ∈ SU(3)³` whose holonomy
`V₀V₁V₂` is the central element `ωI` has Wilson value `𝒲 = Re tr(ωI)/3 = Re ω = −1/2`. By
`prop:wilson` (`QuantumLoops.Outlook.detectionProbability_Pi27_loopState`), `Π₂₇`
detects the loop state `x = (V₀, V₁, V₂)/3` with probability `(4/45)(3/2) = 2/15`, the maximum of
`r` on unit vectors (`QuantumLoops.Measure.Null.rDet_le`). So `x` is a unit maximizer of `r`, and
by the zero and maximum classification (`QuantumLoops.Measure.Null.rDet_eq_iff_orbit_e0`) it lies in the orbit of
`e₀` under the phases and compact `E₆`. Both central elements `ωI` and `ω²I` are covered, since
`ω²` is also a primitive cube root of unity. The configuration `(ωI, I, I)` is an example.

## Main results

* `QuantumLoops.Outlook.re_eq_of_isPrimitiveRoot_three`: `Re ω = −1/2`.
* `QuantumLoops.Outlook.central_holonomy` (the central holonomy example).
* `QuantumLoops.Outlook.centreConfig`, `QuantumLoops.Outlook.central_holonomy_example`: the
  configuration `(ωI, I, I)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Outlook

/-- A primitive cube root of unity has real part `−1/2`. -/
theorem re_eq_of_isPrimitiveRoot_three {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : ω.re = -1 / 2 := by
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have h1 : ω ≠ 1 := hω.ne_one (by norm_num)
  -- `ω² + ω + 1 = 0`, from `(ω − 1)(ω² + ω + 1) = ω³ − 1 = 0`
  have hq : ω ^ 2 + ω + 1 = 0 := by
    have h : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h3
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h1)
  have hre := congrArg Complex.re hq
  have him := congrArg Complex.im hq
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
    Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im] at hre him
  have h2 : ω.im * (2 * ω.re + 1) = 0 := by linear_combination him
  rcases mul_eq_zero.mp h2 with h | h
  · rw [h] at hre
    nlinarith [sq_nonneg (ω.re + 1 / 2)]
  · linarith

/-- The central holonomy example. Let `ω` be a primitive cube root of unity and `V ∈ SU(3)³` a triangle
configuration with central holonomy `V₀V₁V₂ = ωI`. Then `𝒲 = −1/2`, `Π₂₇` detects the loop state
`x = (V₀, V₁, V₂)/3` with probability `2/15`, and `x` is a unit maximizer of `r`: `‖x‖ = 1`,
`r(x) = 2/15`, the maximum of `r` on unit vectors, and `x` lies in the orbit of `e₀` under the
phases and compact `E₆` (the zero and maximum classification). -/
theorem central_holonomy {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (V : Fin 3 → Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hV : (List.ofFn fun l => (V l : Matrix (Fin 3) (Fin 3) ℂ)).prod = ω • 1) :
    wilson V = -1 / 2 ∧ detectionProbability Pi27 (loopState V) = 2 / 15 ∧
      ‖loopState V‖ = 1 ∧ rDet (loopState V) = 2 / 15 ∧
      (∀ y : Space 3 3, ‖y‖ = 1 → rDet y ≤ rDet (loopState V)) ∧
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, loopState V = ζ • g e0 := by
  have hW : wilson V = -1 / 2 := by
    rw [wilson, hV, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Complex.mul_re, Nat.cast_ofNat, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, sub_zero, re_eq_of_isPrimitiveRoot_three hω]
    norm_num
  have hdet : detectionProbability Pi27 (loopState V) = 2 / 15 := by
    rw [detectionProbability_Pi27_loopState, hW]
    norm_num
  have hn : ‖loopState V‖ = 1 := Core.norm_loopState (by norm_num) (by norm_num) V
  have hr : rDet (loopState V) = 2 / 15 := hdet
  refine ⟨hW, hdet, hn, hr, fun y hy => hr ▸ Measure.Null.rDet_le hy, ?_⟩
  exact (Measure.Null.rDet_eq_iff_orbit_e0 hn).mp hr

/-- The central element `ωI` of `SU(3)`, for a primitive cube root of unity `ω`. -/
def centralSU {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  ⟨ω • 1, by
    have hn : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω.pow_eq_one (by norm_num)
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, Matrix.one_mul,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
      simp
    · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hω.pow_eq_one]⟩

/-- The central-holonomy example `(ωI, I, I)`. -/
def centreConfig {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : Fin 3 → Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  ![centralSU hω, 1, 1]

/-- The central holonomy example, the example: the configuration `(ωI, I, I)` has holonomy `ωI`, so its
loop state `(ωI, I, I)/3` has `𝒲 = −1/2`, detection probability `2/15` under `Π₂₇`, and is a unit
maximizer of `r`. -/
theorem central_holonomy_example {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    wilson (centreConfig hω) = -1 / 2 ∧
      detectionProbability Pi27 (loopState (centreConfig hω)) = 2 / 15 ∧
      ‖loopState (centreConfig hω)‖ = 1 ∧ rDet (loopState (centreConfig hω)) = 2 / 15 ∧
      (∀ y : Space 3 3, ‖y‖ = 1 → rDet y ≤ rDet (loopState (centreConfig hω))) ∧
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, loopState (centreConfig hω) = ζ • g e0 := by
  refine central_holonomy hω _ ?_
  simp [centreConfig, centralSU, List.ofFn_succ]
