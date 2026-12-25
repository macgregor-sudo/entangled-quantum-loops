/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Triangle.Q

/-!
# Detecting holonomy on the triangle

`prop:wilson` of the paper. Let `V₀, V₁, V₂ ∈ SU(3)` be arbitrary links, whose
product (the holonomy) need not be `1`, and let `x = (V₀, V₁, V₂)/3` be the state with these links.
On `SU(3)` the adjugate is the inverse, so block `l` of `q(x)` is `(1/9)(Vₗ† − Vₗ₊₁Vₗ₊₂)`, of
squared norm `(1/81)(6 − 2 Re tr(VₗVₗ₊₁Vₗ₊₂))`. The three traces agree by cyclicity, so
`‖q(x)‖² = (2/9)(1 − 𝒲)` with `𝒲 = Re tr(V₀V₁V₂)/3` the Wilson value, and the detection
probability `(2/5)‖q(x)‖²` of `Π₂₇` is `(4/45)(1 − 𝒲)`.

## Main results

* `QuantumLoops.Outlook.norm_sq_qMap_loopState`: `‖q(x)‖² = (2/9)(1 − 𝒲)`.
* `QuantumLoops.Outlook.detectionProbability_Pi27_loopState` (`prop:wilson`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Outlook

/-! ## Matrices -/

/-- The squared Frobenius norm `∑ᵢⱼ |Aᵢⱼ|²` of a `3 × 3` matrix is `Re tr(A† A)`. -/
theorem sum_norm_sq_eq_re_trace (A : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ i, ∑ j, ‖A i j‖ ^ 2 = (star A * A).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- For `U U† = 1` and `P† P = 1` in `M₃(ℂ)`, `|U† − P|² = 6 − 2 Re tr(U P)`. -/
theorem sum_norm_sq_star_sub (U P : Matrix (Fin 3) (Fin 3) ℂ) (hU : U * star U = 1)
    (hP : star P * P = 1) :
    ∑ i, ∑ j, ‖(star U - P) i j‖ ^ 2 = 6 - 2 * (U * P).trace.re := by
  -- `(U − P†)(U† − P) = 2 − UP − (UP)†`
  have h : star (star U - P) * (star U - P) = 1 + 1 - U * P - star (U * P) := by
    rw [star_sub, star_star, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hU, hP, star_mul]
    abel
  rw [sum_norm_sq_eq_re_trace, h, Matrix.trace_sub, Matrix.trace_sub, Matrix.star_eq_conjTranspose,
    Matrix.trace_conjTranspose]
  simp [Matrix.trace_add, Matrix.trace_one]
  ring

/-! ## The state with special unitary links -/

/-- The state of the triangle with special unitary links `V` has blocks `Vₗ/3`. -/
theorem loopState_eq (V : Fin 3 → Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    loopState V = ofBlocks fun l => (1 / 3 : ℂ) • (V l : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h : ((Real.sqrt ((3 : ℕ) * (3 : ℕ)) : ℝ) : ℂ)⁻¹ = 1 / 3 := by
    rw [show ((3 : ℕ) : ℝ) * (3 : ℕ) = 3 * 3 by norm_num, Real.sqrt_mul_self (by norm_num)]
    norm_num
  rw [loopState, h]
  ext ⟨l, i, j⟩
  rfl

/-- Block `l` of `q(x)` for the state `x = (V₀, V₁, V₂)/3` is `(1/9)(Vₗ† − Vₗ₊₁Vₗ₊₂)`. -/
theorem block_qMap_loopState (V : Fin 3 → Matrix.specialUnitaryGroup (Fin 3) ℂ) (l : Fin 3) :
    block (qMap (loopState V)) l = (1 / 9 : ℂ) • (star (V l : Matrix (Fin 3) (Fin 3) ℂ) -
      (V (l + 1) : Matrix (Fin 3) (Fin 3) ℂ) * (V (l + 2) : Matrix (Fin 3) (Fin 3) ℂ)) := by
  -- On `SU(3)` the adjugate is the inverse: `adj(V/3) = (1/9) V†`.
  rw [Triangle.block_qMap, loopState_eq]
  simp only [Core.block_ofBlocks, Matrix.adjugate_smul, Fintype.card_fin, Triangle.su_adjugate,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
  norm_num

/-- `‖q(x)‖² = (2/9)(1 − 𝒲)` for the state `x = (V₀, V₁, V₂)/3` of the triangle, with
`𝒲 = Re tr(V₀V₁V₂)/3` the Wilson value. -/
theorem norm_sq_qMap_loopState (V : Fin 3 → Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    ‖qMap (loopState V)‖ ^ 2 = 2 / 9 * (1 - wilson V) := by
  set A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun l => (V l : Matrix (Fin 3) (Fin 3) ℂ) with hA
  -- each block has squared norm `(1/81)(6 − 2 Re tr(VₗVₗ₊₁Vₗ₊₂))`
  have hb : ∀ l : Fin 3, ∑ i, ∑ j, ‖block (qMap (loopState V)) l i j‖ ^ 2 =
      1 / 81 * (6 - 2 * (A l * (A (l + 1) * A (l + 2))).trace.re) := by
    intro l
    rw [block_qMap_loopState]
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [sum_norm_sq_star_sub _ _ (Triangle.su_mul_star (V l)) ?_]
    · simp only [hA]; norm_num
    · rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star (A (l + 1))),
        Triangle.su_star_mul, Matrix.one_mul, Triangle.su_star_mul]
  -- the three traces agree by cyclicity
  have h2 : (A 2 * (A 0 * A 1)).trace = (A 0 * (A 1 * A 2)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h1 : (A 1 * (A 2 * A 0)).trace = (A 0 * (A 1 * A 2)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, h2]
  have hw : wilson V = (A 0 * (A 1 * A 2)).trace.re / 3 := by
    simp [wilson, hA, List.ofFn_succ]
  rw [Triangle.norm_sq_eq_sum_blocks, Fin.sum_univ_three, hb, hb, hb, hw]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, h1, h2]
  ring

/-- `prop:wilson`: on the triangle, for special unitary links `V₀, V₁, V₂` with any
holonomy, `Π₂₇` detects the state with these links with probability `(4/45)(1 − 𝒲)`, where
`𝒲 = Re tr(V₀V₁V₂)/3` is the Wilson value. -/
theorem detectionProbability_Pi27_loopState (V : Fin 3 → Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    detectionProbability Pi27 (loopState V) = 4 / 45 * (1 - wilson V) := by
  -- the detection probability of `Π₂₇` is `r(x) = (2/5)‖q(x)‖²` (`thm:optimal`)
  change rDet (loopState V) = _
  rw [Triangle.rDet_eq, norm_sq_qMap_loopState]
  ring

end QuantumLoops.Outlook
