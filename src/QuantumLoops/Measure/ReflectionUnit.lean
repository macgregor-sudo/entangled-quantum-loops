/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.Real

/-!
# The reflection of a unit zero has unit length (`thm:reflection`)

The first clause of `thm:reflection`: for a unit vector `e` and a unit vector `c`, with
`α = ⟪e, c⟫`, the vector `c − 2αe = (1 − 2ee†)c` has unit length, since `1 − 2ee†` is unitary:
`‖c − 2αe‖² = ‖c‖² − 4|α|² + 4|α|² = 1`. In particular this holds for a unit maximizer `e` of `r`
and a unit zero `c`.

## Main results

* `QuantumLoops.Measure.norm_sub_two_inner_smul`: the general identity.
* `QuantumLoops.Measure.reflection_e_unit` (`thm:reflection`, unit length).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate

open Challenge.EntangledLoops

namespace QuantumLoops.Measure

/-- For unit vectors `e` and `c` of a complex inner product space, `c − 2⟪e, c⟫ e` is a unit
vector: the reflection `1 − 2ee†` is unitary. -/
theorem norm_sub_two_inner_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e c : E} (he : ‖e‖ = 1) (hc : ‖c‖ = 1) : ‖c - (2 * ⟪e, c⟫_ℂ) • e‖ = 1 := by
  set α : ℂ := ⟪e, c⟫_ℂ with hα
  -- `⟪c, 2αe⟫ = 2α conj α = 2|α|²`
  have h1 : ⟪c, (2 * α) • e⟫_ℂ = ((2 * ‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm c e, ← hα, mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have h2 : ‖(2 * α) • e‖ = 2 * ‖α‖ := by
    rw [norm_smul, he, mul_one, norm_mul]
    norm_num
  have h : ‖c - (2 * α) • e‖ ^ 2 = 1 := by
    have hre : RCLike.re (((2 * ‖α‖ ^ 2 : ℝ)) : ℂ) = 2 * ‖α‖ ^ 2 := Complex.ofReal_re _
    rw [@norm_sub_sq ℂ, h1, hre, h2, hc]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- `thm:reflection`, first clause. For any unit vector `e` (in particular a unit maximizer
of `r`) and a unit zero `c`, put `α = ⟪e, c⟫`. The reflection of `c` in the hyperplane orthogonal to
`e` is the unit vector `c − 2αe`. -/
theorem reflection_e_unit {e : Space 3 3} (he : ‖e‖ = 1) {c : Space 3 3} (hc : IsCoherent c) :
    ‖c - (2 * ⟪e, c⟫_ℂ) • e‖ = 1 :=
  norm_sub_two_inner_smul he hc.1

end QuantumLoops.Measure
