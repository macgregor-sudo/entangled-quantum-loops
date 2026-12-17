/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Triangle.Space
public import QuantumLoops.Triangle.Q

/-!
# The splitting `Sym²H = ker Q ⊕ Π₂₇ Sym²H`

This is the orthogonal decomposition associated with the projector in `thm:optimal` (a). Inside `Sym²H`
(dimension `378`) the kernel of `Q` and the image `Π₂₇ Sym²H` are complementary, of dimensions `351` and `27`. Here `Q` is
`QuantumLoops.Triangle.Qlin`, whose coordinates pair a vector with the representing vectors of the
27 entries of `q`. Since `ker Q = ker Π₂₇` (`QuantumLoops.Triangle.ker_Pi27`) is the orthogonal
complement of the span `F` of those vectors, and `F = W₃,₃ ⊆ Sym²H`
(`QuantumLoops.Triangle.space_eq`), the splitting is the orthogonal decomposition of `Sym²H` along
`F`.

For the corresponding decomposition of quadratic forms under `E₆`, see J. M. Landsberg and
L. Manivel, *Series of Lie groups* (2004), §7, Proposition 7.1.

## Main results

* `QuantumLoops.Triangle.symSub_eq_ker_sup_image`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Triangle

/-- For the projector of `thm:optimal` (a), `Sym²H = ker Q ⊕ Π₂₇ Sym²H` with dimensions `378 = 351 + 27`.
Precisely: `Π₂₇ Sym²H` is the span `F` of the entries of `q`, which is `W₃,₃`; the kernel of `Q`
inside `Sym²H` and `F` together span `Sym²H` and meet only in `0`; and their dimensions are `351`
and `27`. -/
theorem symSub_eq_ker_sup_image :
    (symSub 3 3 2).map (Pi27 : Copies 3 3 2 →ₗ[ℂ] Copies 3 3 2) = formSpan qEntries ∧
      unambSpace 3 3 2 = formSpan qEntries ∧
      (LinearMap.ker Qlin ⊓ symSub 3 3 2) ⊔ formSpan qEntries = symSub 3 3 2 ∧
      Disjoint (LinearMap.ker Qlin ⊓ symSub 3 3 2) (formSpan qEntries) ∧
      Module.finrank ℂ (LinearMap.ker Qlin ⊓ symSub 3 3 2 : Submodule ℂ (Copies 3 3 2)) = 351 ∧
      Module.finrank ℂ (formSpan qEntries) = 27 ∧ Module.finrank ℂ (symSub 3 3 2) = 378 := by
  set F := formSpan qEntries with hFdef
  have hF : F ≤ symSub 3 3 2 := by
    rw [hFdef, ← space_eq]
    exact Core.unambSpace_le_symSub
  have hker : LinearMap.ker Qlin = Fᗮ := by
    rw [← ker_Pi27]
    exact Submodule.ker_starProjection F
  have hdim := Submodule.finrank_add_inf_finrank_orthogonal hF
  rw [finrank_formSpan_qEntries, Core.finrank_symSub_three_three_two] at hdim
  refine ⟨?_, space_eq, ?_, ?_, ?_, finrank_formSpan_qEntries,
    Core.finrank_symSub_three_three_two⟩
  · -- `Π₂₇` fixes `F ⊆ Sym²H` and maps everything into `F`
    apply le_antisymm
    · rintro _ ⟨v, -, rfl⟩
      exact F.starProjection_apply_mem v
    · intro v hv
      exact ⟨v, hF hv, F.starProjection_eq_self_iff.mpr hv⟩
  · rw [hker, sup_comm]
    exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hF
  · rw [hker]
    exact (Submodule.orthogonal_disjoint F).symm.mono_left inf_le_left
  · rw [hker]
    omega

end QuantumLoops.Triangle
