/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Triangle.Unique

/-!
# Uniqueness from two links, and why one link does not suffice

Reversals of two distinct links suffice for the uniqueness in `thm:optimal` (a). A single reversed
link admits a different unambiguous test with the same detection probability.

* Two links suffice (`eq_Pi27_of_two_links`, `two_links_iff_eq_Pi27`): `Π₂₇` is the only unambiguous
  two-copy test whose detection probability is at least `16/135` on every reversal of link 1 or
  link 2. The proof is that of `lem:tests` with `L` spanned by the projections of these
  reversed states: `D = Π₂₇ − E ≥ 0` vanishes on every such `(revState i g)^{⊗2}`, hence on the
  vectors `Π₂₇ (revState i g)^{⊗2} = (2/5) Q† q(revState i g)`, which span the range `Q† ℂ²⁷` of
  `Π₂₇` because the vectors `q(revState i g)`, `i = 0, 1`, span `ℂ²⁷`
  (`span_qMap_revState_two_links`).
* One link does not (`Pi18`): with `K` the orthogonal projector of `ℂ²⁷` onto
  `0 ⊕ M₃(ℂ) ⊕ M₃(ℂ)` (`linksTwoThree`), the test `(2/5) Q† K Q` is the projector onto
  `Q†(0 ⊕ M₃(ℂ) ⊕ M₃(ℂ))` (`Pi18_apply`), of rank `18` (`finrank_linksTwoThree_map`), lies below
  `Π₂₇` (`Pi18_le_Pi27`), is unambiguous (`isUnambiguous_Pi18`), differs from `Π₂₇`
  (`Pi18_ne_Pi27`), and has detection probability `16/135` on every `revState 0 g`
  (`detectionProbability_Pi18_revState_zero`), by `thm:power`.

## Conventions

Links are indexed by `Fin 3`. Links 1 and 2 have the indices `0` and `1`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops QuantumLoops.Core QuantumLoops.Loops

namespace QuantumLoops.Triangle

/-! ## Two links -/

/-- An unambiguous two-copy test on the triangle whose detection
probability is at least `16/135` on every reversal of link 1 or link 2 (`Fin` indices `0, 1`) is
`Π₂₇`. -/
theorem eq_Pi27_of_two_links (E : Op 3 3 2) (hE : IsUnambiguous E)
    (h : ∀ (g : Frames 3 3) (i : Fin 3), i ≠ 2 → 16 / 135 ≤ detectionProbability E (revState i g)) :
    E = Pi27 := by
  have h0 : 0 ≤ E := hE.1.1
  have hle : E ≤ Pi27 := by
    have := ((isUnambiguous_iff E).mp hE).2
    rwa [unambProj_eq_Pi27] at this
  have hD0 : 0 ≤ Pi27 - E := sub_nonneg.mpr hle
  -- `D = Π₂₇ − E` has zero expectation, hence vanishes, on the reversals of links 1 and 2.
  have hDt : ∀ (g : Frames 3 3) (i : Fin 3), i ≠ 2 → (Pi27 - E) (tpow 2 (revState i g)) = 0 := by
    intro g i hi
    apply QuantumLoops.Tools.apply_eq_zero_of_re_inner_eq_zero hD0
    have hlow := h g i hi
    have hup := QuantumLoops.Tools.re_inner_le_of_le hle (tpow 2 (revState i g))
    have heq := detectionProbability_Pi27_revState g i
    unfold detectionProbability at hlow heq
    rw [sub_apply, inner_sub_right, Complex.sub_re]
    linarith
  -- `E Π₂₇ = E`, so `D Π₂₇ = D`.
  have hEP : ∀ v, E (Pi27 v) = E v := fun v => by
    rw [← ContinuousLinearMap.comp_apply]
    exact congrArg (fun T : Op 3 3 2 => T v)
      (QuantumLoops.Tools.comp_starProjection_of_le (formSpan qEntries) h0 hle)
  have hPP : ∀ v, Pi27 (Pi27 v) = Pi27 v := fun v =>
    (formSpan qEntries).starProjection_eq_self_iff.mpr
      ((formSpan qEntries).starProjection_apply_mem v)
  have hDP : ∀ v, (Pi27 - E) (Pi27 v) = (Pi27 - E) v := fun v => by
    rw [sub_apply, sub_apply, hPP, hEP]
  -- So `D Q†` vanishes on every `q(revState i g)`, `i = 0, 1`, hence on their span, which is `ℂ²⁷`.
  set Lm : Space 3 3 →ₗ[ℂ] Copies 3 3 2 := ((Pi27 - E : Op 3 3 2) : Copies 3 3 2 →ₗ[ℂ] Copies 3 3 2) ∘ₗ Qadj
  have hgen : ∀ (g : Frames 3 3) (i : Fin 3), i ≠ 2 → Lm (qMap (revState i g)) = 0 := by
    intro g i hi
    have h1 : Qadj (qMap (revState i g)) = (5 / 2 : ℂ) • Pi27 (tpow 2 (revState i g)) := by
      rw [Pi27_apply, Qlin_tpow, smul_smul]; norm_num
    simp only [Lm, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, h1, map_smul, hDP,
      hDt g i hi, smul_zero]
  have hker : (⊤ : Submodule ℂ (Space 3 3)) ≤ LinearMap.ker Lm := by
    rw [← span_qMap_revState_two_links]
    refine sup_le ?_ ?_ <;> rw [Submodule.span_le] <;> rintro _ ⟨g, rfl⟩
    · exact hgen g 0 (by decide)
    · exact hgen g 1 (by decide)
  -- Every `Π₂₇ v` lies in the range of `Q†`, so `D v = D Π₂₇ v = 0`.
  have hD : Pi27 - E = 0 := by
    ext1 v
    rw [← hDP]
    have hmem : Pi27 v ∈ LinearMap.range Qadj := by
      rw [range_Qadj, ← formSpan_qEntries]
      exact (formSpan qEntries).starProjection_apply_mem v
    obtain ⟨y, hy⟩ := hmem
    rw [← hy]
    exact hker Submodule.mem_top
  exact (sub_eq_zero.mp hD).symm

/-- An unambiguous two-copy test on the
triangle has detection probability at least `16/135` on every reversal of link 1 or link 2 if and
only if it is `Π₂₇`. -/
theorem two_links_iff_eq_Pi27 (E : Op 3 3 2) (hE : IsUnambiguous E) :
    (∀ (g : Frames 3 3) (i : Fin 3), i ≠ 2 → 16 / 135 ≤ detectionProbability E (revState i g)) ↔
      E = Pi27 :=
  ⟨eq_Pi27_of_two_links E hE, by
    rintro rfl g i _
    rw [detectionProbability_Pi27_revState]⟩

/-! ## One link: the rank-18 test -/

/-- Block `0` of a vector of `ℂ²⁷`, as a linear map. -/
def blockZero : Space 3 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun y := block y 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The subspace `0 ⊕ M₃(ℂ) ⊕ M₃(ℂ)` of `ℂ²⁷`: vectors whose first block vanishes. -/
def linksTwoThree : Submodule ℂ (Space 3 3) := LinearMap.ker blockZero

/-- The test `(2/5) Q† K Q` is the orthogonal projector onto `Q†(0 ⊕ M₃(ℂ) ⊕ M₃(ℂ))`. -/
def Pi18 : Op 3 3 2 := (linksTwoThree.map Qadj).starProjection

/-- `dim (0 ⊕ M₃(ℂ) ⊕ M₃(ℂ)) = 18`. -/
theorem finrank_linksTwoThree : Module.finrank ℂ linksTwoThree = 18 := by
  -- rank–nullity for the surjective map `y ↦ y₀` onto `M₃(ℂ)`
  have hsurj : LinearMap.range blockZero = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro M
    exact ⟨ofBlocks ![M, 0, 0], rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker blockZero
  rw [hsurj, finrank_top, Module.finrank_matrix, finrank_euclideanSpace] at h
  simp only [Fintype.card_fin, Fintype.card_prod, Module.finrank_self] at h
  rw [linksTwoThree]
  omega

/-- The test `Pi18` has rank `18`: `dim Q†(0 ⊕ M₃(ℂ) ⊕ M₃(ℂ)) = 18`. -/
theorem finrank_linksTwoThree_map : Module.finrank ℂ (linksTwoThree.map Qadj) = 18 := by
  rw [← (Submodule.equivMapOfInjective Qadj Qadj_injective linksTwoThree).finrank_eq,
    finrank_linksTwoThree]

/-- With `K` the orthogonal projector onto `0 ⊕ M₃(ℂ) ⊕ M₃(ℂ)`, the projector
onto `Q†(0 ⊕ M₃(ℂ) ⊕ M₃(ℂ))` is `(2/5) Q† K Q`. -/
theorem Pi18_apply (v : Copies 3 3 2) :
    Pi18 v = (2 / 5 : ℂ) • Qadj (linksTwoThree.starProjection (Qlin v)) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [← map_smul]
    exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (linksTwoThree.starProjection_apply_mem _))
  · rintro _ ⟨k, hk, rfl⟩
    rw [← inner_conj_symm]
    -- `⟪Q† k, v − (2/5) Q† K Q v⟫ = ⟪k, Q v⟫ − ⟪k, K Q v⟫ = 0` for `k ∈ K`.
    have hK : ⟪k, linksTwoThree.starProjection (Qlin v)⟫_ℂ = ⟪k, Qlin v⟫_ℂ := by
      rw [← Submodule.inner_starProjection_left_eq_right,
        linksTwoThree.starProjection_eq_self_iff.mpr hk]
    have h : ⟪Qadj k, v - (2 / 5 : ℂ) • Qadj (linksTwoThree.starProjection (Qlin v))⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, inner_Qadj_left, inner_Qadj_left, Qlin_Qadj,
        inner_smul_right, hK]
      ring
    rw [h, map_zero]

/-- The rank-18 test lies below `Π₂₇`. -/
theorem Pi18_le_Pi27 : Pi18 ≤ Pi27 := by
  refine Submodule.starProjection_le_starProjection_iff.mpr ?_
  rw [formSpan_qEntries, ← range_Qadj]
  exact LinearMap.map_le_range

/-- The rank-18 test is unambiguous. -/
theorem isUnambiguous_Pi18 : IsUnambiguous Pi18 := by
  refine (isUnambiguous_iff _).mpr ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.IsPositive.of_isStarProjection isStarProjection_starProjection), ?_⟩
  rw [unambProj_eq_Pi27]
  exact Pi18_le_Pi27

/-- The rank-18 test is not `Π₂₇`. -/
theorem Pi18_ne_Pi27 : Pi18 ≠ Pi27 := by
  intro h
  have hS : linksTwoThree.map Qadj = formSpan qEntries := Submodule.starProjection_inj.mp h
  have := finrank_formSpan_qEntries
  rw [← hS, finrank_linksTwoThree_map] at this
  norm_num at this

/-- The rank-18 test detects every reversal `revState 0 g` of the first link with
probability `16/135`. -/
theorem detectionProbability_Pi18_revState_zero (g : Frames 3 3) :
    detectionProbability Pi18 (revState 0 g) = 16 / 135 := by
  -- `q(revState 0 g)` has first block zero, so `K` fixes it and `Π₁₈` agrees with `Π₂₇` on
  -- `(revState 0 g)^{⊗2}`.
  have hq : qMap (revState 0 g) ∈ linksTwoThree := by
    change block (qMap (revState 0 g)) 0 = 0
    rw [block_qMap_revState]
    simp
  have h : Pi18 (tpow 2 (revState 0 g)) = Pi27 (tpow 2 (revState 0 g)) := by
    rw [Pi18_apply, Pi27_apply, Qlin_tpow, linksTwoThree.starProjection_eq_self_iff.mpr hq]
  rw [← detectionProbability_Pi27_revState g 0]
  unfold detectionProbability
  rw [h]

end QuantumLoops.Triangle
