/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Triangle.Q
public import QuantumLoops.Triangle.QCubic
public import QuantumLoops.Triangle.Space

/-!
# The cubic behind the test

The directional derivative of the cubic and the invariance of its zero set are developed in `QuantumLoops.Triangle.QCubic`. Here a unitary `V` of `ℂ²⁷` satisfies `(V ⊗ V) Π₂₇ = Π₂₇ (V ⊗ V)` if and only if `V`
maps the zero set `{x : q(x) = 0}` onto itself.

The direction "commutes ⇒ preserves the zero set" needs nothing more. The converse uses
`thm:forms` in the form `W₃,₃ = span of the representing vectors of the entries of q`
(`space_eq`). With it, `ker Q ∩ Sym²` is the span of the squares `x ⊗ x` of the zero set, `V ⊗ V` preserves that
span and `Sym²`, hence the range of `Π₂₇` and its orthogonal complement.

## Main results

* `image_zeroSet_of_commute`: commuting with `Π₂₇` implies preserving the zero set.
* `commute_of_image_zeroSet` and `commute_iff_preserves_zeroSet`: the converse and the equivalence.
* `commute_of_mem_compactE6`: every unitary preserving `N` commutes with `Π₂₇` on two copies. See `commute_of_smul` for phases.
* `mem_formSpan_qEntries_iff_vanish_zeroSet` : a quadratic form
  vanishes on the zero set of `q` iff it vanishes on the reference states iff it is a combination of
  the entries of `q`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Triangle

/-- `V ⊗ V` on two copies, for a unitary `V` of `ℂ²⁷`. -/
def pairMap (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) : Op 3 3 2 :=
  Core.tmap 2 V.toLinearIsometry.toLinearMap

/-- `(V ⊗ V)(x ⊗ x) = Vx ⊗ Vx`. -/
theorem pairMap_tpow (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (x : Space 3 3) :
    pairMap V (tpow 2 x) = tpow 2 (V x) :=
  Core.tmap_tpow 2 _ x

/-- `V ⊗ V` preserves inner products. -/
theorem inner_pairMap_pairMap (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (u v : Copies 3 3 2) :
    ⟪pairMap V u, pairMap V v⟫_ℂ = ⟪u, v⟫_ℂ := by
  let T : Copies 3 3 2 →ₗᵢ[ℂ] Copies 3 3 2 :=
    ⟨(pairMap V : Copies 3 3 2 →ₗ[ℂ] Copies 3 3 2), Core.norm_tmap_of_isometry 2 V.toLinearIsometry⟩
  exact T.inner_map_map u v

/-- `(V⁻¹ ⊗ V⁻¹)(V ⊗ V) = 1`. -/
theorem pairMap_symm_pairMap (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (u : Copies 3 3 2) :
    pairMap V.symm (pairMap V u) = u := by
  have h : V.symm.toLinearIsometry.toLinearMap ∘ₗ V.toLinearIsometry.toLinearMap = LinearMap.id := by
    ext x; simp
  have := congrArg (fun T : Op 3 3 2 => T u) (Core.tmap_comp 2 V.symm.toLinearIsometry.toLinearMap
    V.toLinearIsometry.toLinearMap)
  simp only [h, Core.tmap_id] at this
  exact this.symm

/-- `(V ⊗ V)(V⁻¹ ⊗ V⁻¹) = 1`. -/
theorem pairMap_pairMap_symm (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (u : Copies 3 3 2) :
    pairMap V (pairMap V.symm u) = u := by
  simpa using pairMap_symm_pairMap V.symm u

/-- `V ⊗ V` commutes with `Π₂₇`. -/
def CommutesPi27 (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) : Prop :=
  pairMap V ∘L Pi27 = Pi27 ∘L pairMap V

/-! ## Commuting with `Π₂₇` and preserving the zero set -/

/-- The vectors of `range Π₂₇` pair to zero with `x ⊗ x` for every `x` in the zero set. -/
theorem inner_formSpan_tpow_eq_zero {w : Copies 3 3 2} (hw : w ∈ formSpan qEntries) {x : Space 3 3}
    (hx : qMap x = 0) : ⟪w, tpow 2 x⟫_ℂ = 0 := by
  rw [formSpan_qEntries] at hw
  refine Submodule.span_induction (p := fun w _ => ⟪w, tpow 2 x⟫_ℂ = 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p, rfl⟩
    rw [inner_qVec_tpow, hx]; rfl
  · simp
  · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
  · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]

/-- If `V ⊗ V` commutes with `Π₂₇`, then `V` maps the zero set of `q` into itself. -/
theorem qMap_map_eq_zero_of_commute (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (h : CommutesPi27 V)
    {x : Space 3 3} (hx : qMap x = 0) : qMap (V x) = 0 := by
  ext p
  -- `q_p(Vx) = ⟪qVec p, (V ⊗ V)(x ⊗ x)⟫ = ⟪(V ⊗ V)† qVec p, x ⊗ x⟫`
  rw [← inner_qVec_tpow, ← pairMap_tpow, ← ContinuousLinearMap.adjoint_inner_left]
  apply inner_formSpan_tpow_eq_zero _ hx
  -- `(V ⊗ V)†` commutes with the self-adjoint `Π₂₇`, so it maps `qVec p = Π₂₇ qVec p` into the range
  have hsa : ContinuousLinearMap.adjoint Pi27 = Pi27 :=
    (Core.IsTest.isSelfAdjoint isTest_Pi27).adjoint_eq
  have hc : ContinuousLinearMap.adjoint (pairMap V) ∘L Pi27 =
      Pi27 ∘L ContinuousLinearMap.adjoint (pairMap V) := by
    have := congrArg ContinuousLinearMap.adjoint h
    simp only [ContinuousLinearMap.adjoint_comp, hsa] at this
    exact this.symm
  have hq : Pi27 (qVec p) = qVec p := Core.formProj_apply_of_represents qEntries (represents_qVec p)
  have := congrArg (fun T : Op 3 3 2 => T (qVec p)) hc
  simp only [ContinuousLinearMap.comp_apply, hq] at this
  rw [this]
  exact Submodule.starProjection_apply_mem _ _

/-- If `V ⊗ V` commutes with `Π₂₇`, so does `V⁻¹ ⊗ V⁻¹`. -/
theorem commutesPi27_symm {V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (h : CommutesPi27 V) :
    CommutesPi27 V.symm := by
  ext1 u
  have := congrArg (fun T : Op 3 3 2 => T (pairMap V.symm u)) h
  simp only [ContinuousLinearMap.comp_apply, pairMap_pairMap_symm] at this
  simp only [ContinuousLinearMap.comp_apply]
  rw [← this, pairMap_symm_pairMap]

/-- First direction of `commute_iff_preserves_zeroSet`: if `V ⊗ V` commutes with `Π₂₇`, then `V`
maps the zero set of `q` onto itself. -/
theorem image_zeroSet_of_commute (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (h : CommutesPi27 V) :
    V '' zeroSet = zeroSet := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact qMap_map_eq_zero_of_commute V h hx
  · intro hy
    refine ⟨V.symm y, qMap_map_eq_zero_of_commute V.symm (commutesPi27_symm h) hy, by simp⟩

/-- The span of the squares `x ⊗ x` of the zero set of `q`. -/
def zeroSquares : Submodule ℂ (Copies 3 3 2) :=
  Submodule.span ℂ (tpow 2 '' zeroSet)

/-- By `thm:forms`, the range of `Π₂₇` is the part of `Sym²` orthogonal to the squares of
the zero set: `formSpan qEntries = Sym² ⊓ (zeroSquares)ᗮ`. -/
theorem formSpan_eq_inf :
    formSpan qEntries = symSub 3 3 2 ⊓ zeroSquaresᗮ := by
  apply le_antisymm
  · refine le_inf (Core.formSpan_le_symSub qEntries) ?_
    intro w hw
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ => ⟪u, w⟫_ℂ = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x, hx, rfl⟩
      rw [← inner_conj_symm, inner_formSpan_tpow_eq_zero hw hx, map_zero]
    · simp
    · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
  · rw [← space_eq, unambSpace]
    refine inf_le_inf_left _ (Submodule.orthogonal_le ?_)
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact Submodule.subset_span ⟨refState g, qMap_refState g, rfl⟩

/-- If `V` and `V⁻¹` preserve the zero set, then `V ⊗ V` preserves the span of its squares. -/
theorem pairMap_mem_zeroSquares (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3)
    (hV : ∀ x, qMap x = 0 → qMap (V x) = 0) {u : Copies 3 3 2} (hu : u ∈ zeroSquares) :
    pairMap V u ∈ zeroSquares := by
  refine Submodule.span_induction (p := fun u _ => pairMap V u ∈ zeroSquares) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x, hx, rfl⟩
    rw [pairMap_tpow]
    exact Submodule.subset_span ⟨V x, hV x hx, rfl⟩
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- By `thm:forms`, if `V` maps the zero set onto itself then `V ⊗ V` maps the range of
`Π₂₇` into itself. -/
theorem pairMap_mem_formSpan (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (hV : V '' zeroSet = zeroSet) {v : Copies 3 3 2}
    (hv : v ∈ formSpan qEntries) : pairMap V v ∈ formSpan qEntries := by
  have hVs : ∀ x, qMap x = 0 → qMap (V.symm x) = 0 := by
    intro x hx
    have : x ∈ V '' zeroSet := by rw [hV]; exact hx
    obtain ⟨y, hy, rfl⟩ := this
    simpa [zeroSet] using hy
  have hV' : ∀ x, qMap x = 0 → qMap (V x) = 0 := by
    intro x hx
    have : V x ∈ V '' zeroSet := ⟨x, hx, rfl⟩
    rw [hV] at this
    exact this
  rw [formSpan_eq_inf] at hv ⊢
  refine Submodule.mem_inf.2 ⟨Core.tmap_mem_symSub 2 _ hv.1, (Submodule.mem_orthogonal _ _).2 ?_⟩
  intro u hu
  -- `⟪u, (V ⊗ V) v⟫ = ⟪(V⁻¹ ⊗ V⁻¹) u, v⟫` and `(V⁻¹ ⊗ V⁻¹) u` is again in the span of squares
  rw [← pairMap_pairMap_symm V u, inner_pairMap_pairMap]
  exact (Submodule.mem_orthogonal _ _).1 hv.2 _ (pairMap_mem_zeroSquares V.symm hVs hu)

/-- Second direction of `commute_iff_preserves_zeroSet`: if `V` maps the zero set of `q`
onto itself, then `V ⊗ V` commutes with `Π₂₇`. -/
theorem commute_of_image_zeroSet (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (hV : V '' zeroSet = zeroSet) : CommutesPi27 V := by
  have hVs : V.symm '' zeroSet = zeroSet := by
    conv_lhs => rw [← hV]
    rw [← Set.image_comp]
    simp
  ext1 v
  simp only [ContinuousLinearMap.comp_apply]
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (pairMap_mem_formSpan V hV (Submodule.starProjection_apply_mem _ _)) ?_
  intro w hw
  -- `(V ⊗ V)v − (V ⊗ V)Π₂₇ v = (V ⊗ V)(v − Π₂₇ v)` is orthogonal to the range
  rw [← map_sub, ← pairMap_pairMap_symm V w, inner_pairMap_pairMap]
  exact Submodule.starProjection_inner_eq_zero _ _ (pairMap_mem_formSpan V.symm hVs hw)

/-- A unitary `V` of `ℂ²⁷` satisfies
`(V ⊗ V) Π₂₇ = Π₂₇ (V ⊗ V)` if and only if `V` maps the zero set `{x : q(x) = 0}` onto itself. -/
theorem commute_iff_preserves_zeroSet (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) : CommutesPi27 V ↔ V '' zeroSet = zeroSet :=
  ⟨image_zeroSet_of_commute V, commute_of_image_zeroSet V⟩

/-! ## Unitaries preserving `N`, and phases -/

/-- Every unitary preserving `N` (an
element of compact `E₆`) commutes with `Π₂₇` in the sense of `CommutesPi27`. -/
theorem commute_of_mem_compactE6 {V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hV : V ∈ compactE6) : CommutesPi27 V :=
  commute_of_image_zeroSet V (image_zeroSet_of_N V.toLinearEquiv hV)

/-- A phase `x ↦ c x` commutes with
`Π₂₇` in the sense of `CommutesPi27`. -/
theorem commute_of_smul (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) {c : ℂ} (hc : c ≠ 0) (hV : ∀ x, V x = c • x) :
    CommutesPi27 V := by
  refine commute_of_image_zeroSet V ?_
  have : (V : Space 3 3 → Space 3 3) = fun x => c • x := funext hV
  rw [this]
  exact image_zeroSet_smul hc

/-! ## The forms vanishing on the zero set of `q` -/

/-- For `w ∈ Sym² H`, the quadratic form `x ↦ ⟪w, x ⊗ x⟫` vanishes on
the zero set of `q` if and only if it vanishes on every reference state, if and only if it is a
combination of the entries of `q` (`w ∈ formSpan qEntries`). -/
theorem mem_formSpan_qEntries_iff_vanish_zeroSet {w : Copies 3 3 2} (hw : w ∈ symSub 3 3 2) :
    (w ∈ formSpan qEntries ↔ ∀ x, qMap x = 0 → ⟪w, tpow 2 x⟫_ℂ = 0) ∧
      (w ∈ formSpan qEntries ↔ ∀ g : Frames 3 3, ⟪w, tpow 2 (refState g)⟫_ℂ = 0) := by
  -- Vanishing on the reference states is membership in `W`, which is `formSpan qEntries`.
  have href : w ∈ formSpan qEntries ↔ ∀ g : Frames 3 3, ⟪w, tpow 2 (refState g)⟫_ℂ = 0 := by
    rw [← space_eq, Core.mem_unambSpace_iff]
    exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩
  refine ⟨⟨fun h x hx => inner_formSpan_tpow_eq_zero h hx, fun h => ?_⟩, href⟩
  -- The reference states lie in the zero set of `q`.
  exact href.2 fun g => h _ (qMap_refState g)

end QuantumLoops.Triangle
