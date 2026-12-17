/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Positive operators with a vanishing expectation, and operators below a projector

General facts about the Loewner order on bounded operators of a complex Hilbert space, used by the
criterion for unambiguous tests (`lem:tests`) and the description of the optimal tests
(`lem:tests`).

## Main results

* `QuantumLoops.Tools.apply_eq_zero_of_re_inner_eq_zero`: if `0 ≤ D` and `Re ⟪x, D x⟫ = 0`, then
  `D x = 0` (because `⟪x, D x⟫ = ‖D^{1/2} x‖²`).
* `QuantumLoops.Tools.comp_starProjection_of_le`, `QuantumLoops.Tools.starProjection_comp_of_le`:
  an operator `0 ≤ E ≤ P_K` satisfies `E P_K = E = P_K E`.
* `QuantumLoops.Tools.le_starProjection_of_apply_orthogonal`: an operator `0 ≤ E ≤ 1` that
  vanishes on `Kᗮ` lies below `P_K`.
* `QuantumLoops.Tools.starProjection_le_of_apply_eq_self`: a positive operator `E` that fixes every
  vector of `K` lies above `P_K`.
* `QuantumLoops.Tools.comp_starProjection_comm_of_mapsTo`: a unitary that preserves a subspace of a
  finite-dimensional space commutes with its orthogonal projector.

All of this is standard operator theory.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace QuantumLoops.Tools

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A positive operator with vanishing expectation at `x` annihilates `x`: if `0 ≤ D` and
`Re ⟪x, D x⟫ = 0` then `D x = 0`. (Cauchy–Schwarz for the positive form `⟪·, D ·⟫`.) -/
theorem apply_eq_zero_of_re_inner_eq_zero {D : E →L[ℂ] E} (hD : 0 ≤ D) {x : E}
    (h : (⟪x, D x⟫_ℂ).re = 0) : D x = 0 := by
  have hP : D.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hD
  set y := D x with hy
  set a : ℝ := ‖y‖ ^ 2
  set b : ℝ := (⟪y, D y⟫_ℂ).re
  have hb : 0 ≤ b := hP.re_inner_nonneg_right y
  -- The quadratic form at `x + t y` is `2 t ‖D x‖² + t² ⟪y, D y⟫` for real `t`.
  have hexp : ∀ t : ℝ, (⟪x + (t : ℂ) • y, D (x + (t : ℂ) • y)⟫_ℂ).re = 2 * t * a + t ^ 2 * b := by
    intro t
    have h1 : ⟪x, D y⟫_ℂ = ⟪y, y⟫_ℂ := by rw [← hP.inner_left_eq_inner_right]
    have h2 : ⟪y, D x⟫_ℂ = ⟪y, y⟫_ℂ := rfl
    have h0 : (⟪x, D x⟫_ℂ).re = 0 := h
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, h1, h2, Complex.add_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [inner_self_eq_norm_sq_to_K, h0]
    simp [a, b, ← Complex.ofReal_pow]
    ring
  -- Choosing `t = -a/(b+1)` forces `a² (b + 2) ≤ 0`, hence `a = 0`.
  have hb1 : 0 < b + 1 := by linarith
  have key : 0 ≤ (⟪x + ((-a / (b + 1) : ℝ) : ℂ) • y, D (x + ((-a / (b + 1) : ℝ) : ℂ) • y)⟫_ℂ).re :=
    hP.re_inner_nonneg_right _
  rw [hexp] at key
  have ha : a = 0 := by
    have : 0 ≤ a ^ 2 * (-(b + 2)) := by
      have := mul_nonneg key (sq_nonneg (b + 1))
      field_simp at this
      nlinarith [this]
    nlinarith [sq_nonneg a]
  have : ‖y‖ = 0 := by
    have : ‖y‖ ^ 2 = 0 := ha
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  exact norm_eq_zero.mp this

/-- The orthogonal projector annihilates `Kᗮ`. -/
theorem starProjection_apply_eq_zero_of_mem_orthogonal (K : Submodule ℂ E)
    [K.HasOrthogonalProjection] {v : E} (hv : v ∈ Kᗮ) : K.starProjection v = 0 := by
  have : v ∈ (K.starProjection : E →ₗ[ℂ] E).ker := by
    rw [Submodule.ker_starProjection]; exact hv
  exact this

/-- A positive operator below the orthogonal projector onto `K` annihilates `Kᗮ`. -/
theorem apply_eq_zero_of_le_starProjection (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    {T : E →L[ℂ] E} (h0 : 0 ≤ T) (h1 : T ≤ K.starProjection) {v : E} (hv : v ∈ Kᗮ) :
    T v = 0 := by
  have hT : T.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp h0
  have hD : (K.starProjection - T).IsPositive := h1
  apply apply_eq_zero_of_re_inner_eq_zero h0
  refine le_antisymm ?_ (hT.re_inner_nonneg_right v)
  have := hD.re_inner_nonneg_right v
  rw [sub_apply, inner_sub_right,
    starProjection_apply_eq_zero_of_mem_orthogonal K hv, inner_zero_right, zero_sub] at this
  simpa using this

/-- A positive operator that annihilates `Kᗮ` satisfies `T ∘ P_K = T`. -/
theorem comp_starProjection_of_apply_orthogonal (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    {T : E →L[ℂ] E} (h : ∀ v ∈ Kᗮ, T v = 0) : T ∘L K.starProjection = T := by
  ext v
  have hv := h _ (K.sub_starProjection_mem_orthogonal v)
  rw [map_sub, sub_eq_zero] at hv
  exact hv.symm

/-- A positive operator that annihilates `Kᗮ` has range in `K`: `P_K ∘ T = T`. -/
theorem starProjection_comp_of_apply_orthogonal (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    {T : E →L[ℂ] E} (hT : T.IsPositive) (h : ∀ v ∈ Kᗮ, T v = 0) :
    K.starProjection ∘L T = T := by
  ext v
  rw [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff]
  rw [← K.orthogonal_orthogonal]
  intro w hw
  rw [← hT.inner_left_eq_inner_right, h w hw, inner_zero_left]

/-- The Loewner order compares expectations: if `A ≤ B` then `Re ⟪x, A x⟫ ≤ Re ⟪x, B x⟫`. -/
theorem re_inner_le_of_le {A B : E →L[ℂ] E} (h : A ≤ B) (x : E) :
    (⟪x, A x⟫_ℂ).re ≤ (⟪x, B x⟫_ℂ).re := by
  have := (h : (B - A).IsPositive).re_inner_nonneg_right x
  rw [sub_apply, inner_sub_right, map_sub] at this
  simpa [sub_nonneg] using this

/-- An operator `0 ≤ E ≤ P_K` below an orthogonal projector satisfies `E ∘ P_K = E`. -/
theorem comp_starProjection_of_le (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    {T : E →L[ℂ] E} (h0 : 0 ≤ T) (h1 : T ≤ K.starProjection) : T ∘L K.starProjection = T :=
  comp_starProjection_of_apply_orthogonal K fun _ hv =>
    apply_eq_zero_of_le_starProjection K h0 h1 hv

/-- An operator `0 ≤ E ≤ P_K` below an orthogonal projector satisfies `P_K ∘ E = E`. -/
theorem starProjection_comp_of_le (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    {T : E →L[ℂ] E} (h0 : 0 ≤ T) (h1 : T ≤ K.starProjection) : K.starProjection ∘L T = T :=
  starProjection_comp_of_apply_orthogonal K (ContinuousLinearMap.nonneg_iff_isPositive.mp h0)
    fun _ hv => apply_eq_zero_of_le_starProjection K h0 h1 hv

/-- An operator `0 ≤ E ≤ 1` that vanishes on `Kᗮ` lies below the orthogonal projector onto `K`. -/
theorem le_starProjection_of_apply_orthogonal (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    {T : E →L[ℂ] E} (h0 : 0 ≤ T) (h1 : T ≤ 1) (h : ∀ v ∈ Kᗮ, T v = 0) :
    T ≤ K.starProjection := by
  have hT : T.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp h0
  have hR := comp_starProjection_of_apply_orthogonal K h
  have hL := starProjection_comp_of_apply_orthogonal K hT h
  -- `P_K − T = P_K (1 − T) P_K`, a compression of the positive operator `1 − T`.
  have hc : K.starProjection - T =
      K.starProjection ∘L (1 - T) ∘L K.starProjection := by
    ext v
    have e1 : K.starProjection (K.starProjection v) = K.starProjection v :=
      K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem v)
    have e2 : K.starProjection (T (K.starProjection v)) = T v := by
      rw [← ContinuousLinearMap.comp_apply K.starProjection T, hL,
        ← ContinuousLinearMap.comp_apply T, hR]
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      one_apply_eq_self, map_sub, e1, e2]
  rw [ContinuousLinearMap.le_def, hc]
  exact ContinuousLinearMap.IsPositive.conj_starProjection K (h1 : (1 - T).IsPositive)

/-- A positive operator `E` that fixes every vector of `K` lies above the orthogonal projector onto
`K`; then `E = P_K + E (1 − P_K)` with the second term positive. -/
theorem starProjection_le_of_apply_eq_self (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    {T : E →L[ℂ] E} (h0 : 0 ≤ T) (h : ∀ v ∈ K, T v = v) :
    K.starProjection ≤ T := by
  have hT : T.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp h0
  -- `T P_K = P_K`, and by self-adjointness `P_K T = P_K`.
  have hR : ∀ v, T (K.starProjection v) = K.starProjection v :=
    fun v => h _ (K.starProjection_apply_mem v)
  have hL : ∀ v, K.starProjection (T v) = K.starProjection v := by
    intro v
    have hmem : T v - v ∈ Kᗮ := by
      intro w hw
      rw [inner_sub_right, ← hT.inner_left_eq_inner_right, h w hw, sub_self]
    have := starProjection_apply_eq_zero_of_mem_orthogonal K hmem
    rwa [map_sub, sub_eq_zero] at this
  -- `T − P_K = Q T Q` with `Q = P_{Kᗮ} = 1 − P_K`.
  have hc : T - K.starProjection =
      Kᗮ.starProjection ∘L T ∘L Kᗮ.starProjection := by
    ext v
    have e1 : K.starProjection (K.starProjection v) = K.starProjection v :=
      K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem v)
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      Submodule.starProjection_orthogonal_val, map_sub, hR, hL, e1]
    abel
  rw [ContinuousLinearMap.le_def, hc]
  exact ContinuousLinearMap.IsPositive.conj_starProjection Kᗮ hT

/-- A unitary operator of a finite-dimensional space that maps a subspace `K` into itself commutes
with the orthogonal projector onto `K`. (It maps `K` onto `K` by injectivity, hence maps `Kᗮ` into
`Kᗮ`.) -/
theorem comp_starProjection_comm_of_mapsTo [CompleteSpace E] [FiniteDimensional ℂ E]
    (K : Submodule ℂ E) {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) (hK : ∀ v ∈ K, U v ∈ K) :
    U ∘L K.starProjection = K.starProjection ∘L U := by
  -- `U` restricted to `K` is injective, hence onto `K` (finite dimension).
  have hinj : Function.Injective ((U : E →ₗ[ℂ] E).restrict hK) := by
    intro a b hab
    have hab' : U a = U b := congrArg Subtype.val hab
    apply Subtype.ext
    have h0 : ‖(a : E) - b‖ = 0 := by
      rw [← ContinuousLinearMap.norm_map_of_mem_unitary hU, map_sub, hab', sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  -- Hence `U` maps `Kᗮ` into `Kᗮ`.
  have horth : ∀ v ∈ Kᗮ, U v ∈ Kᗮ := by
    intro v hv
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro w hw
    obtain ⟨w', hw'⟩ := hsurj ⟨w, hw⟩
    have hUw : U w' = w := congrArg Subtype.val hw'
    rw [← hUw, ContinuousLinearMap.inner_map_map_of_mem_unitary hU]
    exact hv _ w'.2
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  symm
  exact Submodule.eq_starProjection_of_mem_orthogonal' (hK _ (K.starProjection_apply_mem v))
    (horth _ (K.sub_starProjection_mem_orthogonal v)) (by rw [← map_add, add_sub_cancel])

end QuantumLoops.Tools
