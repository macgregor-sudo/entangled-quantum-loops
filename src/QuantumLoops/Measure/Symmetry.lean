/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Triangle.Cubic
public import QuantumLoops.Measure.RealBase

/-!
# The unitaries preserving the detection probability

The symmetry group of the triangle's test. For a unitary `V` of `ℂ²⁷` the following are
equivalent:

* `V` preserves the detection probability, `r(V x) = r(x)` for every `x` (equivalently for every
  unit `x`, since `r` is homogeneous of degree four);
* `V ⊗ V` commutes with `Π₂₇`;
* `V = ζ g` with `|ζ| = 1` and `g` in compact `E₆` (a unitary preserving `N`).

## Main results

* `rDet_map_iff_exists_phase`: `r ∘ V = r` if and only if `V = ζ g`.
* `rDet_map_unit_iff_exists_phase`: the same with `r(V x) = r(x)` required only on unit vectors.
* `commutesPi27_iff_exists_phase`: `(V ⊗ V) Π₂₇ = Π₂₇ (V ⊗ V)` if and only if `V = ζ g`.
* `mem_compactE6_of_rDet_map_of_map_e0`: a unitary preserving `r` and fixing `e₀` lies in
  compact `E₆`.

## Proof

If `r ∘ V = r`, then `V` preserves the zero set of `q` (`r = (2/5)‖q‖²`), so `V ⊗ V` commutes with
`Π₂₇` (`Triangle.commute_of_image_zeroSet`, the cubic and its symmetries); conversely commuting with `Π₂₇`
preserves every pairing `⟪u, Π₂₇ v⟫` and hence `r`. The vector `V e₀` is a unit vector with
`r(V e₀) = r(e₀) = 2/15`, so it is `ζ g e₀` (`exists_phase_of_rDet_max`). The unitary
`U = ζ̄ g⁻¹ V` preserves `r` and fixes `e₀`. The sharp map is `x^# = x^{#_{e₀}}`, which is defined
from `Π₂₇` and `𝟏` alone (`sharpE_e0`, `inner_sharpE`), so `U` commutes with the sharp map, hence with
the Jordan square and product, and preserves the trace `⟪𝟏, ·⟫`; by Newton's identity for the cubic
norm (`Albert.Ncubic_map`) it preserves `N`. The converse is `rDet_phase`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Measure

open Triangle

/-! ## The phase as a unitary -/

/-- Multiplication by a complex number of modulus one, as a unitary of `ℂ²⁷`. -/
def phaseIso (ζ : ℂ) (hζ : ‖ζ‖ = 1) : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3 :=
  { LinearEquiv.smulOfNeZero ℂ (Space 3 3) ζ (by
      intro h; rw [h, norm_zero] at hζ; exact zero_ne_one hζ) with
    norm_map' := fun x => by
      show ‖ζ • x‖ = ‖x‖
      rw [norm_smul, hζ, one_mul] }

@[simp] theorem phaseIso_apply (ζ : ℂ) (hζ : ‖ζ‖ = 1) (x : Space 3 3) :
    phaseIso ζ hζ x = ζ • x := rfl

/-! ## Detection probability and commutation with `Π₂₇` -/

/-- `r(e₀) = 2/15`. -/
theorem rDet_e0 : rDet e0 = 2 / 15 := by
  have h3 : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = (1 / 3 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [Triangle.rDet_eq, e0, Triangle.qMap_smul, qMap_one, h3, norm_smul, Measure.norm_one,
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- `r(x) = 0` exactly on the zero set of `q`. -/
theorem rDet_eq_zero_iff (x : Space 3 3) : rDet x = 0 ↔ qMap x = 0 := by
  rw [Triangle.rDet_eq]
  constructor
  · intro h
    have h2 : ‖qMap x‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  · intro h
    rw [h, norm_zero]
    norm_num

/-- A unitary preserving `r` maps the zero set of `q` onto itself, so `V ⊗ V` commutes with `Π₂₇`. -/
theorem commutesPi27_of_rDet_map (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3)
    (hV : ∀ x, rDet (V x) = rDet x) : CommutesPi27 V := by
  apply commute_of_image_zeroSet
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show qMap (V x) = 0
    rw [← rDet_eq_zero_iff, hV, rDet_eq_zero_iff]
    exact hx
  · intro hy
    refine ⟨V.symm y, ?_, by simp⟩
    show qMap (V.symm y) = 0
    rw [← rDet_eq_zero_iff, ← hV, LinearIsometryEquiv.apply_symm_apply, rDet_eq_zero_iff]
    exact hy

/-- If `V ⊗ V` commutes with `Π₂₇`, then `V ⊗ V` preserves every pairing `⟪u, Π₂₇ v⟫`. -/
theorem inner_pairMap_Pi27_pairMap {V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (h : CommutesPi27 V)
    (u v : Copies 3 3 2) : ⟪pairMap V u, Pi27 (pairMap V v)⟫_ℂ = ⟪u, Pi27 v⟫_ℂ := by
  have hv := congrArg (fun T : Op 3 3 2 => T v) h
  simp only [ContinuousLinearMap.comp_apply] at hv
  rw [← hv, inner_pairMap_pairMap]

/-- If `V ⊗ V` commutes with `Π₂₇`, then `V` preserves `r`. -/
theorem rDet_map_of_commutesPi27 {V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (h : CommutesPi27 V)
    (x : Space 3 3) : rDet (V x) = rDet x := by
  rw [rDet, rDet, detectionProbability, detectionProbability, ← pairMap_tpow,
    inner_pairMap_Pi27_pairMap h]

/-- `(V ⊗ V)(w ⊙ z) = V w ⊙ V z`. -/
theorem pairMap_symTensor (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (w z : Space 3 3) :
    pairMap V (symTensor w z) = symTensor (V w) (V z) := by
  rw [symTensor_eq, symTensor_eq, map_smul, map_sub, map_sub, pairMap_tpow, pairMap_tpow,
    pairMap_tpow, map_add]

/-! ## The stabilizer of `e₀` -/

section Stabilizer

variable {U : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3}

/-- A unitary commuting with `Π₂₇` and fixing `e₀` commutes with the sharp map, because
`x^# = x^{#_{e₀}}` is defined from `Π₂₇` and `𝟏` alone (`inner_sharpE`). -/
theorem sharpMap_map (h : CommutesPi27 U) (h0 : U e0 = e0) (x : Space 3 3) :
    sharpMap (U x) = U (sharpMap x) := by
  have h1 := map_one_of_map_e0 h0
  rw [← sharpE_e0, ← sharpE_e0]
  apply ext_inner_left ℂ
  intro w
  obtain ⟨z, rfl⟩ : ∃ z, w = U z := ⟨U.symm w, by simp⟩
  have a1 : ⟪U z, one⟫_ℂ = ⟪z, one⟫_ℂ := by
    conv_lhs => rw [← h1]
    exact U.inner_map_map _ _
  have a2 : ∀ v, ⟪tpow 2 one, Pi27 (pairMap U v)⟫_ℂ = ⟪tpow 2 one, Pi27 v⟫_ℂ := by
    intro v
    conv_lhs => rw [show tpow 2 one = pairMap U (tpow 2 one) by rw [pairMap_tpow, h1]]
    exact inner_pairMap_Pi27_pairMap h _ _
  have a3 : symTensor one (U z) = pairMap U (symTensor one z) := by
    rw [pairMap_symTensor, h1]
  rw [U.inner_map_map, inner_sharpE, inner_sharpE, oneE_e0, a1, a3, ← pairMap_tpow U x,
    inner_pairMap_Pi27_pairMap h, a2]

/-- A unitary commuting with `Π₂₇` and fixing `e₀` commutes with the Jordan square. -/
theorem jsq_map (h : CommutesPi27 U) (h0 : U e0 = e0) (x : Space 3 3) :
    jsq (U x) = U (jsq x) := by
  have h1 := map_one_of_map_e0 h0
  have hT := inner_one_map h1
  simp only [jsq]
  rw [sharpMap_map h h0, hT, hT, map_sub, map_add, map_smul, map_smul, h1]

/-- A unitary commuting with `Π₂₇` and fixing `e₀` preserves the Jordan product. -/
theorem jmul_map (h : CommutesPi27 U) (h0 : U e0 = e0) (x y : Space 3 3) :
    U (jmul x y) = jmul (U x) (U y) := by
  simp only [jmul]
  rw [← map_add, jsq_map h h0, jsq_map h h0, jsq_map h h0, ← map_sub, ← map_sub, ← map_smul]

end Stabilizer

/-- A unitary preserving `r` and fixing `e₀` lies in compact `E₆`. -/
theorem mem_compactE6_of_rDet_map_of_map_e0 (U : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3)
    (hU : ∀ x, rDet (U x) = rDet x) (h0 : U e0 = e0) : U ∈ compactE6 := by
  have hc := commutesPi27_of_rDet_map U hU
  intro x
  exact Albert.Ncubic_map U.toLinearEquiv.toLinearMap
    (fun y => inner_one_map (map_one_of_map_e0 h0) y) (fun a b => jmul_map hc h0 a b) x

/-! ## The symmetry group -/

/-- Symmetry group of the triangle's test (`thm:symmetry`): a unitary `V`
of `ℂ²⁷` preserves the detection probability, `r(V x) = r(x)` for every `x`, if and only if
`V = ζ g` with `|ζ| = 1` and `g` in compact `E₆`. -/
theorem rDet_map_iff_exists_phase (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) :
    (∀ x, rDet (V x) = rDet x) ↔
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, ∀ x, V x = ζ • g x := by
  constructor
  · intro hV
    have hn : ‖V e0‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_e0]
    have hr : rDet (V e0) = 2 / 15 := by rw [hV, rDet_e0]
    obtain ⟨ζ, hζ, g, hg, he⟩ := exists_phase_of_rDet_max hn hr
    have hζ' : ‖star ζ‖ = 1 := by rw [norm_star, hζ]
    -- `U = ζ̄ g⁻¹ V` preserves `r` and fixes `e₀`, so it lies in compact `E₆`
    let U := (V.trans g.symm).trans (phaseIso (star ζ) hζ')
    have hUapp : ∀ x, U x = star ζ • g.symm (V x) := fun x => rfl
    have hUr : ∀ x, rDet (U x) = rDet x := fun x => by
      rw [hUapp, rDet_phase (compactE6_symm hg) hζ', hV]
    have hU0 : U e0 = e0 := by
      rw [hUapp, he, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul,
        star_mul_self_of_norm_eq_one hζ, one_smul]
    refine ⟨ζ, hζ, U.trans g, compactE6_trans (mem_compactE6_of_rDet_map_of_map_e0 U hUr hU0) hg,
      fun x => ?_⟩
    rw [LinearIsometryEquiv.trans_apply, hUapp, map_smul, LinearIsometryEquiv.apply_symm_apply,
      smul_smul, mul_comm, star_mul_self_of_norm_eq_one hζ, one_smul]
  · rintro ⟨ζ, hζ, g, hg, hVg⟩ x
    rw [hVg]
    exact rDet_phase hg hζ x

/-- The same on unit vectors: `r(V x) = r(x)` for every unit `x` if and only if `V = ζ g` with
`|ζ| = 1` and `g` in compact `E₆`. -/
theorem rDet_map_unit_iff_exists_phase (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) :
    (∀ x, ‖x‖ = 1 → rDet (V x) = rDet x) ↔
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, ∀ x, V x = ζ • g x := by
  rw [← rDet_map_iff_exists_phase]
  refine ⟨fun h x => ?_, fun h x _ => h x⟩
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have hx' : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  set u : Space 3 3 := ((‖x‖ : ℂ)⁻¹) • x with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hxu : x = (‖x‖ : ℂ) • u := by
    rw [hu_def, smul_smul, mul_inv_cancel₀ hx', one_smul]
  rw [hxu, map_smul, rDet_smul, rDet_smul, h u hu]

/-- Symmetry group of the triangle's test, operator form: for a unitary `V` of `ℂ²⁷`,
`(V ⊗ V) Π₂₇ = Π₂₇ (V ⊗ V)` if and only if `V = ζ g` with `|ζ| = 1` and `g` in compact `E₆`. -/
theorem commutesPi27_iff_exists_phase (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) :
    CommutesPi27 V ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, ∀ x, V x = ζ • g x := by
  constructor
  · intro h
    exact (rDet_map_iff_exists_phase V).1 (rDet_map_of_commutesPi27 h)
  · intro hex
    exact commutesPi27_of_rDet_map V ((rDet_map_iff_exists_phase V).2 hex)

end QuantumLoops.Measure
