/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.Transport

/-!
# The reflection of a unit zero of `r` along a unit maximizer

`thm:reflection` of the paper. Let `e` be a unit maximizer of `r`, `c` a unit zero of `r`
(`IsCoherent`) and `α = ⟪e, c⟫`. Then `r(c − 2α e) = (8/15)|α|²(1 − |α|²)`; over unit zeros the
maximum is `16/135`, attained exactly when `|α|² = 1/3`. The map `c ↦ c − 2α e` is the reflection in
the hyperplane orthogonal to `e`.

This file proves the statement at `e₀ = 𝟏/√3` (`rDet_reflection_e0`) and, by transport, at every
`e = ζ g e₀` with `g` in compact `E₆` and `|ζ| = 1` (`reflection`); that every unit maximizer has
this form is `thm:plane` (c), proved elsewhere.

## Main results

* `sharpMap_add_smul_one`: `(x + s𝟏)^# = x^# + s(Tr(x)𝟏 − x) + s²𝟏` (from `𝟏^# = 𝟏` and
  `𝟏 ♯ w = Tr(w)𝟏 − w`, `sharp_b`).
* `sharpMap_reflection_e0`: for a unit zero `c`, `(c − 2αe₀)^# = (2α/√3)(c − αe₀)`.
* `rDet_reflection_e0`, `rDet_reflection_e0_le`, `rDet_reflection_e0_eq_iff`.
* `reflection`: the three clauses of `thm:reflection` at `e = ζ g e₀`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Measure

open Challenge.EntangledLoops

/-- `(x + s𝟏)^# = x^# + s(Tr(x)𝟏 − x) + s²𝟏`. -/
theorem sharpMap_add_smul_one (x : Space 3 3) (s : ℂ) :
    sharpMap (x + s • one) = sharpMap x + s • (trUnit x • one - x) + s ^ 2 • one := by
  rw [trUnit_eq_trace]
  apply Core.ext_block; intro l
  ext i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [sharpMap, one, Matrix.adjugate_fin_three, Matrix.trace_fin_three, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

/-- For a unit zero `c` of `r` and `α = ⟪e₀, c⟫`: `(c − 2αe₀)^# = (2α/√3)(c − αe₀)`. -/
theorem sharpMap_reflection_e0 {c : Space 3 3} (hc : IsCoherent c) :
    sharpMap (c - (2 * ⟪e0, c⟫_ℂ) • e0) =
      (2 * ⟪e0, c⟫_ℂ / (Real.sqrt 3 : ℂ)) • (c - ⟪e0, c⟫_ℂ • e0) := by
  have hs : sharpMap c = 0 :=
    (sharpMap_eq_zero_iff c).2 ((Triangle.isCoherent_iff c).1 hc).2
  set α := ⟪e0, c⟫_ℂ with hα
  set r : ℂ := (Real.sqrt 3 : ℂ) with hr_def
  have hr : r ^ 2 = 3 := by
    rw [hr_def, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hr0 : r ≠ 0 := by rintro h; rw [h] at hr; norm_num at hr
  -- `Tr c = √3 α`
  have htr : trUnit c = r * α := by
    rw [hα, e0, inner_smul_left, trUnit, ← hr_def, show (starRingEnd ℂ) r⁻¹ = r⁻¹ by
      rw [hr_def, map_inv₀, Complex.conj_ofReal], ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
  have he0 : e0 = r⁻¹ • one := rfl
  rw [he0, smul_smul, sub_eq_add_neg, ← neg_smul, sharpMap_add_smul_one, hs, htr]
  match_scalars <;> field_simp
  linear_combination (-α ^ 2) * hr

/-- For a unit vector `c` and `α = ⟪e₀, c⟫`: `|c − αe₀|² = 1 − |α|²`. -/
theorem norm_sub_inner_e0_sq {c : Space 3 3} (hc : ‖c‖ = 1) :
    ‖c - ⟪e0, c⟫_ℂ • e0‖ ^ 2 = 1 - ‖⟪e0, c⟫_ℂ‖ ^ 2 := by
  rw [@norm_sub_sq ℂ, hc, norm_smul, norm_e0, mul_one, inner_smul_right, ← inner_conj_symm e0 c,
    Complex.conj_mul', Complex.norm_conj]
  simp only [RCLike.re_to_complex, ← Complex.ofReal_pow, Complex.ofReal_re]
  ring

/-- `thm:reflection` at `e₀`: `r(c − 2αe₀) = (8/15)|α|²(1 − |α|²)` for a unit zero `c`,
`α = ⟪e₀, c⟫`. -/
theorem rDet_reflection_e0 {c : Space 3 3} (hc : IsCoherent c) :
    rDet (c - (2 * ⟪e0, c⟫_ℂ) • e0) = 8 / 15 * ‖⟪e0, c⟫_ℂ‖ ^ 2 * (1 - ‖⟪e0, c⟫_ℂ‖ ^ 2) := by
  rw [Triangle.rDet_eq, ← norm_sharpMap, sharpMap_reflection_e0 hc, norm_smul, mul_pow,
    norm_sub_inner_e0_sq hc.1, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 3), div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num
  ring

/-- The elementary bound behind `thm:reflection`: for `0 ≤ t ≤ 1/3`,
`(8/15) t (1 − t) ≤ 16/135`, with equality exactly at `t = 1/3`. -/
theorem reflection_value_le (t : ℝ) (ht : t ≤ 1 / 3) :
    8 / 15 * t * (1 - t) ≤ 16 / 135 ∧ (8 / 15 * t * (1 - t) = 16 / 135 ↔ t = 1 / 3) := by
  refine ⟨by nlinarith, ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩⟩
  have h0 : (t - 1 / 3) * (t - 2 / 3) = 0 := by linarith
  rcases mul_eq_zero.1 h0 with h1 | h1 <;> linarith

/-- `thm:reflection` at `e₀`, the bound: `r(c − 2αe₀) ≤ 16/135` for a unit zero `c`. -/
theorem rDet_reflection_e0_le {c : Space 3 3} (hc : IsCoherent c) :
    rDet (c - (2 * ⟪e0, c⟫_ℂ) • e0) ≤ 16 / 135 := by
  obtain ⟨h1, h2⟩ := overlap_e0 hc
  rw [rDet_reflection_e0 hc]
  exact (reflection_value_le _ (h1 ▸ h2)).1

/-- `thm:reflection` at `e₀`, the equality case: `r(c − 2αe₀) = 16/135` iff `|α|² = 1/3`. -/
theorem rDet_reflection_e0_eq_iff {c : Space 3 3} (hc : IsCoherent c) :
    rDet (c - (2 * ⟪e0, c⟫_ℂ) • e0) = 16 / 135 ↔ ‖⟪e0, c⟫_ℂ‖ ^ 2 = 1 / 3 := by
  obtain ⟨h1, h2⟩ := overlap_e0 hc
  rw [rDet_reflection_e0 hc]
  exact (reflection_value_le _ (h1 ▸ h2)).2

/-- `|⟨ζ g e₀, c⟩|² ≤ 1/3` for every unit zero `c` (`eq:prep:overlap`, transported). -/
theorem overlap_phase_le {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) {c : Space 3 3} (hc : IsCoherent c) : ‖⟪ζ • g e0, c⟫_ℂ‖ ^ 2 ≤ 1 / 3 := by
  have hc' : IsCoherent (star ζ • g.symm c) := by
    rw [← isCoherent_phase_iff hg hζ, phase_symm hζ]; exact hc
  rw [← phase_symm (g := g) hζ c, inner_phase hζ]
  obtain ⟨h1, h2⟩ := overlap_e0 hc'
  rw [h1]; exact h2

/-- `thm:reflection`, first formula, at `e = ζ g e₀`. -/
theorem rDet_reflection_phase {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) {c : Space 3 3} (hc : IsCoherent c) :
    rDet (c - (2 * ⟪ζ • g e0, c⟫_ℂ) • (ζ • g e0)) =
      8 / 15 * ‖⟪ζ • g e0, c⟫_ℂ‖ ^ 2 * (1 - ‖⟪ζ • g e0, c⟫_ℂ‖ ^ 2) := by
  have hc' : IsCoherent (star ζ • g.symm c) := by
    rw [← isCoherent_phase_iff hg hζ, phase_symm hζ]; exact hc
  rw [← phase_symm (g := g) hζ c, inner_phase hζ]
  set c' := star ζ • g.symm c
  have hV : ζ • g c' - (2 * ⟪e0, c'⟫_ℂ) • (ζ • g e0) = ζ • g (c' - (2 * ⟪e0, c'⟫_ℂ) • e0) := by
    simp only [map_sub, map_smul]
    module
  rw [hV, rDet_phase hg hζ, rDet_reflection_e0 hc']

/-- `thm:reflection` at `e = ζ g e₀`, `g` in compact `E₆`, `|ζ| = 1`: for a unit zero `c` and
`α = ⟪e, c⟫`, `r(c − 2αe) = (8/15)|α|²(1 − |α|²)`; the largest value over unit zeros is
`16/135`, attained exactly when `|α|² = 1/3`. -/
theorem reflection {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) (e : Space 3 3) (he : e = ζ • g e0) :
    (∀ c, IsCoherent c →
      rDet (c - (2 * ⟪e, c⟫_ℂ) • e) = 8 / 15 * ‖⟪e, c⟫_ℂ‖ ^ 2 * (1 - ‖⟪e, c⟫_ℂ‖ ^ 2)) ∧
    IsGreatest ((fun c => rDet (c - (2 * ⟪e, c⟫_ℂ) • e)) '' {c | IsCoherent c}) (16 / 135) ∧
    (∀ c, IsCoherent c →
      (rDet (c - (2 * ⟪e, c⟫_ℂ) • e) = 16 / 135 ↔ ‖⟪e, c⟫_ℂ‖ ^ 2 = 1 / 3)) := by
  subst he
  have hE : IsCoherent (ζ • g E11) := by
    rw [isCoherent_phase_iff hg hζ, Triangle.isCoherent_iff]; exact ⟨norm_E11, Measure.qMap_E11⟩
  have hE1 : ‖⟪ζ • g e0, ζ • g E11⟫_ℂ‖ ^ 2 = 1 / 3 := by
    rw [inner_phase hζ, (overlap_e0 ((Triangle.isCoherent_iff E11).2 ⟨norm_E11, Measure.qMap_E11⟩)).1,
      trUnit_eq_trace]
    simp [E11]
  refine ⟨fun c hc => rDet_reflection_phase hg hζ hc, ⟨⟨ζ • g E11, hE, ?_⟩, ?_⟩, fun c hc => ?_⟩
  · simp only
    rw [rDet_reflection_phase hg hζ hE, hE1]; norm_num
  · rintro _ ⟨c, hc, rfl⟩
    simp only
    rw [rDet_reflection_phase hg hζ hc]
    exact (reflection_value_le _ (overlap_phase_le hg hζ hc)).1
  · rw [rDet_reflection_phase hg hζ hc]
    exact (reflection_value_le _ (overlap_phase_le hg hζ hc)).2

end QuantumLoops.Measure
