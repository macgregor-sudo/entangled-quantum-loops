/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Excess.Weighted
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! The excess at the state supported on the first link. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Excess

open Challenge.EntangledLoops Measure

/-- The space of real directions at the unit maximizer `e₀`: the elements of the real form
orthogonal to `e₀`. -/
abbrev Le : Submodule ℝ (Space 3 3) := J0

theorem mem_Le_iff (v : Space 3 3) :
    v ∈ Le ↔ (block v 0).IsHermitian ∧ (block v 0).trace = 0 ∧
      block v 2 = (block v 1)ᴴ := by
  change (tauMap v = v ∧ ⟪one, v⟫_ℂ = 0) ↔ _
  have ht : ⟪one, v⟫_ℂ = (block v 0).trace := by
    rw [inner_one_eq]
    simp [Matrix.trace, Fin.sum_univ_three, Core.block_apply]
  rw [ht]
  constructor
  · rintro ⟨hv, ht⟩
    refine ⟨?_, ht, ?_⟩
    · simpa [Matrix.IsHermitian] using congrArg (fun x => block x 0) hv
    · simpa using (congrArg (fun x => block x 2) hv).symm
  · rintro ⟨hX, ht, hZ⟩
    refine ⟨Core.ext_block ?_, ht⟩
    intro j
    fin_cases j
    · exact hX
    · simp [hZ]
    · exact hZ.symm

theorem finrank_Le : Module.finrank ℝ Le = 26 := finrank_J0

theorem excess_e_eq_norm {v : Space 3 3} (hv : ⟪e, v⟫_ℂ = 0) :
    excess e v = 2 / 135 * ‖v - tauMap v‖ ^ 2 := by
  rw [excess_eq_fourPoint, fourPoint_e0 hv, tauE_e0]
  ring

theorem infDist_Le {v : Space 3 3} (hv : ⟪e, v⟫_ℂ = 0) :
    Metric.infDist v (Le : Set (Space 3 3)) = ‖v - tauMap v‖ / 2 := by
  let : InnerProductSpace ℝ (Space 3 3) := InnerProductSpace.rclikeToReal ℂ (Space 3 3)
  have htr : trUnit v = 0 := trUnit_eq_zero_of_inner_e0 hv
  have htτ : trUnit (tauMap v) = 0 := by rw [trUnit_tauMap, htr, map_zero]
  have hj : jRe v ∈ Le := by
    change tauMap (jRe v) = jRe v ∧ ⟪one, jRe v⟫_ℂ = 0
    refine ⟨jRe_mem v, ?_⟩
    rw [jRe, inner_smul_right, inner_add_right, ← trUnit, ← trUnit, htr, htτ]
    simp
  have hsub : v - jRe v = (1 / 2 : ℂ) • (v - tauMap v) := by
    unfold jRe
    module
  have hmin := (Le.norm_eq_iInf_iff_inner_eq_zero (u := v) hj).2
  have hd : ‖v - jRe v‖ = ⨅ w : Le, ‖v - w‖ := hmin (fun w hw => by
    change RCLike.re ⟪v - jRe v, w⟫_ℂ = 0
    have hwτ : tauMap w = w := hw.1
    have hre : (⟪tauMap v, w⟫_ℂ).re = (⟪v, w⟫_ℂ).re := by
      rw [← inner_conj_symm v w, Complex.conj_re]
      simpa only [hwτ] using congrArg Complex.re (inner_tauMap_tauMap v w)
    have hhalf : (starRingEnd ℂ) (1 / 2) = ((1 / 2 : ℝ) : ℂ) := by
      simp [map_ofNat]
    rw [hsub, inner_smul_left, hhalf, inner_sub_left, RCLike.re_to_complex,
      Complex.re_ofReal_mul, Complex.sub_re, hre, sub_self, mul_zero])
  calc
    Metric.infDist v (Le : Set (Space 3 3)) = ‖v - jRe v‖ := by
      simp only [Metric.infDist_eq_iInf, dist_eq_norm]
      exact hd.symm
    _ = _ := by
      rw [hsub, norm_smul]
      norm_num
      ring

/-- Both distance formulas at the unit maximizer `e₀`, with the space of real directions
(thm:excess-max). -/
theorem excess_max {v : Space 3 3} (hv : ⟪e, v⟫_ℂ = 0) :
    excess e v = 2 / 135 * ‖v - tauMap v‖ ^ 2 ∧
      excess e v = 8 / 135 * Metric.infDist v (Le : Set (Space 3 3)) ^ 2 ∧
      Module.finrank ℝ Le = 26 := by
  refine ⟨excess_e_eq_norm hv, ?_, finrank_Le⟩
  rw [excess_e_eq_norm hv, infDist_Le hv]
  ring

end QuantumLoops.Excess
