/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Excess.Readings
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! The excess at the reference state `p`. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Excess

open Challenge.EntangledLoops Measure
open Core (block_ofBlocks block_smul block_add block_sub block_neg inner_eq_sum_trace ext_block)

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

/-- The sum of the three matrix blocks. -/
private def blockSum (v : Space 3 3) : Mat := block v 0 + block v 1 + block v 2

private theorem adjPol_one_left (M : Mat) : adjPol 1 M = M.trace • 1 - M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjPol, Matrix.adjugate_fin_three, Matrix.trace, Fin.sum_univ_three] <;> ring

theorem block_B_p (v : Space 3 3) (j : Fin 3) :
    block (B p v) j = (1 / 3 : ℂ) •
      (block v 0 + block v 1 + block v 2 - (block v j).trace • 1) := by
  rw [B_eq_neg_qPolarization, qPolarization_eq, block_neg, block_smul]
  fin_cases j <;>
    simp [block_qPolar_zero, block_qPolar_one, block_qPolar_two, p, adjPol_smul_left,
      adjPol_one_left, smul_smul] <;> module

private theorem trace_blockSum_eq_zero {v : Space 3 3} (hv : ⟪p, v⟫_ℂ = 0) :
    (blockSum v).trace = 0 := by
  rw [inner_eq_sum_trace] at hv
  simp [p, Fin.sum_univ_three, Matrix.conjTranspose_smul, Matrix.trace_smul] at hv
  simp only [blockSum, Matrix.trace_add]
  linear_combination 3 * hv

/-- The common matrix block of the orthogonal component. -/
private def meanComponent (v : Space 3 3) : Space 3 3 :=
  ofBlocks fun _ => (1 / 3 : ℂ) • blockSum v

/-- The scalar matrix blocks of the orthogonal component. -/
private def traceComponent (v : Space 3 3) : Space 3 3 :=
  ofBlocks fun j => ((1 / 3 : ℂ) * (block v j).trace) • (1 : Mat)

private theorem B_p_eq (v : Space 3 3) : B p v = meanComponent v - traceComponent v := by
  apply ext_block
  intro j
  rw [block_B_p]
  simp [meanComponent, traceComponent, blockSum, smul_sub, smul_smul]

private theorem tr_traceComponent (v : Space 3 3) (j : Fin 3) :
    (block (traceComponent v) j).trace = (block v j).trace := by
  simp [traceComponent, Matrix.trace_smul]
  ring

private theorem traceComponent_blockSum {v : Space 3 3} (h : (blockSum v).trace = 0) :
    blockSum (traceComponent v) = 0 := by
  simp only [blockSum, Matrix.trace_add] at h
  simp [blockSum, traceComponent, ← add_smul]
  rw [← mul_add, ← mul_add, h, mul_zero]

private theorem mean_traceComponent_inner {v : Space 3 3} (h : (blockSum v).trace = 0) :
    ⟪meanComponent v, traceComponent v⟫_ℂ = 0 := by
  simp [inner_eq_sum_trace, meanComponent, traceComponent, Matrix.conjTranspose_smul,
    Matrix.trace_smul, Matrix.trace_conjTranspose, h]

private theorem subtract_components_mem_Tp {v : Space 3 3} (h : (blockSum v).trace = 0) :
    v - (meanComponent v + traceComponent v) ∈ Tp := by
  rw [mem_Tp_iff]
  constructor
  · change blockSum (v - (meanComponent v + traceComponent v)) = 0
    rw [show blockSum (v - (meanComponent v + traceComponent v)) =
        blockSum v - (blockSum (meanComponent v) + blockSum (traceComponent v)) by
      simp only [blockSum, block_sub, block_add]
      abel, traceComponent_blockSum h, add_zero]
    simp only [blockSum, meanComponent, block_ofBlocks]
    module
  · intro j
    rw [block_sub, Matrix.trace_sub, block_add, Matrix.trace_add, tr_traceComponent]
    simp [meanComponent, Matrix.trace_smul, h]

private theorem meanComponent_inner_Tp (v w : Space 3 3) (hw : w ∈ Tp) :
    ⟪meanComponent v, w⟫_ℂ = 0 := by
  rw [mem_Tp_iff] at hw
  simp only [inner_eq_sum_trace, meanComponent, block_ofBlocks, Fin.sum_univ_three,
    ← Matrix.trace_add, ← Matrix.mul_add]
  rw [hw.1, Matrix.mul_zero, Matrix.trace_zero]

private theorem traceComponent_inner_Tp (v w : Space 3 3) (hw : w ∈ Tp) :
    ⟪traceComponent v, w⟫_ℂ = 0 := by
  rw [mem_Tp_iff] at hw
  simp [inner_eq_sum_trace, traceComponent, Matrix.conjTranspose_smul, Matrix.trace_smul, hw.2]

theorem infDist_Tp {v : Space 3 3} (hv : ⟪p, v⟫_ℂ = 0) :
    ‖B p v‖ = Metric.infDist v (Tp : Set (Space 3 3)) := by
  have ht := trace_blockSum_eq_zero hv
  have hsub : v - (v - (meanComponent v + traceComponent v)) =
      meanComponent v + traceComponent v := by abel
  have hd := (Tp.norm_eq_iInf_iff_inner_eq_zero (u := v) (subtract_components_mem_Tp ht)).2
    (fun w hw => by
      rw [hsub, inner_add_left, meanComponent_inner_Tp v w hw, traceComponent_inner_Tp v w hw, add_zero])
  rw [hsub] at hd
  rw [B_p_eq]
  have hn :
      ‖meanComponent v - traceComponent v‖ ^ 2 = ‖meanComponent v + traceComponent v‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, @norm_add_sq ℂ, mean_traceComponent_inner ht]
    simp
  calc
    ‖meanComponent v - traceComponent v‖ = ‖meanComponent v + traceComponent v‖ := by
      nlinarith [norm_nonneg (meanComponent v - traceComponent v),
        norm_nonneg (meanComponent v + traceComponent v)]
    _ = Metric.infDist v (Tp : Set (Space 3 3)) := by
      simp only [Metric.infDist_eq_iInf, dist_eq_norm]
      exact hd

theorem excess_p_eq_dist {v : Space 3 3} (hv : ⟪p, v⟫_ℂ = 0) :
    excess p v = 4 / 45 * Metric.infDist v (Tp : Set (Space 3 3)) ^ 2 := by
  rw [excess_eq, omegaMap, qMap_p, neg_zero, inner_zero_left, infDist_Tp hv]
  simp

theorem readings_on_Tp {v : Space 3 3} (hv : v ∈ Tp) :
    Rplus p v = 4 * rDet v / 9 ∧ Rminus p v = 4 * rDet v / 9 := by
  obtain ⟨hs, ht⟩ := (mem_Tp_iff v).1 hv
  have hB : B p v = 0 := by
    apply ext_block
    intro j
    rw [block_B_p, ht, hs]
    simp
  have hpol : qPolarization p v = 0 := by
    simpa only [B_eq_neg_qPolarization, neg_eq_zero] using hB
  rw [Rplus_eq, Rminus_eq, Triangle.rDet_eq, qMap_p, hpol]
  constructor <;> simp [norm_smul] <;> ring

private def traceless : Submodule ℂ Mat := LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)

private theorem finrank_traceless : Module.finrank ℂ traceless = 8 := by
  let tr : Mat →ₗ[ℂ] ℂ := Matrix.traceLinearMap (Fin 3) ℂ ℂ
  have hs : LinearMap.range tr = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro z
    refine ⟨(z / 3) • 1, ?_⟩
    change Matrix.trace ((z / 3) • (1 : Mat)) = z
    simp [Matrix.trace_smul]
  have hf := LinearMap.finrank_range_add_finrank_ker tr
  rw [hs, finrank_top, Module.finrank_self, Module.finrank_matrix] at hf
  change Module.finrank ℂ (LinearMap.ker tr) = 8
  simp at hf
  omega

private def tangentCoordinates : Tp ≃ₗ[ℂ] traceless × traceless where
  toFun v :=
    (⟨block v.1 0, ((mem_Tp_iff _).1 v.2).2 0⟩,
      ⟨block v.1 1, ((mem_Tp_iff _).1 v.2).2 1⟩)
  invFun xy := ⟨ofBlocks ![xy.1.1, xy.2.1, -(xy.1.1 + xy.2.1)], by
    apply (mem_Tp_iff _).2
    have hx : (xy.1.1 : Mat).trace = 0 := xy.1.2
    have hy : (xy.2.1 : Mat).trace = 0 := xy.2.2
    refine ⟨by simp, ?_⟩
    intro j
    fin_cases j <;> simp [hx, hy, Matrix.trace_neg, Matrix.trace_add]⟩
  left_inv v := by
    apply Subtype.ext
    apply ext_block
    have hs := ((mem_Tp_iff _).1 v.2).1
    intro j
    fin_cases j
    · rfl
    · rfl
    · change -(block v.1 0 + block v.1 1) = block v.1 2
      rw [neg_eq_iff_add_eq_zero]
      simpa [add_comm] using hs
  right_inv xy := by ext <;> rfl
  map_add' v w := by ext <;> rfl
  map_smul' c v := by ext <;> rfl

theorem finrank_Tp : Module.finrank ℂ Tp = 16 := by
  rw [tangentCoordinates.finrank_eq, Module.finrank_prod, finrank_traceless]

/-- The distance formula, equal probabilities `R₊ = R₋` and complex dimension at the zero
(thm:excess-zero). -/
theorem excess_zero :
    (∀ v : Space 3 3, ⟪p, v⟫_ℂ = 0 →
      excess p v = 4 / 45 * Metric.infDist v (Tp : Set (Space 3 3)) ^ 2) ∧
    (∀ v ∈ Tp, Rplus p v = 4 * rDet v / 9 ∧ Rminus p v = 4 * rDet v / 9) ∧
    Module.finrank ℂ Tp = 16 :=
  ⟨fun _ => excess_p_eq_dist, fun _ => readings_on_Tp, finrank_Tp⟩

end QuantumLoops.Excess
