/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Geometry.Chart

/-! The affine chart `α₀ = 1` of the complex Cayley plane spans the triangle's Hilbert space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix InnerProductSpace
open Challenge.EntangledLoops QuantumLoops.Waves QuantumLoops.Cubic QuantumLoops.Geometry

namespace QuantumLoops.Density

private def traceKernel : Submodule ℂ Mat3 := LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)

private def testMatrix : Mat3 := Matrix.diagonal ![1, -1, 0]

private theorem trace_testMatrix : testMatrix.trace = 0 := by
  simp [testMatrix, Matrix.trace, Fin.sum_univ_three]

private theorem nu_testMatrix : nu testMatrix = 1 := by
  rw [nu, show testMatrix * testMatrix = Matrix.diagonal (![1, 1, 0] : Fin 3 → ℂ) by
    simp only [testMatrix, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    fin_cases j <;> norm_num]
  norm_num [Matrix.trace, Fin.sum_univ_three]

private def okuboLeft (A : Mat3) : traceKernel →ₗ[ℂ] traceKernel where
  toFun B := ⟨okubo A B.1, trace_okubo _ _⟩
  map_add' B C := by
    apply Subtype.ext
    change okubo A (B.1 + C.1) = okubo A B.1 + okubo A C.1
    simp only [okubo, Matrix.mul_add, Matrix.add_mul, traceless_add, smul_add]
    abel
  map_smul' c B := by
    apply Subtype.ext
    change okubo A (c • B.1) = c • okubo A B.1
    simp only [okubo, Matrix.mul_smul, Matrix.smul_mul, traceless_smul, smul_add]
    module

private theorem nu_add_trace (A B : Mat3) : nu (A + B) = nu A + nu B + (A * B).trace := by
  simp only [nu, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_comm B A]
  ring

private theorem okuboLeft_testMatrix_injective : Function.Injective (okuboLeft testMatrix) := by
  suffices h : ∀ B : traceKernel, okuboLeft testMatrix B = 0 → B = 0 by
    intro B C hBC
    apply sub_eq_zero.mp
    apply h
    rw [map_sub, hBC, sub_self]
  intro B hB
  have htB : B.1.trace = 0 := B.2
  have hB' : okubo testMatrix B.1 = 0 :=
    congrArg Subtype.val hB
  have hνB : nu B.1 = 0 := by
    have ht := nu_okubo testMatrix B.1 trace_testMatrix htB
    rwa [hB', nu_testMatrix, one_mul, show nu 0 = 0 by simp [nu], eq_comm] at ht
  apply Subtype.ext
  change B.1 = (0 : Mat3)
  ext i j
  let C : Mat3 := traceless (Matrix.single j i 1)
  have htC : C.trace = 0 := trace_traceless _
  have htBC : (B.1 + C).trace = 0 := by rw [Matrix.trace_add, htB, htC, add_zero]
  have hadd : okubo testMatrix (B.1 + C) = okubo testMatrix C := by
    calc
      _ = okubo testMatrix B.1 + okubo testMatrix C := congrArg Subtype.val
        ((okuboLeft testMatrix).map_add B (⟨C, htC⟩ : traceKernel))
      _ = _ := by rw [hB', zero_add]
  have htrace := nu_okubo testMatrix (B.1 + C) trace_testMatrix htBC
  rw [hadd, nu_okubo _ _ trace_testMatrix htC, nu_testMatrix, one_mul, one_mul,
    nu_add_trace, hνB, zero_add] at htrace
  have hentry : (B.1 * C).trace = 0 := by linear_combination -htrace
  simpa [C, trace_mul_traceless _ _ htB, Matrix.trace_mul_single] using hentry

private theorem exists_okubo_testMatrix (C : Mat3) (hC : C.trace = 0) :
    ∃ B : Mat3, B.trace = 0 ∧ okubo testMatrix B = C := by
  obtain ⟨B, hB⟩ := LinearMap.surjective_of_injective okuboLeft_testMatrix_injective
    (⟨C, hC⟩ : traceKernel)
  exact ⟨B.1, B.2, congrArg Subtype.val hB⟩

private def chartSpan : Submodule ℂ (Space 3 3) :=
  Submodule.span ℂ {x | ∃ w, Tangent w ∧ affineChart w = x}

private theorem affineChart_mem_chartSpan (w : Space 3 3) (hw : Tangent w) :
    affineChart w ∈ chartSpan := Submodule.subset_span ⟨w, hw, rfl⟩

private theorem pPhase_mem_chartSpan : pPhase 0 ∈ chartSpan := by
  have h := affineChart_mem_chartSpan 0 (by simp [Tangent])
  have h0 : chartQuadratic 0 = 0 := by
    simpa using chartQuadratic_smul 0 (0 : Space 3 3)
  simpa [affineChart, h0] using h

private theorem tangent_smul (c : ℂ) {w : Space 3 3} (hw : Tangent w) :
    Tangent (c • w) := by
  obtain ⟨hα, hU⟩ := (tangent_iff w).1 hw
  exact (tangent_iff _).2 ⟨fun s => by simp [alpha_smul, hα s], by simp [U_smul, hU]⟩

private theorem tangent_add {v w : Space 3 3} (hv : Tangent v) (hw : Tangent w) :
    Tangent (v + w) := by
  obtain ⟨hα, hU⟩ := (tangent_iff v).1 hv
  obtain ⟨hα', hU'⟩ := (tangent_iff w).1 hw
  exact (tangent_iff _).2 ⟨fun s => by simp [alpha_add, hα s, hα' s], by simp [U_add, hU, hU']⟩

private theorem tangent_mem_chartSpan {w : Space 3 3} (hw : Tangent w) : w ∈ chartSpan := by
  have h := chartSpan.smul_mem (1 / 2 : ℂ) (chartSpan.sub_mem (affineChart_mem_chartSpan w hw)
    (affineChart_mem_chartSpan ((-1 : ℂ) • w) (tangent_smul (-1) hw)))
  have hnorm : (1 / 2 : ℂ) • (affineChart w - affineChart ((-1 : ℂ) • w)) = w := by
    rw [affineChart, affineChart, chartQuadratic_smul]
    norm_num
    module
  rwa [hnorm] at h

private theorem correction_mem_chartSpan {w : Space 3 3} (hw : Tangent w) :
    chartQuadratic w ∈ chartSpan := by
  have h := chartSpan.sub_mem (affineChart_mem_chartSpan w hw)
    (chartSpan.add_mem pPhase_mem_chartSpan (tangent_mem_chartSpan hw))
  simpa [affineChart] using h

private theorem polarization_mem_chartSpan {v w : Space 3 3} (hv : Tangent v) (hw : Tangent w) :
    chartPolar v w ∈ chartSpan := by
  have h := chartSpan.sub_mem (chartSpan.sub_mem (correction_mem_chartSpan (tangent_add hv hw))
    (correction_mem_chartSpan hv)) (correction_mem_chartSpan hw)
  have hline : chartQuadratic (v + w) = chartQuadratic v + chartPolar v w + chartQuadratic w := by
    simpa using chartQuadratic_line v w 1
  rwa [hline, show chartQuadratic v + chartPolar v w + chartQuadratic w -
    chartQuadratic v - chartQuadratic w = chartPolar v w by abel] at h

private def tangentPoint (A B : Mat3) : Space 3 3 := ofCoordinates 0 ![0, A, B]

private theorem tangentPoint_coordinates (A B : Mat3) (hA : A.trace = 0) (hB : B.trace = 0) :
    (∀ s, alpha (tangentPoint A B) s = 0) ∧
      (∀ s, U (tangentPoint A B) s = (![0, A, B] : Fin 3 → Mat3) s) := by
  have ht (s : Fin 3) : ((![0, A, B] : Fin 3 → Mat3) s).trace = 0 := by
    fin_cases s <;> simp [hA, hB]
  exact ⟨alpha_ofCoordinates _ _ ht, U_ofCoordinates _ _ ht⟩

private theorem tangent_tangentPoint (A B : Mat3) (hA : A.trace = 0) (hB : B.trace = 0) :
    Tangent (tangentPoint A B) := by
  obtain ⟨hα, hU⟩ := tangentPoint_coordinates A B hA hB
  exact (tangent_iff _).2 ⟨hα, hU 0⟩

@[simp] private theorem nu_zero : nu 0 = 0 := by simp [nu]

@[simp] private theorem okubo_zero_left (A : Mat3) : okubo 0 A = 0 := by simp [okubo, traceless]

@[simp] private theorem okubo_zero_right (A : Mat3) : okubo A 0 = 0 := by simp [okubo, traceless]

private theorem scalar_axis_one :
    ofCoordinates ![0, 1, 0] 0 ∈ chartSpan := by
  have hw := tangent_tangentPoint 0 testMatrix (by simp) trace_testMatrix
  have hU := (tangentPoint_coordinates 0 testMatrix (by simp) trace_testMatrix).2
  have hq : chartQuadratic (tangentPoint 0 testMatrix) = ofCoordinates ![0, 1, 0] 0 := by
    apply eq_of_fourier_coordinates <;> funext s <;> fin_cases s <;>
      simp [alpha_ofCoordinates, U_ofCoordinates, hU, nu_testMatrix]
  exact hq ▸ correction_mem_chartSpan hw

private theorem scalar_axis_two :
    ofCoordinates ![0, 0, 1] 0 ∈ chartSpan := by
  have hw := tangent_tangentPoint testMatrix 0 trace_testMatrix (by simp)
  have hU := (tangentPoint_coordinates testMatrix 0 trace_testMatrix (by simp)).2
  have hq : chartQuadratic (tangentPoint testMatrix 0) = ofCoordinates ![0, 0, 1] 0 := by
    apply eq_of_fourier_coordinates <;> funext s <;> fin_cases s <;>
      simp [alpha_ofCoordinates, U_ofCoordinates, hU, nu_testMatrix]
  exact hq ▸ correction_mem_chartSpan hw

private theorem matrix_axis (C : Mat3) (hC : C.trace = 0) :
    ofCoordinates 0 ![C, 0, 0] ∈ chartSpan := by
  obtain ⟨B, hB, hAB⟩ := exists_okubo_testMatrix C hC
  have hv := tangent_tangentPoint testMatrix 0 trace_testMatrix (by simp)
  have hw := tangent_tangentPoint 0 B (by simp) hB
  have hUv := (tangentPoint_coordinates testMatrix 0 trace_testMatrix (by simp)).2
  have hUw := (tangentPoint_coordinates 0 B (by simp) hB).2
  have hm (s : Fin 3) : ((![C, 0, 0] : Fin 3 → Mat3) s).trace = 0 := by
    fin_cases s <;> simp [hC]
  have hq : chartPolar (tangentPoint testMatrix 0) (tangentPoint 0 B) = ofCoordinates 0 ![C, 0, 0] := by
    apply eq_of_fourier_coordinates <;> funext s <;> fin_cases s <;>
      simp [alpha_ofCoordinates _ _ hm, U_ofCoordinates _ _ hm, hUv, hUw, hAB]
  exact hq ▸ polarization_mem_chartSpan hv hw

theorem span_affineChart_eq_top :
    Submodule.span ℂ {x | ∃ w, Tangent w ∧ affineChart w = x} = ⊤ := by
  change chartSpan = ⊤
  rw [Submodule.eq_top_iff']
  intro x
  let A₁ := ofCoordinates ![0, 1, 0] 0
  let A₂ := ofCoordinates ![0, 0, 1] 0
  let V₀ := ofCoordinates 0 ![U x 0, 0, 0]
  let w := tangentPoint (U x 1) (U x 2)
  have h₀ (s : Fin 3) : ((![U x 0, 0, 0] : Fin 3 → Mat3) s).trace = 0 := by
    fin_cases s <;> simp [U]
  obtain ⟨hα, hU⟩ := tangentPoint_coordinates (U x 1) (U x 2) (by simp [U]) (by simp [U])
  have hx : x = (alpha x 0) • pPhase 0 + (alpha x 1) • A₁ + (alpha x 2) • A₂ + V₀ + w := by
    apply eq_of_fourier_coordinates <;> funext s <;> fin_cases s <;>
      simp [A₁, A₂, V₀, w, hα, hU, alpha_ofCoordinates, U_ofCoordinates, h₀, alpha_add,
        alpha_smul, U_add, U_smul]
  rw [hx]
  refine chartSpan.add_mem (chartSpan.add_mem (chartSpan.add_mem (chartSpan.add_mem
    (chartSpan.smul_mem _ pPhase_mem_chartSpan) (chartSpan.smul_mem _ scalar_axis_one))
      (chartSpan.smul_mem _ scalar_axis_two)) (matrix_axis _ (by simp [U]))) ?_
  exact tangent_mem_chartSpan (tangent_tangentPoint _ _ (by simp [U]) (by simp [U]))

end QuantumLoops.Density
