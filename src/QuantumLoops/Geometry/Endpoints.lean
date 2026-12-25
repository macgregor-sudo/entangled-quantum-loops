/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Geometry.SquareGauss

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace Matrix
open Challenge.EntangledLoops QuantumLoops.Waves QuantumLoops.Cubic

namespace QuantumLoops.Geometry

private def pairModes (A B : Mat3) : Space 3 3 := ofCoordinates 0 ![0, A, B]

private theorem pairModes_trace (A B : Mat3) (hA : A.trace = 0) (hB : B.trace = 0) (s : Fin 3) :
    ((![0, A, B] : Fin 3 → Mat3) s).trace = 0 := by fin_cases s <;> simp [hA, hB]

private theorem pairModes_alpha (A B : Mat3) (hA : A.trace = 0) (hB : B.trace = 0) (s : Fin 3) :
    alpha (pairModes A B) s = 0 := alpha_ofCoordinates _ _ (pairModes_trace A B hA hB) s

private theorem pairModes_U (A B : Mat3) (hA : A.trace = 0) (hB : B.trace = 0) (s : Fin 3) :
    U (pairModes A B) s = ![0, A, B] s := U_ofCoordinates _ _ (pairModes_trace A B hA hB) s

private theorem pairModes_real (A B : Mat3) (hA : A.trace = 0) (hB : B.trace = 0)
    (hAH : A.IsHermitian) (hBH : B.IsHermitian) : RealTangent (pairModes A B) := by
  refine ⟨(tangent_iff _).2 ⟨pairModes_alpha A B hA hB, pairModes_U A B hA hB 0⟩, ?_, ?_⟩
  · rw [pairModes_U A B hA hB 1]; exact hAH
  · rw [pairModes_U A B hA hB 2]; exact hBH

private theorem pairModes_inner (A B C D : Mat3) (hA : A.trace = 0) (hB : B.trace = 0)
    (hC : C.trace = 0) (hD : D.trace = 0) (hAH : A.IsHermitian) (hBH : B.IsHermitian) :
    ⟪pairModes A B, pairModes C D⟫_ℂ = (A * C).trace + (B * D).trace := by
  rw [inner_eq_modes, Fin.sum_univ_three]
  simp [pairModes_alpha A B hA hB, pairModes_alpha C D hC hD, pairModes_U A B hA hB,
    pairModes_U C D hC hD, Waves.frob, hAH.eq, hBH.eq]

private def endpointScale : ℂ := ((Real.sqrt (1 / 2) : ℝ) : ℂ)
private def unit01 : Mat3 := endpointScale • !![0, 1, 0; 1, 0, 0; 0, 0, 0]
private def unit02 : Mat3 := endpointScale • !![0, 0, 1; 0, 0, 0; 1, 0, 0]

private theorem unit_mode_data : unit01.trace = 0 ∧ unit02.trace = 0 ∧
    unit01.IsHermitian ∧ unit02.IsHermitian ∧ (unit01 * unit01).trace = 1 ∧
      (unit02 * unit02).trace = 1 ∧ (unit01 * unit02).trace = 0 := by
  have hs : endpointScale ^ 2 = (1 / 2 : ℂ) := by
    rw [endpointScale, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [unit01, Matrix.trace_fin_three]
  · simp [unit02, Matrix.trace_fin_three]
  · change unit01ᴴ = unit01
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unit01, endpointScale, Matrix.conjTranspose_apply]
  · change unit02ᴴ = unit02
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unit02, endpointScale, Matrix.conjTranspose_apply]
  · simp [unit01, Matrix.trace_fin_three]
    rw [← pow_two, hs]
    norm_num
  · simp [unit02, Matrix.trace_fin_three]
    rw [← pow_two, hs]
    norm_num
  · simp [unit01, unit02, Matrix.trace_fin_three]

private theorem norm_of_inner_self_one {x : Space 3 3} (h : ⟪x, x⟫_ℂ = 1) : ‖x‖ = 1 := by
  have he := congrArg Complex.re h
  change RCLike.re ⟪x, x⟫_ℂ = (1 : ℝ) at he
  rw [inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 1)).1 (by simpa using he)

/-- At the reference state `p` there are real orthonormal tangent pairs
at which the Gauss expression takes its extreme values `4` and `1`. -/
theorem gaussCurvatureHalfTrace_attains_endpoints :
    ∃ x y z : Space 3 3, RealTangent x ∧ RealTangent y ∧ RealTangent z ∧
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1 ∧ (⟪x, y⟫_ℂ).re = 0 ∧ (⟪x, z⟫_ℂ).re = 0 ∧
      gaussCurvatureHalfTrace x y = 4 ∧ gaussCurvatureHalfTrace x z = 1 := by
  rcases unit_mode_data with ⟨hA, hB, hAH, hBH, hAA, hBB, hAB⟩
  let x := pairModes unit01 0
  let y := pairModes unit02 0
  let z := pairModes 0 unit01
  have hx := pairModes_real unit01 0 hA (by simp) hAH (by simp)
  have hy := pairModes_real unit02 0 hB (by simp) hBH (by simp)
  have hz := pairModes_real 0 unit01 (by simp) hA (by simp) hAH
  have hzero : (0 : Mat3).trace = 0 := by simp
  have hzeroH : (0 : Mat3).IsHermitian := by simp
  have hx1 : ‖x‖ = 1 := norm_of_inner_self_one (by
    dsimp only [x]
    rw [pairModes_inner _ _ _ _ hA hzero hA hzero hAH hzeroH, hAA]
    simp)
  have hy1 : ‖y‖ = 1 := norm_of_inner_self_one (by
    dsimp only [y]
    rw [pairModes_inner _ _ _ _ hB hzero hB hzero hBH hzeroH, hBB]
    simp)
  have hz1 : ‖z‖ = 1 := norm_of_inner_self_one (by
    dsimp only [z]
    rw [pairModes_inner _ _ _ _ hzero hA hzero hA hzeroH hAH, hAA]
    simp)
  have hxy : (⟪x, y⟫_ℂ).re = 0 := by
    dsimp only [x, y]
    rw [pairModes_inner _ _ _ _ hA hzero hB hzero hAH hzeroH, hAB]
    simp
  have hxz : (⟪x, z⟫_ℂ).re = 0 := by
    dsimp only [x, z]
    rw [pairModes_inner _ _ _ _ hA hzero hzero hA hAH hzeroH]
    simp
  have hux := pairModes_U unit01 0 hA (by simp)
  have huy := pairModes_U unit02 0 hB (by simp)
  have huz := pairModes_U 0 unit01 (by simp) hA
  refine ⟨x, y, z, hx, hy, hz, hx1, hy1, hz1, hxy, hxz, ?_, ?_⟩
  · rw [(gaussCurvatureHalfTrace_eqs x y hx hy hx1 hy1 hxy).1, inner_eq_modes, Fin.sum_univ_three]
    norm_num [x, y, hux, huy, okubo, traceless, nu, Waves.frob, hAA, hBB]
  · rw [(gaussCurvatureHalfTrace_eqs x z hx hz hx1 hz1 hxz).1, inner_eq_modes, Fin.sum_univ_three]
    norm_num [x, z, hux, huz, okubo, traceless, nu, Waves.frob, hAA]

end QuantumLoops.Geometry
