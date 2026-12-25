/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Spin.Action

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix
open Challenge.EntangledLoops QuantumLoops.Square

namespace QuantumLoops.Spin

def axis0 : NormalReal := Pi.single normal0 1
def axis1 : NormalReal := Pi.single normal1 1
def axis2 : NormalReal := Pi.single (Sum.inr (Sum.inr 0)) 1

theorem axis0_unit : axis0 ⬝ᵥ axis0 = 1 := by simp [axis0]
theorem axis1_unit : axis1 ⬝ᵥ axis1 = 1 := by simp [axis1]
theorem axis2_unit : axis2 ⬝ᵥ axis2 = 1 := by simp [axis2]
theorem axis1_dot_axis0 : axis1 ⬝ᵥ axis0 = 0 := by simp [axis0, axis1, normal0, normal1]
theorem axis2_dot_axis0 : axis2 ⬝ᵥ axis0 = 0 := by simp [axis0, axis2, normal0]
theorem axis2_dot_axis1 : axis2 ⬝ᵥ axis1 = 0 := by simp [axis1, axis2, normal1]

theorem lineReflection_smul {ι : Type*} [Fintype ι] (n x : ι → ℝ) (r : ℝ) :
    lineReflection n (r • x) = r • lineReflection n x := by
  rw [lineReflection, lineReflection, dotProduct_smul, smul_eq_mul, smul_sub, smul_smul]
  congr 2
  ring

theorem exists_align_real_normal (z : SpinSpace) (hz : 0 < spinEnergy z) :
    ∃ U : SpinSpace ≃ₗᵢ[ℂ] SpinSpace, (∀ w, spinEnergy (U w) = spinEnergy w) ∧
      vecRe (spinQuadratic (U z)) = Real.sqrt (spinEnergy z / 2) • axis0 := by
  let x := vecRe (spinQuadratic z)
  let r := Real.sqrt (spinEnergy z / 2)
  have hr : r ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hrr : r * r = spinEnergy z / 2 := Real.mul_self_sqrt (by linarith)
  have hxx : x ⬝ᵥ x = spinEnergy z / 2 := by
    have hnull := (complex_vec_null (spinQuadratic z) (spinQuadratic_null z)).1
    rw [spinEnergy, complex_vec_norm_sq, ← hnull]
    change x ⬝ᵥ x = (x ⬝ᵥ x + x ⬝ᵥ x) / 2
    ring
  have hx : (r⁻¹ • x) ⬝ᵥ (r⁻¹ • x) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hxx, ← hrr]
    field_simp
  obtain ⟨n, hn, hna, _⟩ := exists_lineReflection_to hx axis0_unit axis1_unit axis1_dot_axis0
  refine ⟨spinMatrixEquiv hn, spinMatrixEquiv_energy hn, ?_⟩
  have hscale : r • (r⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  rw [spinMatrixEquiv_re]
  change realNormalFlip (lineReflection n x) = r • axis0
  rw [← hscale, lineReflection_smul, hna, realNormalFlip_smul]
  exact congrArg (r • ·) realNormalFlip_normal0

theorem spinQuadratic_normal0 (z : SpinIndex → ℂ) :
    spinQuadratic z normal0 = z ⬝ᵥ z := by
  simp [spinQuadratic, normal0, dotProduct, Fintype.sum_sum_type]

theorem spinEnergy_le (z : SpinSpace) (hz : ‖z‖ = 1) : spinEnergy z ≤ 2 := by
  by_cases hpos : 0 < spinEnergy z
  · obtain ⟨U, _, hx⟩ := exists_align_real_normal z hpos
    have hrs := congrFun hx normal0
    change ((spinQuadratic (U z)) normal0).re =
      Real.sqrt (spinEnergy z / 2) * axis0 normal0 at hrs
    rw [spinQuadratic_normal0, complex_dot_self_re, show axis0 normal0 = 1 by simp [axis0],
      mul_one] at hrs
    have hnorm : ‖U z‖ ^ 2 = 1 := by rw [U.norm_map, hz, one_pow]
    rw [complex_vec_norm_sq] at hnorm
    have hle : Real.sqrt (spinEnergy z / 2) ≤ 1 := by
      linarith [dot_self_nonneg (vecIm (U z : SpinIndex → ℂ))]
    have hf := Real.sq_sqrt (show 0 ≤ spinEnergy z / 2 by linarith)
    nlinarith [Real.sqrt_nonneg (spinEnergy z / 2)]
  · linarith

/-- The detection probability of the square test `Π₁₀` is at most one eighth on every unit
vector. -/
theorem square_detectionProbability_le (a : Space 4 2) (ha : ‖a‖ = 1) :
    detectionProbability Pi10 a ≤ 1 / 8 := by
  have h := spinEnergy_le (spinCoordinates a) (by simpa using ha)
  rw [spinEnergy, spinQuadratic_norm_sq] at h
  linarith

end QuantumLoops.Spin
