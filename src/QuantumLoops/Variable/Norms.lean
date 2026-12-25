/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Variable.Complexification

/-! The octonion norm `ν` and the Frobenius norm of the complex extensions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open Challenge.EntangledLoops QuantumLoops.Measure QuantumLoops.Isotopy QuantumLoops.Square

namespace QuantumLoops.Variable

private theorem realNorm_add (a b : RealCoords) :
    (∑ k, (a + b) k ^ 2) = (∑ k, a k ^ 2) + (∑ k, b k ^ 2) + 2 * ∑ k, a k * b k := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by simp only [Pi.add_apply]; ring

private theorem realInner_preserved (f : RealCoords →ₗ[ℝ] RealCoords)
    (hf : ∀ a, (∑ k, f a k ^ 2) = ∑ k, a k ^ 2) (a b : RealCoords) :
    (∑ k, f a k * f b k) = ∑ k, a k * b k := by
  have h := hf (a + b)
  rw [map_add, realNorm_add, realNorm_add, hf, hf] at h
  linarith

private theorem real_norm_of_inRealCoords (f : Octonion ≃ₗ[ℝ] Octonion)
    (hf : ∀ u, octNormSq (f u) = octNormSq u) (a : RealCoords) :
    (∑ k, inRealCoords f a k ^ 2) = ∑ k, a k ^ 2 := by
  change (∑ k, realCoords (f (realCoords.symm a)) k ^ 2) = _
  rw [octNormSq_realCoords, hf, ← octNormSq_realCoords, realCoords.apply_symm_apply]

private theorem sum_sq_re (a : Coords) :
    (∑ k, a k ^ 2).re = (∑ k, coordRe a k ^ 2) - (∑ k, coordIm a k ^ 2) := by
  change Complex.reLm (∑ k, a k ^ 2) = _
  rw [map_sum]
  change (∑ k, (a k ^ 2).re) = _
  simp [pow_two, Complex.mul_re, Finset.sum_sub_distrib, coordRe, coordIm]

private theorem sum_sq_im (a : Coords) :
    (∑ k, a k ^ 2).im = 2 * (∑ k, coordRe a k * coordIm a k) := by
  change Complex.imLm (∑ k, a k ^ 2) = _
  rw [map_sum]
  change (∑ k, (a k ^ 2).im) = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [pow_two, Complex.mul_im, coordRe, coordIm]; ring

/-- A real octonion isometry preserves the octonion norm `ν` after complex linear extension. -/
theorem extendOct_octCNorm (f : Octonion ≃ₗ[ℝ] Octonion)
    (hf : ∀ u, octNormSq (f u) = octNormSq u) (u : OctC) :
    octCNorm (extendOct f u) = octCNorm u := by
  obtain ⟨a, rfl⟩ := octOf_surjective u
  rw [extendOct_octOf, octCNorm_octOf, octCNorm_octOf]
  let g : RealCoords →ₗ[ℝ] RealCoords := (inRealCoords f).toLinearMap
  have hg (b : RealCoords) : (∑ k, g b k ^ 2) = ∑ k, b k ^ 2 := real_norm_of_inRealCoords f hf b
  change (∑ k, extendCoordsL g a k ^ 2) = ∑ k, a k ^ 2
  apply Complex.ext
  · rw [sum_sq_re, sum_sq_re, coordRe_extendCoordsL, coordIm_extendCoordsL, hg, hg]
  · rw [sum_sq_im, sum_sq_im, coordRe_extendCoordsL, coordIm_extendCoordsL, realInner_preserved g hg]

def octFrobSq (u : OctC) : ℝ := frob u.1 + frob u.2

private theorem sum_norm_sq_coords (a : Coords) :
    (∑ k, ‖a k‖ ^ 2) = (∑ k, coordRe a k ^ 2) + (∑ k, coordIm a k ^ 2) := by
  simp_rw [Complex.sq_norm, Complex.normSq_apply, ← pow_two, Finset.sum_add_distrib]
  rfl

/-- A real octonion isometry extends to a Frobenius isometry on complexified octonions. -/
theorem extendOct_octFrobSq (f : Octonion ≃ₗ[ℝ] Octonion)
    (hf : ∀ u, octNormSq (f u) = octNormSq u) (u : OctC) :
    octFrobSq (extendOct f u) = octFrobSq u := by
  obtain ⟨a, rfl⟩ := octOf_surjective u
  rw [extendOct_octOf, octFrobSq, octFrobSq, frob_octOf, frob_octOf]
  let g : RealCoords →ₗ[ℝ] RealCoords := (inRealCoords f).toLinearMap
  have hg (b : RealCoords) : (∑ k, g b k ^ 2) = ∑ k, b k ^ 2 := real_norm_of_inRealCoords f hf b
  change 2 * (∑ k, ‖extendCoordsL g a k‖ ^ 2) = 2 * ∑ k, ‖a k‖ ^ 2
  rw [sum_norm_sq_coords, sum_norm_sq_coords, coordRe_extendCoordsL, coordIm_extendCoordsL, hg, hg]

end QuantumLoops.Variable
