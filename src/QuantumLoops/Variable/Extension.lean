/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Model.Fourier

/-! # Extension of norm- and determinant-preserving real Albert coordinates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

open Challenge.EntangledLoops

namespace QuantumLoops.Variable

/-- Real and imaginary coordinates of the complex extension of a real Albert linear equivalence. -/
def extendAlbert (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) (z : Measure.AlbertC) : Measure.AlbertC :=
  (f z.1, f z.2)

theorem extendAlbert_bijective (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) :
    Function.Bijective (extendAlbert f) := f.bijective.prodMap f.bijective

theorem albertCoordC_extendAlbert (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) (z : Measure.AlbertC) :
    Measure.albertCoordC (extendAlbert f z) = Measure.complexExt f (Measure.albertCoordC z) := by
  rw [Measure.albertCoordC, Measure.albertCoordC,
    Measure.complexExt_re_im f (Measure.albertCoord_mem_Jset _) (Measure.albertCoord_mem_Jset _),
    Measure.realExt_albertCoord, Measure.realExt_albertCoord]
  rfl

/-- The self-pairing for the real Albert trace form determines the Hilbert norm
of the complex linear extension. -/
theorem extendAlbert_norm (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ x, jordanTrace (jordanMul (f x) (f x)) = jordanTrace (jordanMul x x))
    (x : Space 3 3) : ‖Measure.complexExt f x‖ = ‖x‖ := by
  apply Model.norm_complexExt_of_real
  intro y hy
  rw [← Measure.range_albertCoord] at hy
  obtain ⟨z, rfl⟩ := hy
  rw [Measure.realExt_albertCoord]
  apply Measure.norm_eq_of_inner_self_eq
  rw [Measure.inner_albertCoord, Measure.inner_albertCoord, hf]

/-- The unitary extension in the triangle's complex Hilbert model. -/
def extendAlbertUnitary (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ x, jordanTrace (jordanMul (f x) (f x)) = jordanTrace (jordanMul x x)) :
    Space 3 3 ≃ₗᵢ[ℂ] Space 3 3 where
  toLinearMap := Measure.complexExt f
  invFun := Measure.complexExt f.symm
  left_inv := Measure.complexExt_symm_complexExt f
  right_inv x := by
    have h := Measure.complexExt_symm_complexExt f.symm x
    rwa [LinearEquiv.symm_symm] at h
  norm_map' := extendAlbert_norm f hf

theorem complexExt_Ncubic (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ x, Measure.albertDet (f x) = Measure.albertDet x) (x : Space 3 3) :
    Ncubic (Measure.complexExt f x) = Ncubic x := by
  apply Model.Ncubic_map_of_real
  intro y hy
  rw [← Measure.range_albertCoord] at hy
  obtain ⟨z, rfl⟩ := hy
  rw [Measure.complexExt_of_mem f (Measure.albertCoord_mem_Jset z),
    Measure.realExt_albertCoord, Measure.Ncubic_albertCoord, Measure.Ncubic_albertCoord, hf]

theorem extendAlbert_det (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ x, Measure.albertDet (f x) = Measure.albertDet x) (z : Measure.AlbertC) :
    Measure.complexAlbertDet (extendAlbert f z) = Measure.complexAlbertDet z := by
  rw [← Measure.Ncubic_albertCoordC, albertCoordC_extendAlbert, complexExt_Ncubic f hf,
    Measure.Ncubic_albertCoordC]

theorem extendAlbert_inner (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ x, jordanTrace (jordanMul (f x) (f x)) = jordanTrace (jordanMul x x))
    (z w : Measure.AlbertC) :
    Measure.complexAlbertInner (extendAlbert f z) (extendAlbert f w) = Measure.complexAlbertInner z w := by
  rw [← Measure.inner_albertCoordC, albertCoordC_extendAlbert, albertCoordC_extendAlbert,
    ← Measure.inner_albertCoordC]
  exact (extendAlbertUnitary f hf).inner_map_map _ _

private theorem complexExt_one (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hu : f hermitianOne = hermitianOne) : Measure.complexExt f one = one := by
  rw [Measure.complexExt_of_mem f Measure.tauMap_one]
  have h : Measure.realExt f (Measure.albertCoord hermitianOne) = Measure.albertCoord hermitianOne := by
    rw [Measure.realExt_albertCoord, hu]
  simpa only [Measure.albertCoord_one] using h

/-- Preserving the determinant, the trace form and the identity element forces preservation of the
product. -/
theorem extendAlbert_jmul (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hd : ∀ x, Measure.albertDet (f x) = Measure.albertDet x)
    (hf : ∀ x, jordanTrace (jordanMul (f x) (f x)) = jordanTrace (jordanMul x x))
    (hu : f hermitianOne = hermitianOne) (z w : Measure.AlbertC) :
    extendAlbert f (Measure.complexAlbertMul z w) =
      Measure.complexAlbertMul (extendAlbert f z) (extendAlbert f w) := by
  apply Measure.albertCoordC_bijective.injective
  simp only [← Measure.jmul_albertCoordC, albertCoordC_extendAlbert]
  exact (Measure.sharp_e_fix (g := extendAlbertUnitary f hf)
    (complexExt_Ncubic f hd) (complexExt_one f hu)).2.2.2 _ _

theorem realAlbert_jmul (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hd : ∀ x, Measure.albertDet (f x) = Measure.albertDet x)
    (hf : ∀ x, jordanTrace (jordanMul (f x) (f x)) = jordanTrace (jordanMul x x))
    (hu : f hermitianOne = hermitianOne) (x y : Hermitian3) :
    f (jordanMul x y) = jordanMul (f x) (f y) := by
  have h := congrArg Prod.fst (extendAlbert_jmul f hd hf hu (x, 0) (y, 0))
  have hzero : ∀ a, jordanMul (0 : Hermitian3) a = 0 := by
    intro a
    apply Measure.albertCoord_injective
    rw [← Measure.jmul_albertCoord, map_zero]
    simpa only [zero_smul] using
      Measure.Albert.jmul_smul_left 0 (Measure.albertCoord a) (Measure.albertCoord a)
  have h0 := hzero (0 : Hermitian3)
  simpa [extendAlbert, Measure.complexAlbertMul, h0, map_zero] using h

end QuantumLoops.Variable
