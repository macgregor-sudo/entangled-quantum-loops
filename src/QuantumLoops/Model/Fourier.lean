/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Model.FourierReal

/-! # The complex extension of the Fourier Albert identification -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate

open Challenge.EntangledLoops
open QuantumLoops.Waves

namespace QuantumLoops.Model

def realModelEndo : Hermitian3 →ₗ[ℝ] Hermitian3 :=
  thetaRealLinear.comp Measure.albertCoord

theorem realModelEndo_injective : Function.Injective realModelEndo := by
  intro a b h
  have hzero : realModelEndo (a - b) = 0 := by rw [map_sub, h, sub_self]
  have hn := thetaReal_norm (Measure.albertCoord_mem_Jset (a - b))
  change ‖Measure.albertCoord (realModelEndo (a - b))‖ = _ at hn
  rw [hzero, map_zero, norm_zero] at hn
  exact sub_eq_zero.mp (Measure.albertCoord_injective (by simpa using norm_eq_zero.mp hn.symm))

def realModelEquiv : Hermitian3 ≃ₗ[ℝ] Hermitian3 :=
  LinearEquiv.ofInjectiveEndo realModelEndo realModelEndo_injective

private theorem realExt_eq {x : Space 3 3} (hx : x ∈ Jset) :
    Measure.realExt realModelEquiv x = Measure.albertCoord (thetaReal x) := by
  change Measure.albertCoord (thetaReal (Measure.albertCoord (Measure.albertCoordInv x))) = _
  rw [Measure.albertCoord_albertCoordInv hx]

/-- Norm preservation on the real form gives norm preservation on its complexification. -/
theorem norm_complexExt_of_real (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hreal : ∀ x ∈ Jset, ‖Measure.realExt f x‖ = ‖x‖) (x : Space 3 3) :
    ‖Measure.complexExt f x‖ = ‖x‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  conv_lhs => rw [← Measure.jRe_add_I_jIm x]
  conv_rhs => rw [← Measure.jRe_add_I_jIm x]
  rw [Measure.complexExt_re_im f (Measure.jRe_mem x) (Measure.jIm_mem x),
    Measure.norm_sq_re_im (Measure.realExt_mem _ _) (Measure.realExt_mem _ _),
    Measure.norm_sq_re_im (Measure.jRe_mem x) (Measure.jIm_mem x),
    hreal _ (Measure.jRe_mem x), hreal _ (Measure.jIm_mem x)]

theorem norm_complexExt (x : Space 3 3) :
    ‖Measure.complexExt realModelEquiv x‖ = ‖x‖ := by
  apply norm_complexExt_of_real
  intro y hy
  rw [realExt_eq hy, thetaReal_norm hy]

/-- The complex-linear Fourier identification in the coordinates of `Measure.albertCoordC`. -/
def thetaIsometry : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3 where
  toLinearMap := Measure.complexExt realModelEquiv
  invFun := Measure.complexExt realModelEquiv.symm
  left_inv := Measure.complexExt_symm_complexExt realModelEquiv
  right_inv x := by
    have h := Measure.complexExt_symm_complexExt realModelEquiv.symm x
    rwa [LinearEquiv.symm_symm] at h
  norm_map' := norm_complexExt

theorem thetaIsometry_of_real {x : Space 3 3} (hx : x ∈ Jset) :
    thetaIsometry x = Measure.albertCoord (thetaReal x) :=
  (Measure.complexExt_of_mem realModelEquiv hx).trans (realExt_eq hx)

/-- The complexified Albert matrix given by the real and imaginary parts of the Fourier model. -/
def thetaComplex (x : Space 3 3) : Measure.AlbertC :=
  (thetaReal (Measure.jRe x), thetaReal (Measure.jIm x))

theorem albertCoordC_thetaComplex (x : Space 3 3) :
    Measure.albertCoordC (thetaComplex x) = thetaIsometry x := by
  change Measure.albertCoordC (thetaComplex x) = Measure.complexExtFun realModelEquiv x
  rw [Measure.albertCoordC, Measure.complexExtFun,
    realExt_eq (Measure.jRe_mem x), realExt_eq (Measure.jIm_mem x)]
  rfl

theorem thetaComplex_of_real {x : Space 3 3} (hx : x ∈ Jset) :
    thetaComplex x = (thetaReal x, 0) := by
  apply Measure.albertCoordC_bijective.injective
  rw [albertCoordC_thetaComplex, Measure.albertCoordC_real, thetaIsometry_of_real hx]

theorem thetaComplex_bijective : Function.Bijective thetaComplex := by
  have h : thetaComplex = Measure.albertCoordCEquiv.symm ∘ thetaIsometry := by
    funext x
    apply Measure.albertCoordC_bijective.injective
    rw [albertCoordC_thetaComplex, Function.comp_apply, Measure.albertCoordC_symm]
  rw [h]
  exact Measure.albertCoordCEquiv.symm.bijective.comp thetaIsometry.bijective

theorem thetaComplex_inner (x y : Space 3 3) :
    Measure.complexAlbertInner (thetaComplex x) (thetaComplex y) = ⟪x, y⟫_ℂ := by
  rw [← Measure.inner_albertCoordC, albertCoordC_thetaComplex, albertCoordC_thetaComplex,
    LinearIsometryEquiv.inner_map_map]

private theorem thetaIsometry_Ncubic_real {x : Space 3 3} (hx : x ∈ Jset) :
    Ncubic (thetaIsometry x) = Ncubic x := by
  rw [thetaIsometry_of_real hx, Measure.Ncubic_albertCoord, thetaReal_det hx]

/-- A complex-linear map preserving `Ncubic` on the real form preserves it everywhere.
For a real pair, evaluating the mixed terms at coefficients `1` and `-1` determines
the value at `I`. -/
theorem Ncubic_map_of_real (T : Space 3 3 →ₗ[ℂ] Space 3 3)
    (hT : ∀ x ∈ Jset, Ncubic (T x) = Ncubic x) (x : Space 3 3) :
    Ncubic (T x) = Ncubic x := by
  let a := Measure.jRe x
  let b := Measure.jIm x
  have ha : a ∈ Jset := Measure.jRe_mem x
  have hb : b ∈ Jset := Measure.jIm_mem x
  have hp := hT _ (Measure.add_mem_Jset ha (Measure.ofReal_smul_mem_Jset 1 hb))
  have hm := hT _ (Measure.add_mem_Jset ha (Measure.ofReal_smul_mem_Jset (-1) hb))
  change Ncubic (T (a + ((1 : ℝ) : ℂ) • b)) = Ncubic (a + ((1 : ℝ) : ℂ) • b) at hp
  change Ncubic (T (a + ((-1 : ℝ) : ℂ) • b)) = Ncubic (a + ((-1 : ℝ) : ℂ) • b) at hm
  simp only [Complex.ofReal_one, Complex.ofReal_neg, map_add, map_smul, Triangle.Ncubic_add_smul,
    hT a ha, hT b hb] at hp hm
  have hx : a + Complex.I • b = x := Measure.jRe_add_I_jIm x
  rw [← hx, map_add, map_smul, Triangle.Ncubic_add_smul, Triangle.Ncubic_add_smul, hT a ha, hT b hb]
  linear_combination ((Complex.I + Complex.I ^ 2) / 2) * hp +
    ((-Complex.I + Complex.I ^ 2) / 2) * hm

/-- The complex Fourier isometry preserves the triangle cubic. -/
theorem thetaIsometry_Ncubic (x : Space 3 3) : Ncubic (thetaIsometry x) = Ncubic x :=
  Ncubic_map_of_real thetaIsometry.toLinearMap (fun _ => thetaIsometry_Ncubic_real) x

/-- `thm:determinant` on the complexification. -/
theorem thetaComplex_det (x : Space 3 3) :
    Measure.complexAlbertDet (thetaComplex x) = Ncubic x := by
  rw [← Measure.Ncubic_albertCoordC, albertCoordC_thetaComplex, thetaIsometry_Ncubic]

theorem thetaIsometry_one : thetaIsometry one = one := by
  rw [thetaIsometry_of_real Measure.tauMap_one, thetaReal_one, Measure.albertCoord_one]

theorem thetaComplex_one : thetaComplex one = (hermitianOne, 0) := by
  rw [thetaComplex_of_real Measure.tauMap_one, thetaReal_one]

theorem thetaComplex_pPhase (s : Fin 3) :
    thetaComplex (pPhase s) = ((fun t => if t = s then 1 else 0, fun _ => 0), 0) := by
  rw [thetaComplex_of_real (pPhase_mem_Jset s), thetaReal_pPhase]

theorem thetaComplex_trace (x : Space 3 3) :
    Measure.complexAlbertTrace (thetaComplex x) = ⟪one, x⟫_ℂ := by
  rw [← Measure.inner_one_albertCoordC, albertCoordC_thetaComplex]
  exact (congrArg (fun y => ⟪y, thetaIsometry x⟫_ℂ) thetaIsometry_one).symm.trans
    (thetaIsometry.inner_map_map one x)

theorem thetaComplex_add (x y : Space 3 3) :
    thetaComplex (x + y) = thetaComplex x + thetaComplex y := by
  apply Measure.albertCoordC_bijective.injective
  rw [Measure.albertCoordC_add, albertCoordC_thetaComplex, albertCoordC_thetaComplex,
    albertCoordC_thetaComplex, map_add]

theorem thetaComplex_real_smul (r : ℝ) (x : Space 3 3) :
    thetaComplex ((r : ℂ) • x) = r • thetaComplex x := by
  apply Measure.albertCoordC_bijective.injective
  rw [Measure.albertCoordC_real_smul, albertCoordC_thetaComplex, albertCoordC_thetaComplex, map_smul]

theorem thetaComplex_I (x : Space 3 3) :
    thetaComplex (Complex.I • x) = Measure.complexAlbertI (thetaComplex x) := by
  apply Measure.albertCoordC_bijective.injective
  rw [Measure.albertCoordC_I, albertCoordC_thetaComplex, albertCoordC_thetaComplex, map_smul]

theorem thetaComplex_smul (c : ℂ) (x : Space 3 3) :
    thetaComplex (c • x) =
      c.re • thetaComplex x + c.im • Measure.complexAlbertI (thetaComplex x) := by
  conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
  rw [thetaComplex_add, thetaComplex_real_smul, thetaComplex_real_smul, thetaComplex_I]

theorem thetaComplex_conj (x : Space 3 3) :
    thetaComplex (tauMap x) = Measure.complexAlbertConj (thetaComplex x) := by
  apply Measure.albertCoordC_bijective.injective
  rw [← Measure.tauMap_albertCoordC, albertCoordC_thetaComplex, albertCoordC_thetaComplex]
  exact (Measure.sharp_e_fix thetaIsometry_Ncubic thetaIsometry_one).1 x

theorem thetaComplex_jmul (x y : Space 3 3) :
    thetaComplex (jmul x y) = Measure.complexAlbertMul (thetaComplex x) (thetaComplex y) := by
  apply Measure.albertCoordC_bijective.injective
  rw [← Measure.jmul_albertCoordC, albertCoordC_thetaComplex, albertCoordC_thetaComplex,
    albertCoordC_thetaComplex]
  exact (Measure.sharp_e_fix thetaIsometry_Ncubic thetaIsometry_one).2.2.2 x y

theorem thetaReal_jmul {x y : Space 3 3} (hx : x ∈ Jset) (hy : y ∈ Jset) :
    thetaReal (jmul x y) = jordanMul (thetaReal x) (thetaReal y) := by
  have h := (Measure.sharp_e_fix (g := thetaIsometry) thetaIsometry_Ncubic thetaIsometry_one).2.2.2 x y
  rw [thetaIsometry_of_real (Measure.jmul_mem_Jset hx hy),
    thetaIsometry_of_real hx, thetaIsometry_of_real hy, Measure.jmul_albertCoord] at h
  exact Measure.albertCoord_injective h

theorem thetaReal_inner {x y : Space 3 3} (hx : x ∈ Jset) (hy : y ∈ Jset) :
    (jordanTrace (jordanMul (thetaReal x) (thetaReal y)) : ℂ) = ⟪x, y⟫_ℂ := by
  rw [← Measure.inner_albertCoord, ← thetaIsometry_of_real hx, ← thetaIsometry_of_real hy,
    LinearIsometryEquiv.inner_map_map]

theorem thetaReal_trace {x : Space 3 3} (hx : x ∈ Jset) :
    (jordanTrace (thetaReal x) : ℂ) = ⟪one, x⟫_ℂ := by
  have ht := thetaComplex_trace x
  rw [thetaComplex_of_real hx] at ht
  simpa [Measure.complexAlbertTrace, jordanTrace] using ht

theorem thetaReal_bijOn : Set.BijOn thetaReal Jset Set.univ := by
  refine ⟨Set.mapsTo_univ _ _, ?_, ?_⟩
  · intro x hx y hy h
    apply thetaIsometry.injective
    rw [thetaIsometry_of_real hx, thetaIsometry_of_real hy, h]
  · intro a ha
    obtain ⟨b, hb⟩ := realModelEquiv.surjective a
    exact ⟨Measure.albertCoord b, Measure.albertCoord_mem_Jset _, hb⟩

end QuantumLoops.Model
