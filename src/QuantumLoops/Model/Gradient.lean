/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Model.Fourier
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # The differential of the cubic `N` and the sharp map -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Model

/-- The continuous complex linear differential of `Ncubic`. The Riesz vector for the
Hilbert inner product is `τ(x^#)`, with `x^#` the sharp map. -/
def cubicDifferential (x : Space 3 3) : Space 3 3 →L[ℂ] ℂ :=
  innerSL ℂ (tauMap (sharpMap x))

theorem cubicDifferential_apply (x h : Space 3 3) :
    cubicDifferential x h = Triangle.bPair (qMap x) h := by
  rw [cubicDifferential, innerSL_apply_apply]
  exact (Measure.sharp_a x h).1.unique (Triangle.hasDerivAt_Ncubic x h)

private theorem differentiable_Ncubic : Differentiable ℂ Ncubic := by
  have hblock (l i j : Fin 3) : Differentiable ℂ (fun x : Space 3 3 => block x l i j) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Idx 3 3 => ℂ) (l, i, j)).differentiable
  unfold Ncubic
  simp only [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  fun_prop

/-- The actual Fréchet derivative, with the matrix formula obtained from all complex directions. -/
theorem hasFDerivAt_Ncubic (x : Space 3 3) : HasFDerivAt Ncubic (cubicDifferential x) x := by
  have hd := differentiable_Ncubic x
  have he : fderiv ℂ Ncubic x = cubicDifferential x := by
    ext h
    have hline : HasDerivAt (fun z : ℂ => x + z • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const h).const_add x
    have hdir := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    exact hdir.unique (Measure.sharp_a x h).1
  rw [← he]
  exact hd.hasFDerivAt

/-- The differentiated cubic has the sign convention of `−Ω` in the paper. -/
theorem fderiv_Ncubic_routes (x h : Space 3 3) :
    fderiv ℂ Ncubic x h = - ∑ j : Fin 3, (block (-qMap x) j * block h j).trace := by
  rw [(hasFDerivAt_Ncubic x).fderiv, cubicDifferential_apply, Triangle.bPair]
  simp [Matrix.trace_neg]

theorem cubicDifferential_euler (x : Space 3 3) : cubicDifferential x x = 3 * Ncubic x :=
  (Measure.sharp_a x x).2.symm

theorem cubicDifferential_norm (x : Space 3 3) : ‖cubicDifferential x‖ = ‖qMap x‖ := by
  rw [cubicDifferential, innerSL_apply_norm, Measure.norm_tauMap, Measure.norm_sharpMap]

/-- `prop:cubic`, the quartic as the squared operator norm of the differential. -/
theorem rDet_fderiv (x : Space 3 3) : rDet x = 2 / 5 * ‖fderiv ℂ Ncubic x‖ ^ 2 := by
  rw [Triangle.rDet_eq, (hasFDerivAt_Ncubic x).fderiv, cubicDifferential_norm]

theorem rDet_eq_zero_iff_fderiv (x : Space 3 3) : rDet x = 0 ↔ fderiv ℂ Ncubic x = 0 := by
  rw [rDet_fderiv]
  simp

/-- Multiplication by a complex scalar in the model `H₃(𝕆) ⊕ i H₃(𝕆)`. -/
def albertComplexSmul (c : ℂ) (z : Measure.AlbertC) : Measure.AlbertC :=
  c.re • z + c.im • Measure.complexAlbertI z

/-- The sharp map (Jordan adjugate), defined by the degree-two coefficients of the cubic Jordan
algebra. -/
def albertAdjoint (z : Measure.AlbertC) : Measure.AlbertC :=
  let z₂ := Measure.complexAlbertMul z z
  let tr := Measure.complexAlbertTrace z
  z₂ - albertComplexSmul tr z +
    albertComplexSmul ((tr ^ 2 - Measure.complexAlbertTrace z₂) / 2) (hermitianOne, 0)

private theorem thetaComplex_sub (x y : Space 3 3) :
    thetaComplex (x - y) = thetaComplex x - thetaComplex y := by
  have h := thetaComplex_add (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem sharp_eq_coefficients (x : Space 3 3) :
    sharpMap x = jmul x x - ⟪one, x⟫_ℂ • x +
      ((⟪one, x⟫_ℂ ^ 2 - ⟪one, jmul x x⟫_ℂ) / 2) • one := by
  have h : ((⟪one, x⟫_ℂ ^ 2 - ⟪one, jmul x x⟫_ℂ) / 2) = ⟪one, sharpMap x⟫_ℂ := by
    rw [Measure.inner_one_jmul]
    exact (Measure.trUnit_sharpMap x).symm
  rw [h, Measure.jmul_self, jsq]
  abel

theorem thetaComplex_sharp (x : Space 3 3) :
    thetaComplex (sharpMap x) = albertAdjoint (thetaComplex x) := by
  rw [sharp_eq_coefficients, thetaComplex_add, thetaComplex_sub, thetaComplex_jmul,
    thetaComplex_smul, thetaComplex_smul, thetaComplex_one, albertAdjoint, albertComplexSmul,
    albertComplexSmul, thetaComplex_trace, ← thetaComplex_jmul, thetaComplex_trace]

/-- In the Fourier model, the derivative is the bilinear trace form with the sharp map in the first
argument. -/
theorem fderiv_Ncubic_albert_trace (x h : Space 3 3) :
    fderiv ℂ Ncubic x h =
      Measure.complexAlbertTrace
        (Measure.complexAlbertMul (albertAdjoint (thetaComplex x)) (thetaComplex h)) := by
  rw [(hasFDerivAt_Ncubic x).fderiv, ← thetaComplex_sharp, ← thetaComplex_jmul,
    thetaComplex_trace, Measure.inner_one_jmul]
  rfl

theorem rDet_eq_zero_iff_albertAdjoint (x : Space 3 3) :
    rDet x = 0 ↔ albertAdjoint (thetaComplex x) = 0 := by
  rw [← thetaComplex_sharp]
  have hzero : thetaComplex 0 = 0 := by
    apply Measure.albertCoordC_bijective.injective
    rw [albertCoordC_thetaComplex, map_zero]
    simp [Measure.albertCoordC]
  rw [← hzero, thetaComplex_bijective.injective.eq_iff,
    Measure.sharpMap_eq_zero_iff, Triangle.rDet_eq]
  simp

/-- The scalars in compact `E₆` among the scalar transformations of the Hilbert space. -/
theorem scalar_preserves_Ncubic_iff (c : ℂ) :
    (∀ x : Space 3 3, Ncubic (c • x) = Ncubic x) ↔ c ^ 3 = 1 := by
  constructor
  · intro h
    simpa [Measure.Ncubic_smul, Measure.Ncubic_one] using h one
  · intro h x
    rw [Measure.Ncubic_smul, h, one_mul]

end QuantumLoops.Model
