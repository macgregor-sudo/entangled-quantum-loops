/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Model.Gradient
public import QuantumLoops.Maximum.Readings

/-! # The Cartan cubic in the explicit Fourier Albert model -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate

open Challenge.EntangledLoops

namespace QuantumLoops.Model

/-- The trace of the cube, with powers taken in the Albert Jordan product. -/
def traceJordanCube (a : Hermitian3) : ℝ :=
  jordanTrace (jordanMul a (jordanMul a a))

/-- For a traceless element of the real form, the trace of the cube in the Fourier
model is three times the cubic `N`. -/
theorem thetaReal_trace_cube {v : Space 3 3} (hv : v ∈ J0) :
    (traceJordanCube (thetaReal v) : ℂ) = 3 * Ncubic v := by
  have hJ : v ∈ Jset := hv.1
  have ht : ⟪one, v⟫_ℂ = 0 := hv.2
  have hc : ⟪tauMap v, jsq v⟫_ℂ = (traceJordanCube (thetaReal v) : ℂ) := by
    rw [← Measure.jmul_self, ← Measure.inner_one_jmul,
      ← thetaReal_trace (Measure.jmul_mem_Jset hJ (Measure.jmul_mem_Jset hJ hJ)),
      thetaReal_jmul hJ (Measure.jmul_mem_Jset hJ hJ), thetaReal_jmul hJ hJ]
    rfl
  have hn := Measure.Albert.Ncubic_eq v
  rw [ht, hc] at hn
  linear_combination -hn / 2

/-- `thm:maximum` (b), with the trace cube taken after transport to the Fourier model at `e0`. -/
theorem contrast_thetaReal_trace_cube {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6)
    {v : Space 3 3} (hv : v ∈ J0) (hn : ‖v‖ = 1) :
    Maximum.contrast (ζ • g e0) (ζ • g v) =
      Real.sqrt 6 * traceJordanCube (thetaReal v) := by
  rw [Maximum.contrast_transport hζ hg hv hn,
    show (3 : ℂ) * (Real.sqrt 6 : ℂ) * Ncubic v = (Real.sqrt 6 : ℂ) * (3 * Ncubic v) by ring,
    ← thetaReal_trace_cube hv, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The restriction of the triangle quartic to the unit sphere of the traceless
real form is constant. -/
theorem rDet_unit_J0 {v : Space 3 3} (hv : v ∈ J0) (hn : ‖v‖ = 1) : rDet v = 1 / 10 := by
  have h0 : ⟪e0, v⟫_ℂ = 0 := by rw [e0, inner_smul_left, hv.2, mul_zero]
  have h := (Measure.FE_angular_e0 hv.1 h0 hn).2 (Real.pi / 2)
  norm_num [Real.cos_pi_div_two, Real.sin_pi_div_two] at h ⊢
  exact h

/-- The formula for `r(cos t a + sin t v)` in terms of the cubic `F_a` of `thm:maximum`
(`contrast`). -/
theorem rDet_angle_eq_contrast {a v : Space 3 3}
    (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15) (hv : v ∈ Maximum.directions a)
    (hn : ‖v‖ = 1) (t : ℝ) :
    rDet ((Real.cos t : ℂ) • a + (Real.sin t : ℂ) • v) =
      2 / 5 * (Real.cos t ^ 4 / 3 + Real.sin t ^ 4 / 4
        - Real.sqrt 2 / 3 * Real.cos t * Real.sin t ^ 3 * Maximum.contrast a v) := by
  obtain ⟨h0, ht⟩ := (Maximum.mem_directions ha hr).1 hv
  rw [Maximum.contrast_eq ha hr hv hn]
  exact (Measure.FE_angular_e ha hr v ht h0 hn).2 t

/-- The gradient of the homogeneous Cartan cubic on the traceless real
space. Subtract the scalar part from the sharp map before applying the scale. -/
def cartanGradient (x : Space 3 3) : Space 3 3 :=
  (3 * (Real.sqrt 6 : ℂ)) •
    (sharpMap x - (Measure.trUnit (sharpMap x) / 3) • one)

private theorem sharp_tau_of_J0 {x : Space 3 3} (hx : x ∈ J0) :
    tauMap (sharpMap x) = sharpMap x := by rw [← Measure.sharpMap_tauMap, hx.1]

theorem cartanGradient_mem_J0 {x : Space 3 3} (hx : x ∈ J0) : cartanGradient x ∈ J0 := by
  have hsharp := sharp_tau_of_J0 hx
  have ht := Measure.trUnit_tauMap (sharpMap x)
  rw [hsharp] at ht
  constructor
  · rw [cartanGradient, Measure.tauMap_smul, Measure.tauMap_sub, Measure.tauMap_smul,
      hsharp, Measure.tauMap_one, map_div₀, ← ht]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal]
  · change Measure.trUnit (cartanGradient x) = 0
    rw [cartanGradient, Measure.trUnit_smul, Measure.trUnit_sub, Measure.trUnit_smul, Measure.trUnit_one]
    ring

/-- Pairing with the projected sharp map represents the differential along the traceless real
space. -/
theorem cartanGradient_pairing {x y : Space 3 3} (hx : x ∈ J0) (hy : y ∈ J0) :
    ⟪cartanGradient x, y⟫_ℂ =
      (3 * (Real.sqrt 6 : ℂ)) * fderiv ℂ Ncubic x y := by
  rw [cartanGradient, inner_smul_left, inner_sub_left, inner_smul_left, hy.2, mul_zero, sub_zero,
    (hasFDerivAt_Ncubic x).fderiv, cubicDifferential]
  change (starRingEnd ℂ) (3 * (Real.sqrt 6 : ℂ)) * ⟪sharpMap x, y⟫_ℂ =
    (3 * (Real.sqrt 6 : ℂ)) * ⟪tauMap (sharpMap x), y⟫_ℂ
  rw [sharp_tau_of_J0 hx]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal]

private theorem trUnit_sharp_of_unit_J0 {x : Space 3 3} (hx : x ∈ J0) (hn : ‖x‖ = 1) :
    Measure.trUnit (sharpMap x) = -1 / 2 := by
  have htr : Measure.trUnit x = 0 := hx.2
  rw [Measure.trUnit_sharpMap, htr, hx.1, inner_self_eq_norm_sq_to_K, hn]
  norm_num

/-- Cartan's normalization: the gradient of the cubic on the traceless real
space has length three at every unit vector. -/
theorem norm_cartanGradient {x : Space 3 3} (hx : x ∈ J0) (hn : ‖x‖ = 1) :
    ‖cartanGradient x‖ = 3 := by
  have htr := trUnit_sharp_of_unit_J0 hx hn
  have hsharp : ‖sharpMap x‖ ^ 2 = 1 / 4 := by
    have h := rDet_unit_J0 hx hn
    rw [Triangle.rDet_eq, ← Measure.norm_sharpMap] at h
    linarith
  have hinner : ⟪sharpMap x, one⟫_ℂ = -1 / 2 := by
    rw [← inner_conj_symm]
    change conj (Measure.trUnit (sharpMap x)) = _
    rw [htr]
    simp only [map_div₀, map_neg, map_one, map_ofNat]
  have hsmall : ‖sharpMap x + (1 / 6 : ℂ) • one‖ ^ 2 = 1 / 6 := by
    rw [norm_add_sq (𝕜 := ℂ), hsharp, inner_smul_right, hinner, norm_smul, Measure.norm_one,
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hscale : ‖(3 : ℂ) * (Real.sqrt 6 : ℂ)‖ ^ 2 = 54 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  apply (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp
  rw [cartanGradient, htr, show (-1 / 2 : ℂ) / 3 = -(1 / 6) by ring, neg_smul, sub_neg_eq_add,
    norm_smul, mul_pow, hscale, hsmall]
  norm_num

end QuantumLoops.Model
