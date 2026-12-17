/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Maximum.Readings
public import QuantumLoops.Measure.AlbertStabilizer

/-!
# Recovering multiplication from the test

The rank-27 projector gives a convenient formula for the complex bilinear
product. On the real equality directions the completely polarized cubic gives
the same product by its inner products with the unit and those directions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate
open Challenge.EntangledLoops QuantumLoops.Measure QuantumLoops.Excess

namespace QuantumLoops.Maximum

variable {a : Space 3 3}

/-- Polarizing the first pure tensor in the two-copy inner product. -/
theorem pair_pure (u w x : Space 3 3) :
    ⟪symTensor u w, tpow 2 x⟫_ℂ = ⟪u, x⟫_ℂ * ⟪w, x⟫_ℂ := by
  rw [Triangle.symTensor_eq, inner_smul_left, inner_sub_left, inner_sub_left,
    Core.inner_tpow, Core.inner_tpow, Core.inner_tpow, inner_add_left]
  simp only [map_div₀, map_one, map_ofNat]
  ring

/-- The trace of the adjoint at a unit vector is its pairing with the projected square of
the corresponding unit. -/
theorem trace_sharp (ha : ‖a‖ = 1) (x : Space 3 3) :
    trE a (sharpE a x) =
      5 / 2 * ⟪tpow 2 (oneE a), Pi27 (tpow 2 x)⟫_ℂ := by
  have hp (u : Space 3 3) : symTensor u u = tpow 2 u := by
    ext i
    simp only [symTensor, tpow, Fin.prod_univ_two]
    ring
  have hu : ⟪oneE a, oneE a⟫_ℂ = 3 := by
    rw [inner_self_eq_norm_sq_to_K, oneE, norm_smul, ha, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    norm_cast
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [trE, inner_sharpE, hp, hu]
  ring

/-- The trace term in the Jordan square cancels the radial term in the adjoint. -/
theorem square_pairing (ha : ‖a‖ = 1) (w x : Space 3 3) :
    ⟪w, jsqE a x⟫_ℂ = ⟪symTensor (oneE a) w,
      (1 - (5 : ℂ) • Pi27) (tpow 2 x)⟫_ℂ := by
  rw [jsqE, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, trace_sharp ha,
    inner_sharpE, trE, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply,
    inner_sub_right, inner_smul_right, pair_pure]
  ring

/-- The product formula of the appendix, for arbitrary complex inputs and unit `a`.
At a maximizer this is the complex extension of the recovered Albert product. -/
theorem projector_product (ha : ‖a‖ = 1) (w x z : Space 3 3) :
    ⟪w, jmulE a x z⟫_ℂ =
      ⟪symTensor (oneE a) w, (1 - (5 : ℂ) • Pi27) (symTensor x z)⟫_ℂ := by
  rw [jmulE, inner_smul_right, inner_sub_right, inner_sub_right,
    square_pairing ha, square_pairing ha, square_pairing ha, Triangle.symTensor_eq x z,
    map_smul, map_sub, map_sub, inner_smul_right, inner_sub_right, inner_sub_right]


/-- The extension of the measured contrast from unit vectors by homogeneity. -/
def measuredCubic (a x : Space 3 3) : ℝ :=
  ‖x‖ ^ 3 * contrast a ((‖x‖ : ℂ)⁻¹ • x)

/-- Polarize the cubic divided by `√6`, with no choice of coordinates. -/
def measuredTriple (a x y z : Space 3 3) : ℝ :=
  (measuredCubic a (x + y + z) - measuredCubic a (x + y) -
   measuredCubic a (x + z) - measuredCubic a (y + z) +
   measuredCubic a x + measuredCubic a y + measuredCubic a z) / (6 * Real.sqrt 6)

/-- The trilinear form of the determinant by finite differences. -/
theorem determinant_polarized (x y z : Space 3 3) :
    Ncubic (x + y + z) - Ncubic (x + y) - Ncubic (x + z) - Ncubic (y + z) +
      Ncubic x + Ncubic y + Ncubic z = ⟪tauMap z, sharpPol x y⟫_ℂ := by
  have add (s t : Space 3 3) :
      Ncubic (s + t) = Ncubic s + ⟪tauMap t, sharpMap s⟫_ℂ +
        ⟪tauMap (sharpMap t), s⟫_ℂ + Ncubic t := by
    simpa only [one_smul, one_mul, one_pow, tau_pairing_symm (sharpMap s) t] using
      Measure.Ncubic_add_smul s t 1
  rw [add (x + y) z, add x z, add y z, inner_add_right, sharpPol,
    inner_sub_right, inner_sub_right]
  ring

/-- Rescaling to a unit vector does not change the homogeneous extension, including at zero.
The inputs on the right are in the original real slice. -/
theorem measuredCubic_phase {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6)
    {v : Space 3 3} (hv : v ∈ J0) :
    measuredCubic (ζ • g e0) (ζ • g v) = 3 * Real.sqrt 6 * (Ncubic v).re := by
  by_cases hz : v = 0
  · subst v
    simp [measuredCubic, Ncubic]
  have hn := norm_ne_zero_iff.mpr hz
  have hv' : (‖v‖ : ℂ)⁻¹ • v ∈ J0 := by
    have hs : ((‖v‖⁻¹ : ℝ) : ℂ) = (‖v‖ : ℂ)⁻¹ := by push_cast; rfl
    rw [← hs, Complex.coe_smul]
    exact J0.smul_mem _ hv
  have h1 : ‖(‖v‖ : ℂ)⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hn]
  rw [measuredCubic, norm_phase hζ, smul_comm _ ζ, ← map_smul g (‖v‖ : ℂ)⁻¹ v,
    contrast_transport hζ hg hv' h1, Ncubic_smul]
  rw [show (3 : ℂ) * Real.sqrt 6 * ((‖v‖ : ℂ)⁻¹ ^ 3 * Ncubic v) =
    ((3 * Real.sqrt 6 * ‖v‖⁻¹ ^ 3 : ℝ) : ℂ) * Ncubic v by push_cast; ring,
    Complex.re_ofReal_mul]
  field_simp

/-- The trace-free part of the measured product at the standard maximizer. -/
theorem product_components {x y z : Space 3 3} (hx : x ∈ J0) (hy : y ∈ J0) (hz : z ∈ J0) :
    ⟪z, jmul x y⟫_ℂ = ⟪tauMap z, sharpPol x y⟫_ℂ / 2 := by
  have hz' : ⟪z, one⟫_ℂ = 0 := by rw [← inner_conj_symm, hz.2, map_zero]
  simp only [jmul, jsq, inner_add_right, inner_smul_right, inner_sub_right, hz.1, hz',
    hx.2, hy.2, sharpPol]
  ring

/-- The formula for all traceless components at a general maximizer is independent of
which symmetry brings it to the standard one. -/
theorem measuredTriple_phase {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6)
    {x y z : Space 3 3} (hx : x ∈ J0) (hy : y ∈ J0) (hz : z ∈ J0) :
    measuredTriple (ζ • g e0) (ζ • g x) (ζ • g y) (ζ • g z) =
      (⟪z, jmul x y⟫_ℂ).re := by
  unfold measuredTriple
  simp only [← smul_add, ← map_add]
  rw [measuredCubic_phase hζ hg (J0.add_mem (J0.add_mem hx hy) hz),
    measuredCubic_phase hζ hg (J0.add_mem hx hy), measuredCubic_phase hζ hg (J0.add_mem hx hz),
    measuredCubic_phase hζ hg (J0.add_mem hy hz), measuredCubic_phase hζ hg hx,
    measuredCubic_phase hζ hg hy, measuredCubic_phase hζ hg hz,
    product_components hx hy hz, ← determinant_polarized]
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.sub_re]
  have h6 : Real.sqrt 6 ≠ 0 := by positivity
  field_simp
  ring

end QuantumLoops.Maximum
