/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Geometry.Chart
public import QuantumLoops.Waves.Exact
public import QuantumLoops.Isotopy.Product

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate
open Challenge.EntangledLoops QuantumLoops.Waves QuantumLoops.Cubic

namespace QuantumLoops.Geometry

/-- Tangent vectors in the compact real form: `U₁` and `U₂` are Hermitian. -/
def RealTangent (w : Space 3 3) : Prop :=
  Tangent w ∧ (U w 1).IsHermitian ∧ (U w 2).IsHermitian

private theorem tangent_add_smul {x y : Space 3 3} (hx : Tangent x) (hy : Tangent y) (c : ℂ) :
    Tangent (x + c • y) := by
  rcases (tangent_iff x).1 hx with ⟨hax, hux⟩
  rcases (tangent_iff y).1 hy with ⟨hay, huy⟩
  rw [tangent_iff]
  simp [alpha_add, alpha_smul, U_add, U_smul, hax, hay, hux, huy]

private theorem tangent_smul {x : Space 3 3} (hx : Tangent x) (c : ℂ) : Tangent (c • x) := by
  rcases (tangent_iff x).1 hx with ⟨ha, hu⟩
  rw [tangent_iff]
  simp [alpha_smul, U_smul, ha, hu]

private theorem trace_mul_real {A B : Mat3} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    star (A * B).trace = (A * B).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]

private theorem star_nu {A : Mat3} (hA : A.IsHermitian) : star (nu A) = nu A := by
  simp only [nu, star_div₀, star_ofNat, trace_mul_real hA hA]

private theorem frob_self (A : Mat3) (hA : A.IsHermitian) : Waves.frob A A = 2 * nu A := by
  rw [Waves.frob, hA.eq, nu]
  ring

private theorem frob_zero_left (A : Mat3) : Waves.frob 0 A = 0 := by simp [Waves.frob]
private theorem frob_zero_right (A : Mat3) : Waves.frob A 0 = 0 := by simp [Waves.frob]

private theorem inner_normal {w n : Space 3 3} (hw : Tangent w)
    (h1 : U n 1 = 0) (h2 : U n 2 = 0) : ⟪w, n⟫_ℂ = 0 := by
  rcases (tangent_iff w).1 hw with ⟨ha, hu⟩
  simp [inner_eq_modes, Fin.sum_univ_three, ha, hu, h1, h2, frob_zero_left, frob_zero_right]

private theorem inner_chartQuadratic_base (w : Space 3 3) :
    ⟪chartQuadratic w, pPhase 0⟫_ℂ = 0 := by
  simp [inner_eq_modes, Fin.sum_univ_three, frob_zero_right]

private theorem base_inner_chartQuadratic (w : Space 3 3) :
    ⟪pPhase 0, chartQuadratic w⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_chartQuadratic_base]
  simp

private theorem tangent_norm_sq (w : Space 3 3) (hw : RealTangent w) :
    (‖w‖ : ℂ) ^ 2 = 2 * nu (U w 1) + 2 * nu (U w 2) := by
  rcases hw with ⟨ht, hA, hB⟩
  rcases (tangent_iff w).1 ht with ⟨ha, hu⟩
  have hn := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w).symm
  rw [inner_eq_modes, Fin.sum_univ_three] at hn
  simpa [ha, hu, frob_zero_left, frob_self _ hA, frob_self _ hB] using hn

/-- On the real tangent space the trace-one chart has Albert trace one. -/
theorem sum_alpha_traceOneChart (w : Space 3 3) (hw : RealTangent w) :
    ∑ s, alpha (traceOneChart w) s = 1 := by
  rcases (tangent_iff w).1 hw.1 with ⟨ha, _⟩
  let d : ℝ := 1 + ‖w‖ ^ 2 / 2
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hsm (r : ℝ) (z : Space 3 3) : (r : ℂ) • z = r • z := algebraMap_smul ℂ r z
  have hs : ∑ s, alpha (affineChart w) s = (d : ℂ) := by
    simp [affineChart, alpha_add, ha, Fin.sum_univ_three, d, Complex.ofReal_pow, tangent_norm_sq w hw]
    ring
  change ∑ s, alpha (d⁻¹ • affineChart w) s = 1
  simp only [← hsm, alpha_smul, ← Finset.mul_sum, hs, Complex.ofReal_inv]
  rw [inv_mul_cancel₀ (by exact_mod_cast hd)]

/-- On the real tangent space the trace-one chart takes values in the real form fixed by `τ`. -/
theorem tauMap_traceOneChart (w : Space 3 3) (hw : RealTangent w) :
    tauMap (traceOneChart w) = traceOneChart w := by
  rcases hw with ⟨ht, hA, hB⟩
  rcases (tangent_iff w).1 ht with ⟨ha, hu⟩
  have hQ := Isotopy.okubo_isHermitian hA hB
  have hsm (r : ℝ) (z : Space 3 3) : (r : ℂ) • z = r • z := algebraMap_smul ℂ r z
  let d : ℝ := (1 + ‖w‖ ^ 2 / 2)⁻¹
  have hstar (s : Fin 3) : star (alpha (affineChart w) s) = alpha (affineChart w) s := by
    fin_cases s <;> simp [affineChart, alpha_add, ha, star_nu hA, star_nu hB]
  have hherm (s : Fin 3) : (U (affineChart w) s).IsHermitian := by
    fin_cases s <;> simp [affineChart, U_add, hu, hQ, hA, hB]
  have hmode : mode (tauMap (traceOneChart w)) = mode (traceOneChart w) := by
    funext s
    rw [mode_tauMap]
    change (mode (d • affineChart w) s)ᴴ = mode (d • affineChart w) s
    rw [← hsm, mode_smul, mode_eq_split]
    simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hstar, (hherm s).eq]
  exact (ofModes_mode _).symm.trans ((congrArg ofModes hmode).trans (ofModes_mode _))

/-- On the real tangent space the trace-one chart takes values in the Jordan idempotents of trace
one. -/
theorem traceOneChart_idempotent (w : Space 3 3) (hw : RealTangent w) :
    traceOneChart w ∈ Jset ∧ jmul (traceOneChart w) (traceOneChart w) = traceOneChart w ∧
      ⟪one, traceOneChart w⟫_ℂ = 1 := by
  let z := traceOneChart w
  have hone : one = ∑ s, pPhase s := by
    have he : e0 = sqrt3⁻¹ • one := rfl
    calc
      one = sqrt3 • e0 := by rw [he, smul_smul, mul_inv_cancel₀ sqrt3_ne_zero, one_smul]
      _ = ∑ s, pPhase s := by rw [e0_eq_sum_pPhase, smul_smul, mul_inv_cancel₀ sqrt3_ne_zero, one_smul]
  have hz1 : ⟪one, z⟫_ℂ = 1 := by
    rw [hone, sum_inner]
    simpa only [← alpha_eq_inner] using sum_alpha_traceOneChart w hw
  have hq : qMap z = 0 := (Measure.rDet_eq_zero_iff z).1 (traceOneChart_zero w hw.1)
  have hs : sharpMap z = 0 := (Measure.sharpMap_eq_zero_iff z).2 hq
  refine ⟨tauMap_traceOneChart w hw, ?_, hz1⟩
  change jmul z z = z
  rw [Measure.jmul_self, jsq, hz1, hs, inner_zero_right, one_smul, zero_smul, zero_add, sub_zero]

private theorem chartQuadratic_norm_sq (w : Space 3 3) (hw : RealTangent w) :
    ‖chartQuadratic w‖ ^ 2 = ‖w‖ ^ 4 / 4 := by
  rcases hw with ⟨ht, hA, hB⟩
  have hW := Isotopy.okubo_isHermitian hA hB
  have hN := nu_okubo (U w 1) (U w 2) (by simp [U]) (by simp [U])
  have hq := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (chartQuadratic w)).symm
  rw [inner_eq_modes, Fin.sum_univ_three] at hq
  have hq' : (‖chartQuadratic w‖ : ℂ) ^ 2 =
      2 * (nu (U w 1) * nu (U w 2)) + nu (U w 2) ^ 2 + nu (U w 1) ^ 2 := by
    simpa [star_nu hA, star_nu hB, frob_zero_left, frob_self _ hW, hN, pow_two, add_assoc] using hq
  apply Complex.ofReal_injective
  push_cast
  rw [show (‖w‖ : ℂ) ^ 4 = ((‖w‖ : ℂ) ^ 2) ^ 2 by ring, tangent_norm_sq w ⟨ht, hA, hB⟩, hq']
  ring

private theorem rDet_eq_chartQuadratic_norm_sq (w : Space 3 3) (hw : Tangent w) :
    rDet w = (2 / 5) * ‖chartQuadratic w‖ ^ 2 := by
  have hq := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (chartQuadratic w)).symm
  rw [inner_eq_modes, Fin.sum_univ_three] at hq
  have hq' : ((‖chartQuadratic w‖ ^ 2 : ℝ) : ℂ) =
      (frobSq (okubo (U w 1) (U w 2)) : ℂ) + (‖nu (U w 2)‖ ^ 2 : ℝ) + (‖nu (U w 1)‖ ^ 2 : ℝ) := by
    simpa [frob_frobSq, frobSq, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, add_assoc] using hq
  rw [rDet_on_tangent w hw]
  have h := congrArg Complex.re hq'
  simp only [Complex.ofReal_re, Complex.add_re] at h
  linarith

private theorem inner_chartQuadratic_chartPolar_im {x y : Space 3 3}
    (hx : RealTangent x) (hy : RealTangent y) :
    (⟪chartQuadratic x - chartQuadratic y, chartPolar x y⟫_ℂ).im = 0 := by
  rcases hx with ⟨_, hx1, hx2⟩
  rcases hy with ⟨_, hy1, hy2⟩
  have hQx := Isotopy.okubo_isHermitian hx1 hx2
  have hQy := Isotopy.okubo_isHermitian hy1 hy2
  have hB := (Isotopy.okubo_isHermitian hx1 hy2).add (Isotopy.okubo_isHermitian hy1 hx2)
  have ha (s : Fin 3) : alpha (chartQuadratic x - chartQuadratic y) s =
      alpha (chartQuadratic x) s - alpha (chartQuadratic y) s := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (chartQuadratic y), alpha_add, alpha_smul]
    ring
  have hu (s : Fin 3) : U (chartQuadratic x - chartQuadratic y) s =
      U (chartQuadratic x) s - U (chartQuadratic y) s := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (chartQuadratic y), U_add, U_smul, neg_one_smul]
    abel
  apply Complex.conj_eq_iff_im.mp
  change star ⟪chartQuadratic x - chartQuadratic y, chartPolar x y⟫_ℂ = _
  rw [inner_eq_modes, Fin.sum_univ_three]
  simp [ha, hu, Waves.frob, Matrix.conjTranspose_sub, hQx.eq,
    hQy.eq, star_add, star_sub, star_mul, star_nu hx1, star_nu hx2, star_nu hy1,
    star_nu hy2, trace_mul_real hx1 hy1, trace_mul_real hx2 hy2,
    trace_mul_real (hQx.sub hQy) hB]
  ring

private theorem chartPolar_self (w : Space 3 3) : chartPolar w w = (2 : ℂ) • chartQuadratic w := by
  have h := chartQuadratic_line w w 1
  simp only [one_smul, one_pow] at h
  rw [← two_smul ℂ w, chartQuadratic_smul] at h
  calc
    chartPolar w w = (2 : ℂ) ^ 2 • chartQuadratic w - chartQuadratic w - chartQuadratic w := by
      rw [h]
      abel
    _ = _ := by module

/-- The normal second derivative, bilinear in tangent directions. -/
def secondFundamental (x y : Space 3 3) : Space 3 3 :=
  chartPolar x y - ((⟪x, y⟫_ℂ).re : ℂ) • pPhase 0

theorem secondFundamental_diag (w : Space 3 3) :
    HasDerivAt (deriv (fun t : ℝ => traceOneChart (t • w))) (secondFundamental w w) 0 := by
  have hn : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
  have hsm (r : ℝ) (z : Space 3 3) : (r : ℂ) • z = r • z := algebraMap_smul ℂ r z
  rw [secondFundamental, chartPolar_self, hn, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, hsm, hsm]
  exact (chart_line_derivatives w).2

/-- The mixed normal derivative is the polarization of the actual second derivatives
of the chart along three lines through the chart origin. -/
theorem secondFundamental_polarized (x y : Space 3 3) :
    (2 : ℂ) • secondFundamental x y =
      deriv (deriv (fun t : ℝ => traceOneChart (t • (x + y)))) 0 -
        deriv (deriv (fun t : ℝ => traceOneChart (t • x))) 0 -
        deriv (deriv (fun t : ℝ => traceOneChart (t • y))) 0 := by
  rw [(secondFundamental_diag (x + y)).deriv, (secondFundamental_diag x).deriv,
    (secondFundamental_diag y).deriv]
  have h (w : Space 3 3) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
  have hq := chartQuadratic_line x y 1
  simp only [one_smul, one_pow] at hq
  rw [secondFundamental, secondFundamental, secondFundamental, secondFundamental,
    chartPolar_self, chartPolar_self, chartPolar_self, hq, h, h, h, @norm_add_sq ℂ]
  push_cast
  module

theorem secondFundamental_normal (w x y : Space 3 3) (hw : Tangent w) :
    ⟪w, secondFundamental x y⟫_ℂ = 0 := by
  rw [secondFundamental, inner_sub_right, inner_smul_right,
    inner_normal hw (n := chartPolar x y) (by simp) (by simp),
    inner_normal hw (n := pPhase 0) (by simp) (by simp)]
  simp

/-- The Gauss equation for the induced metric, rescaled by one half of the trace form.
The arguments are trace-orthonormal tangent vectors. -/
def gaussCurvatureHalfTrace (x y : Space 3 3) : ℝ :=
  2 * ((⟪secondFundamental x x, secondFundamental y y⟫_ℂ).re - ‖secondFundamental x y‖ ^ 2)

/-- The complex unit input associated to a trace-orthonormal plane. -/
def complexPlaneInput (x y : Space 3 3) : Space 3 3 :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (x + Complex.I • y)

/-- `rem:curvature`: the triangle's detection probability `r` gives the Gauss expression
`gaussCurvatureHalfTrace` of the trace-one chart in the metric equal to half the trace form. -/
theorem gaussCurvatureHalfTrace_eqs (x y : Space 3 3) (hx : RealTangent x) (hy : RealTangent y)
    (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) (hxy : (⟪x, y⟫_ℂ).re = 0) :
    gaussCurvatureHalfTrace x y = 1 + 12 * (⟪chartQuadratic x, chartQuadratic y⟫_ℂ).re ∧
    gaussCurvatureHalfTrace x y = 4 - 30 * rDet (complexPlaneInput x y) := by
  let A := chartQuadratic x
  let B := chartQuadratic y
  let C := chartPolar x y
  let c := (⟪A, B⟫_ℂ).re
  have hA : ‖A‖ ^ 2 = 1 / 4 := by simp [A, chartQuadratic_norm_sq x hx, hx1]
  have hB : ‖B‖ ^ 2 = 1 / 4 := by simp [B, chartQuadratic_norm_sq y hy, hy1]
  have hplus : RealTangent (x + y) := by
    refine ⟨by simpa only [one_smul] using tangent_add_smul hx.1 hy.1 1, ?_, ?_⟩
    · rw [U_add]; exact hx.2.1.add hy.2.1
    · rw [U_add]; exact hx.2.2.add hy.2.2
  have hminus : RealTangent (x - y) := by
    have ht := tangent_add_smul hx.1 hy.1 (-1)
    refine ⟨by simpa [sub_eq_add_neg] using ht, ?_, ?_⟩
    · rw [sub_eq_add_neg, ← neg_one_smul ℂ y, U_add, U_smul, neg_one_smul, ← sub_eq_add_neg]
      exact hx.2.1.sub hy.2.1
    · rw [sub_eq_add_neg, ← neg_one_smul ℂ y, U_add, U_smul, neg_one_smul, ← sub_eq_add_neg]
      exact hx.2.2.sub hy.2.2
  have hnp : ‖x + y‖ ^ 2 = 2 := by rw [@norm_add_sq ℂ, hx1, hy1]; norm_num [hxy]
  have hnm : ‖x - y‖ ^ 2 = 2 := by rw [@norm_sub_sq ℂ, hx1, hy1]; norm_num [hxy]
  have hqplus : chartQuadratic (x + y) = A + B + C := by
    have h := chartQuadratic_line x y 1
    simp only [one_smul, one_pow] at h
    rw [h]
    dsimp only [A, B, C]
    abel
  have hqminus : chartQuadratic (x - y) = A + B - C := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ y, chartQuadratic_line, neg_one_smul]
    have hn : (-1 : ℂ) ^ 2 = 1 := by norm_num
    rw [hn, one_smul]
    dsimp only [A, B, C]
    abel
  have hplusN := chartQuadratic_norm_sq (x + y) hplus
  have hminusN := chartQuadratic_norm_sq (x - y) hminus
  rw [hqplus, show ‖x + y‖ ^ 4 = (‖x + y‖ ^ 2) ^ 2 by ring, hnp] at hplusN
  rw [hqminus, show ‖x - y‖ ^ 4 = (‖x - y‖ ^ 2) ^ 2 by ring, hnm] at hminusN
  have hp := parallelogram_law_with_norm ℂ (A + B) C
  have hnormSum : ‖A + B‖ ^ 2 = 1 / 2 + 2 * c := by
    rw [@norm_add_sq ℂ, hA, hB]
    change _ + 2 * c + _ = _
    ring
  have hnormSub : ‖A - B‖ ^ 2 = 1 / 2 - 2 * c := by
    rw [@norm_sub_sq ℂ, hA, hB]
    change _ - 2 * c + _ = _
    ring
  have hC : ‖C‖ ^ 2 = 1 / 2 - 2 * c := by linarith
  have hIIx : secondFundamental x x = (2 : ℂ) • A - pPhase 0 := by
    simp [secondFundamental, chartPolar_self, A, inner_self_eq_norm_sq_to_K, hx1]
  have hIIy : secondFundamental y y = (2 : ℂ) • B - pPhase 0 := by
    simp [secondFundamental, chartPolar_self, B, inner_self_eq_norm_sq_to_K, hy1]
  have hIIxy : secondFundamental x y = C := by simp [secondFundamental, C, hxy]
  have hII : (⟪secondFundamental x x, secondFundamental y y⟫_ℂ).re = 4 * c + 1 := by
    rw [hIIx, hIIy]
    norm_num [A, B, c, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_chartQuadratic_base, base_inner_chartQuadratic, pPhase_orthonormal.norm_eq_one 0,
      Complex.mul_re]
    ring
  have hsquare : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
  have hcomp : chartQuadratic (complexPlaneInput x y) = (1 / 2 : ℂ) • (A - B + Complex.I • C) := by
    rw [complexPlaneInput, chartQuadratic_smul, chartQuadratic_line, Complex.I_sq, inv_pow, hsquare]
    simp only [neg_one_smul, one_div, A, B, C]
    module
  have him : (⟪A - B, C⟫_ℂ).im = 0 := inner_chartQuadratic_chartPolar_im hx hy
  have hcross : RCLike.re ⟪A - B, Complex.I • C⟫_ℂ = 0 := by
    change (⟪A - B, Complex.I • C⟫_ℂ).re = 0
    simp [inner_smul_right, Complex.mul_re, him]
  have hcompNorm : ‖chartQuadratic (complexPlaneInput x y)‖ ^ 2 = 1 / 4 - c := by
    rw [hcomp, norm_smul, mul_pow, @norm_add_sq ℂ, hcross, norm_smul, Complex.norm_I,
      one_mul, hnormSub, hC]
    simp only [norm_div, norm_one, Complex.norm_ofNat]
    ring
  have htan : Tangent (complexPlaneInput x y) :=
    tangent_smul (tangent_add_smul hx.1 hy.1 Complex.I) _
  constructor
  · rw [gaussCurvatureHalfTrace, hII, hIIxy, hC]
    change 2 * (4 * c + 1 - (1 / 2 - 2 * c)) = 1 + 12 * c
    ring
  · rw [gaussCurvatureHalfTrace, hII, hIIxy, hC, rDet_eq_chartQuadratic_norm_sq _ htan, hcompNorm]
    ring

/-- The triangle probability formula for the Gauss expression `gaussCurvatureHalfTrace`. -/
theorem gaussCurvatureHalfTrace_eq (x y : Space 3 3) (hx : RealTangent x) (hy : RealTangent y)
    (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) (hxy : (⟪x, y⟫_ℂ).re = 0) :
    gaussCurvatureHalfTrace x y = 4 - 30 * rDet (complexPlaneInput x y) :=
  (gaussCurvatureHalfTrace_eqs x y hx hy hx1 hy1 hxy).2

/-- The complex vector determined by the real tangent plane belongs to the tangent space `T_p`. -/
theorem complexPlaneInput_tangent (x y : Space 3 3) (hx : Tangent x) (hy : Tangent y) :
    Tangent (complexPlaneInput x y) := tangent_smul (tangent_add_smul hx hy Complex.I) _

/-- The complex input associated to a real trace-orthonormal pair has unit norm. -/
theorem norm_complexPlaneInput (x y : Space 3 3) (hx : RealTangent x) (hy : RealTangent y)
    (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) : ‖complexPlaneInput x y‖ = 1 := by
  rcases hx with ⟨htx, hxA, hxB⟩
  rcases hy with ⟨hty, hyA, hyB⟩
  rcases (tangent_iff x).1 htx with ⟨hax, hux⟩
  rcases (tangent_iff y).1 hty with ⟨hay, huy⟩
  have him : (⟪x, y⟫_ℂ).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star ⟪x, y⟫_ℂ = _
    rw [inner_eq_modes, Fin.sum_univ_three]
    simp [hax, hux, hay, huy, Waves.frob, hxA.eq, hxB.eq,
      star_add, trace_mul_real hxA hyA, trace_mul_real hxB hyB]
  have hcross : RCLike.re ⟪x, Complex.I • y⟫_ℂ = 0 := by
    change (⟪x, Complex.I • y⟫_ℂ).re = 0
    simp [inner_smul_right, Complex.mul_re, him]
  have hp : ‖x + Complex.I • y‖ ^ 2 = 2 := by
    rw [@norm_add_sq ℂ, hcross, norm_smul, Complex.norm_I, hx1, hy1]
    norm_num
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  rw [complexPlaneInput, norm_smul, mul_pow, hp, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  norm_num

end QuantumLoops.Geometry
