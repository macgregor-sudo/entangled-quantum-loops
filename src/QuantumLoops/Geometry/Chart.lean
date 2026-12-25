/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Cubic.Plane
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace Matrix
open Challenge.EntangledLoops QuantumLoops.Waves QuantumLoops.Cubic

namespace QuantumLoops.Geometry

/-- The quadratic part of the affine chart `α₀ = 1` of the complex Cayley plane. -/
def chartQuadratic (w : Space 3 3) : Space 3 3 :=
  ofCoordinates ![0, nu (U w 2), nu (U w 1)] ![okubo (U w 1) (U w 2), 0, 0]

/-- The affine chart `α₀ = 1` of the complex Cayley plane, with origin the reference state `p`. -/
def affineChart (w : Space 3 3) : Space 3 3 := pPhase 0 + w + chartQuadratic w

/-- The trace-one chart: `affineChart` rescaled to Albert trace one when `U₁` and `U₂` are
Hermitian. -/
def traceOneChart (w : Space 3 3) : Space 3 3 :=
  (1 + ‖w‖ ^ 2 / 2 : ℝ)⁻¹ • affineChart w

private theorem coordinates_smul (c : ℂ) (a : Fin 3 → ℂ) (V : Fin 3 → Mat3) :
    ofCoordinates (c • a) (c • V) = c • ofCoordinates a V := by
  apply Core.ext_block
  intro j
  simp only [ofCoordinates, block_ofModes, Core.block_smul, Pi.smul_apply, smul_eq_mul,
    mul_div_assoc, mul_smul, ← smul_add]
  simp only [smul_comm c]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private theorem nu_smul (c : ℂ) (A : Mat3) : nu (c • A) = c ^ 2 * nu A := by
  simp only [nu, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

private theorem okubo_smul_smul (c d : ℂ) (A B : Mat3) :
    okubo (c • A) (d • B) = (c * d) • okubo A B := by
  simp only [okubo, Matrix.smul_mul, Matrix.mul_smul, traceless_smul]
  module

theorem chartQuadratic_smul (c : ℂ) (w : Space 3 3) :
    chartQuadratic (c • w) = c ^ 2 • chartQuadratic w := by
  rw [chartQuadratic, chartQuadratic, ← coordinates_smul]
  congr 1
  · funext s
    fin_cases s <;> simp [U_smul, nu_smul, smul_eq_mul]
  · funext s
    fin_cases s <;> simp [U_smul, okubo_smul_smul, pow_two]

/-- The derivative of the complex affine graph at its origin is the tangent inclusion. -/
theorem affineChart_line_deriv (w : Space 3 3) :
    HasDerivAt (fun t : ℂ => affineChart (t • w)) w 0 := by
  have hf : (fun t : ℂ => affineChart (t • w)) = fun t =>
      pPhase 0 + t • w + t ^ 2 • chartQuadratic w := by
    funext t
    rw [affineChart, chartQuadratic_smul]
  rw [hf]
  have h := ((hasDerivAt_const (0 : ℂ) (pPhase 0)).add
    ((hasDerivAt_id (0 : ℂ)).smul_const w)).add
    ((hasDerivAt_pow 2 (0 : ℂ)).smul_const (chartQuadratic w))
  convert h using 1
  · rfl
  · simp

private theorem real_smul_eq (t : ℝ) (w : Space 3 3) : (t : ℂ) • w = t • w := by
  exact algebraMap_smul ℂ t w

private theorem chartQuadratic_real_smul (t : ℝ) (w : Space 3 3) :
    chartQuadratic (t • w) = (t ^ 2) • chartQuadratic w := by
  rw [← real_smul_eq t, chartQuadratic_smul, ← Complex.ofReal_pow, real_smul_eq]

private def chartWeight (d t : ℝ) : ℝ := (1 + d * t ^ 2)⁻¹

private def chartWeightDeriv (d t : ℝ) : ℝ := -(d * (2 * t)) / (1 + d * t ^ 2) ^ 2

private theorem hasDerivAt_chartWeight (d t : ℝ) (hd : 0 ≤ d) :
    HasDerivAt (chartWeight d) (chartWeightDeriv d t) t := by
  have hp : 1 + d * t ^ 2 ≠ 0 := by positivity
  have hh := ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_pow 2 t).const_mul d))
  change HasDerivAt (fun t => 1 + d * t ^ 2) _ t at hh
  convert hh.inv hp using 1
  · rfl
  · simp [chartWeightDeriv]

private theorem hasDerivAt_chartWeightDeriv_zero (d : ℝ) :
    HasDerivAt (chartWeightDeriv d) (-2 * d) 0 := by
  have hh := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_pow 2 0).const_mul d)).pow 2
  have hn := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul d).neg
  convert hn.div hh (by norm_num) using 1
  · rfl
  · simp
    ring

private theorem chartLine (w : Space 3 3) (t : ℝ) :
    traceOneChart (t • w) = chartWeight (‖w‖ ^ 2 / 2) t • pPhase 0 +
      (chartWeight (‖w‖ ^ 2 / 2) t * t) • w +
      (chartWeight (‖w‖ ^ 2 / 2) t * t ^ 2) • chartQuadratic w := by
  rw [traceOneChart, affineChart, chartQuadratic_real_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hh : 1 + t ^ 2 * ‖w‖ ^ 2 / 2 = 1 + ‖w‖ ^ 2 / 2 * t ^ 2 := by ring
  rw [hh, ← chartWeight]
  simp only [smul_add, smul_smul]

/-- Every real line through the chart origin has a differentiable parametrization. -/
theorem differentiable_chart_line (w : Space 3 3) :
    Differentiable ℝ (fun t : ℝ => traceOneChart (t • w)) := by
  intro t
  let d : ℝ := ‖w‖ ^ 2 / 2
  have hw := hasDerivAt_chartWeight d t (by positivity)
  have h := ((hw.smul_const (pPhase 0)).add ((hw.mul (hasDerivAt_id t)).smul_const w)).add
    ((hw.mul (hasDerivAt_pow 2 t)).smul_const (chartQuadratic w))
  have heq : (fun s : ℝ => traceOneChart (s • w)) = _ := funext (chartLine w)
  rw [heq]
  exact h.differentiableAt

/-- The first derivative of the trace-one chart is the tangent vector. The formula for the
second derivative is obtained by differentiating the normalized graph along the real line. -/
theorem chart_line_derivatives (w : Space 3 3) :
    HasDerivAt (fun t : ℝ => traceOneChart (t • w)) w 0 ∧
      HasDerivAt (deriv (fun t : ℝ => traceOneChart (t • w)))
        ((2 : ℝ) • chartQuadratic w - ‖w‖ ^ 2 • pPhase 0) 0 := by
  let d : ℝ := ‖w‖ ^ 2 / 2
  have hd : 0 ≤ d := by positivity
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => traceOneChart (s • w))
      (chartWeightDeriv d t • pPhase 0 +
        (chartWeightDeriv d t * t + chartWeight d t) • w +
        (chartWeightDeriv d t * t ^ 2 + chartWeight d t * (2 * t)) • chartQuadratic w) t := by
    have hw := hasDerivAt_chartWeight d t hd
    have h := ((hw.smul_const (pPhase 0)).add ((hw.mul (hasDerivAt_id t)).smul_const w)).add
      ((hw.mul (hasDerivAt_pow 2 t)).smul_const (chartQuadratic w))
    convert h using 1
    · funext s
      exact chartLine w s
    · simp
  constructor
  · simpa [chartWeight, chartWeightDeriv] using hline 0
  · have he : deriv (fun t : ℝ => traceOneChart (t • w)) = fun t =>
        chartWeightDeriv d t • pPhase 0 +
          (chartWeightDeriv d t * t + chartWeight d t) • w +
          (chartWeightDeriv d t * t ^ 2 + chartWeight d t * (2 * t)) • chartQuadratic w := by
      funext t
      exact (hline t).deriv
    rw [he]
    have hq := hasDerivAt_chartWeightDeriv_zero d
    have hw := hasDerivAt_chartWeight d 0 hd
    have ht := hasDerivAt_id (0 : ℝ)
    have h := ((hq.smul_const (pPhase 0)).add (((hq.mul ht).add hw).smul_const w)).add
      (((hq.mul (hasDerivAt_pow 2 (0 : ℝ))).add (hw.mul (ht.const_mul 2))).smul_const
        (chartQuadratic w))
    convert h using 1
    · rfl
    · simp only [chartWeight, chartWeightDeriv, mul_zero, zero_pow (by decide : 2 ≠ 0),
        add_zero, zero_add, one_pow, div_one, neg_zero, inv_one, zero_smul, one_mul, mul_one,
        id_eq]
      dsimp only [d]
      module

private theorem coordinates_add (a b : Fin 3 → ℂ) (V W : Fin 3 → Mat3) :
    ofCoordinates (a + b) (V + W) = ofCoordinates a V + ofCoordinates b W := by
  apply Core.ext_block
  intro j
  simp only [ofCoordinates, block_ofModes, Core.block_add, Pi.add_apply, add_div, add_smul,
    smul_add, Finset.sum_add_distrib]
  abel

private theorem nu_line (A B : Mat3) (c : ℂ) :
    nu (A + c • B) = nu A + c * (A * B).trace + c ^ 2 * nu B := by
  simp only [nu, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm B A]
  ring

private theorem okubo_line (A B C D : Mat3) (c : ℂ) :
    okubo (A + c • B) (C + c • D) =
      okubo A C + c • (okubo A D + okubo B C) + c ^ 2 • okubo B D := by
  simp only [okubo, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, traceless_add,
    traceless_smul]
  module

/-- The symmetric polarization of twice the quadratic chart part. -/
def chartPolar (x y : Space 3 3) : Space 3 3 :=
  ofCoordinates ![0, (U x 2 * U y 2).trace, (U x 1 * U y 1).trace]
    ![okubo (U x 1) (U y 2) + okubo (U y 1) (U x 2), 0, 0]

theorem chartQuadratic_line (x y : Space 3 3) (c : ℂ) :
    chartQuadratic (x + c • y) = chartQuadratic x + c • chartPolar x y + c ^ 2 • chartQuadratic y := by
  simp only [chartQuadratic, chartPolar, ← coordinates_smul, ← coordinates_add]
  congr 1
  · funext s
    fin_cases s <;> simp [U_add, U_smul, nu_line, smul_eq_mul]
  · funext s
    fin_cases s <;> simp [U_add, U_smul, okubo_line]

theorem pPhase_eq_chartBase : pPhase 0 = ofCoordinates ![1, 0, 0] 0 := by
  apply Core.ext_block
  intro j
  have h (j : Fin 3) : phase j 0 = 1 := by fin_cases j <;> rfl
  simp [ofCoordinates, Fin.sum_univ_three, h, smul_smul]
  rw [← pow_two, inv_pow, sqrt3_sq]

@[simp] theorem alpha_chartBase (s : Fin 3) : alpha (pPhase 0) s = ![1, 0, 0] s := by
  rw [pPhase_eq_chartBase, alpha_ofCoordinates _ _ (by simp)]

@[simp] theorem U_chartBase (s : Fin 3) : U (pPhase 0) s = 0 := by
  rw [pPhase_eq_chartBase, U_ofCoordinates _ _ (by simp)]
  rfl

@[simp] theorem alpha_chartQuadratic (w : Space 3 3) (s : Fin 3) :
    alpha (chartQuadratic w) s = ![0, nu (U w 2), nu (U w 1)] s := by
  rw [chartQuadratic, alpha_ofCoordinates]
  intro s
  fin_cases s <;> simp

@[simp] theorem U_chartQuadratic (w : Space 3 3) (s : Fin 3) :
    U (chartQuadratic w) s = ![okubo (U w 1) (U w 2), 0, 0] s := by
  rw [chartQuadratic, U_ofCoordinates]
  intro s
  fin_cases s <;> simp

@[simp] theorem alpha_chartPolar (x y : Space 3 3) (s : Fin 3) :
    alpha (chartPolar x y) s = ![0, (U x 2 * U y 2).trace, (U x 1 * U y 1).trace] s := by
  rw [chartPolar, alpha_ofCoordinates]
  intro s
  fin_cases s <;> simp

@[simp] theorem U_chartPolar (x y : Space 3 3) (s : Fin 3) :
    U (chartPolar x y) s = ![okubo (U x 1) (U y 2) + okubo (U y 1) (U x 2), 0, 0] s := by
  rw [chartPolar, U_ofCoordinates]
  intro s
  fin_cases s <;> simp

/-- The affine chart on the tangent space takes values in the zero set. -/
theorem affineChart_qMap_eq_zero (w : Space 3 3) (hw : Tangent w) : qMap (affineChart w) = 0 := by
  rcases (tangent_iff w).1 hw with ⟨hwα, hwU⟩
  have h0 : alpha (affineChart w) 0 = 1 := by simp [affineChart, alpha_add, hwα]
  rw [qMap_eq_zero_iff_fourier _ h0]
  simp [affineChart, alpha_add, U_add, hwα, hwU]

/-- Every zero with `α₀ = 1` comes from the traceless parts `U₁`, `U₂` of its nonconstant modes. -/
theorem exists_affineChart_of_qMap_eq_zero (x : Space 3 3) (h0 : alpha x 0 = 1)
    (hx : qMap x = 0) : ∃ w, Tangent w ∧ affineChart w = x := by
  let V : Fin 3 → Mat3 := ![0, U x 1, U x 2]
  let w := ofCoordinates 0 V
  have hV (s : Fin 3) : (V s).trace = 0 := by fin_cases s <;> simp [V, U]
  have hα (s : Fin 3) : alpha w s = 0 := alpha_ofCoordinates 0 V hV s
  have hU (s : Fin 3) : U w s = V s := U_ofCoordinates 0 V hV s
  rcases (qMap_eq_zero_iff_fourier x h0).1 hx with ⟨h1, h2, hxU⟩
  refine ⟨w, (tangent_iff w).2 ⟨hα, by simp [hU, V]⟩, ?_⟩
  apply eq_of_fourier_coordinates
  · funext s
    fin_cases s <;> simp [affineChart, alpha_add, hα, hU, V, h0, h1, h2]
  · funext s
    fin_cases s <;> simp [affineChart, U_add, hU, V, hxU]

/-- The trace-one chart takes values in the zero set. -/
theorem traceOneChart_zero (w : Space 3 3) (hw : Tangent w) : rDet (traceOneChart w) = 0 := by
  rw [traceOneChart, ← real_smul_eq, Measure.rDet_eq_zero_iff, Triangle.qMap_smul,
    affineChart_qMap_eq_zero w hw, smul_zero]

end QuantumLoops.Geometry
