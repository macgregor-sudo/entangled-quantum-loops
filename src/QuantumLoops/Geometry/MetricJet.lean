/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Geometry.Gauss
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The differential of the trace-one chart and the radial jets of its pullback metric. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Matrix
open Challenge.EntangledLoops QuantumLoops.Waves QuantumLoops.Cubic

namespace QuantumLoops.Geometry

/-- The real part of the inner product (on the real form, the trace form), before halving it. -/
def tracePair (u v : Space 3 3) : ℝ := (⟪u, v⟫_ℂ).re

theorem tracePair_comm (u v : Space 3 3) : tracePair u v = tracePair v u := by
  rw [tracePair, tracePair, ← inner_conj_symm u v, Complex.conj_re]

theorem tracePair_add_left (u v w : Space 3 3) :
    tracePair (u + v) w = tracePair u w + tracePair v w := by
  simp only [tracePair, inner_add_left, Complex.add_re]

theorem tracePair_add_right (u v w : Space 3 3) :
    tracePair u (v + w) = tracePair u v + tracePair u w := by
  simp only [tracePair, inner_add_right, Complex.add_re]

theorem tracePair_smul_left (r : ℝ) (u v : Space 3 3) :
    tracePair (r • u) v = r * tracePair u v := by
  have h : (r : ℂ) • u = r • u := algebraMap_smul ℂ r u
  rw [← h, tracePair, inner_smul_left]
  have hr : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal _
  rw [hr, Complex.re_ofReal_mul, tracePair]

theorem tracePair_smul_right (r : ℝ) (u v : Space 3 3) :
    tracePair u (r • v) = r * tracePair u v := by
  rw [tracePair_comm u, tracePair_smul_left, tracePair_comm v u]

theorem tracePair_self (u : Space 3 3) : tracePair u u = ‖u‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) u

theorem chartPolar_comm (u v : Space 3 3) : chartPolar u v = chartPolar v u := by
  apply eq_of_fourier_coordinates <;> funext s <;> fin_cases s <;>
    simp [Matrix.trace_mul_comm (U u 1) (U v 1), Matrix.trace_mul_comm (U u 2) (U v 2),
      add_comm]

private theorem okubo_add_left (A B C : Waves.Mat3) :
    okubo (A + B) C = okubo A C + okubo B C := by
  simp only [okubo, Matrix.add_mul, Matrix.mul_add, traceless_add, smul_add]
  abel

private theorem okubo_add_right (A B C : Waves.Mat3) :
    okubo A (B + C) = okubo A B + okubo A C := by
  simp only [okubo, Matrix.add_mul, Matrix.mul_add, traceless_add, smul_add]
  abel

theorem chartPolar_add_left (u v w : Space 3 3) :
    chartPolar (u + v) w = chartPolar u w + chartPolar v w := by
  apply eq_of_fourier_coordinates <;> funext s <;> fin_cases s <;>
    simp [alpha_add, U_add, Matrix.add_mul, Matrix.trace_add, okubo_add_left,
      okubo_add_right, add_add_add_comm]

private theorem okubo_smul_left (c : ℂ) (A B : Waves.Mat3) :
    okubo (c • A) B = c • okubo A B := by
  simp only [okubo, Matrix.smul_mul, Matrix.mul_smul, traceless_smul]
  module

private theorem okubo_smul_right (c : ℂ) (A B : Waves.Mat3) :
    okubo A (c • B) = c • okubo A B := by
  simp only [okubo, Matrix.smul_mul, Matrix.mul_smul, traceless_smul]
  module

theorem chartPolar_smul_left (c : ℂ) (u v : Space 3 3) :
    chartPolar (c • u) v = c • chartPolar u v := by
  apply eq_of_fourier_coordinates <;> funext s <;> fin_cases s <;>
    simp [alpha_smul, U_smul, Matrix.trace_smul, smul_eq_mul,
      okubo_smul_left, okubo_smul_right, smul_add]

private theorem chartPolar_real_smul_left (r : ℝ) (u v : Space 3 3) :
    chartPolar (r • u) v = r • chartPolar u v := by
  rw [← algebraMap_smul ℂ r u, chartPolar_smul_left, algebraMap_smul ℂ r]

private theorem chartQuadratic_real_line (w u : Space 3 3) (t : ℝ) :
    chartQuadratic (w + t • u) =
      chartQuadratic w + t • chartPolar w u + t ^ 2 • chartQuadratic u := by
  rw [← algebraMap_smul ℂ t u]
  change chartQuadratic (w + (t : ℂ) • u) = _
  have h₁ : (t : ℂ) • chartPolar w u = t • chartPolar w u := algebraMap_smul ℂ t _
  have h₂ : ((t ^ 2 : ℝ) : ℂ) • chartQuadratic u = t ^ 2 • chartQuadratic u :=
    algebraMap_smul ℂ (t ^ 2) _
  rw [chartQuadratic_line, h₁, ← Complex.ofReal_pow, h₂]

/-- The denominator in the trace-one chart. -/
def chartDenominator (w : Space 3 3) : ℝ := 1 + ‖w‖ ^ 2 / 2

private theorem chartDenominator_pos (w : Space 3 3) : 0 < chartDenominator w := by
  unfold chartDenominator
  positivity

/-- The differential of the trace-one chart applied to a direction. -/
def chartDifferential (w u : Space 3 3) : Space 3 3 :=
  (chartDenominator w)⁻¹ • (u + chartPolar w u - tracePair w u • traceOneChart w)

/-- The displayed differential is the derivative of the chart along every real affine line. -/
theorem hasDerivAt_traceOneChart_affine (w u : Space 3 3) :
    HasDerivAt (fun t : ℝ => traceOneChart (w + t • u)) (chartDifferential w u) 0 := by
  have hpoly (t : ℝ) : affineChart (w + t • u) =
      affineChart w + t • (u + chartPolar w u) + t ^ 2 • chartQuadratic u := by
    rw [affineChart, affineChart, chartQuadratic_real_line, smul_add]
    abel
  have hs (t : ℝ) : chartDenominator (w + t • u) =
      chartDenominator w + t * tracePair w u + (‖u‖ ^ 2 / 2) * t ^ 2 := by
    rw [chartDenominator, chartDenominator, @norm_add_sq ℂ, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, ← algebraMap_smul ℂ t u]
    change 1 + (‖w‖ ^ 2 + 2 * (⟪w, (t : ℂ) • u⟫_ℂ).re + t ^ 2 * ‖u‖ ^ 2) / 2 = _
    rw [inner_smul_right, Complex.re_ofReal_mul]
    unfold tracePair
    ring
  have hn : HasDerivAt (fun t : ℝ => affineChart (w + t • u)) (u + chartPolar w u) 0 := by
    simp_rw [hpoly]
    have h := ((hasDerivAt_const (0 : ℝ) (affineChart w)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (u + chartPolar w u))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (chartQuadratic u))
    change HasDerivAt (fun t : ℝ => affineChart w + t • (u + chartPolar w u) +
      t ^ 2 • chartQuadratic u) _ 0 at h
    simpa using h
  have hd : HasDerivAt (fun t : ℝ => chartDenominator (w + t • u)) (tracePair w u) 0 := by
    simp_rw [hs]
    have h := ((hasDerivAt_const (0 : ℝ) (chartDenominator w)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (tracePair w u))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖u‖ ^ 2 / 2))
    change HasDerivAt (fun t : ℝ => chartDenominator w + t * tracePair w u +
      (‖u‖ ^ 2 / 2) * t ^ 2) _ 0 at h
    simpa using h
  have hne : chartDenominator (w + (0 : ℝ) • u) ≠ 0 := (chartDenominator_pos _).ne'
  have h := (hd.inv hne).smul hn
  change HasDerivAt (fun t : ℝ => traceOneChart (w + t • u)) _ 0 at h
  refine h.congr_deriv ?_
  change (chartDenominator (w + (0 : ℝ) • u))⁻¹ • (u + chartPolar w u) +
      (-tracePair w u / chartDenominator (w + (0 : ℝ) • u) ^ 2) •
        affineChart (w + (0 : ℝ) • u) = _
  simp only [zero_smul, add_zero, chartDifferential]
  change _ = (chartDenominator w)⁻¹ •
    (u + chartPolar w u - tracePair w u • ((chartDenominator w)⁻¹ • affineChart w))
  module

/-- Half the trace form on the tangent directions, pulled back through the differential. -/
def pullbackMetric (w u v : Space 3 3) : ℝ :=
  tracePair (chartDifferential w u) (chartDifferential w v) / 2

private theorem chartAtZero : traceOneChart (0 : Space 3 3) = pPhase 0 := by
  have hq : chartQuadratic (0 : Space 3 3) = 0 := by
    simpa using chartQuadratic_smul 0 (0 : Space 3 3)
  simp [traceOneChart, affineChart, hq]

theorem chartDifferential_zero (u : Space 3 3) : chartDifferential 0 u = u := by
  have hp : chartPolar 0 u = 0 := by simpa using chartPolar_smul_left 0 (0 : Space 3 3) u
  simp [chartDifferential, chartDenominator, tracePair, hp]

private structure Jet₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : E) : Prop where
  diff : Differentiable ℝ f
  first : HasDerivAt f a 0
  second : HasDerivAt (deriv f) b 0

private theorem jet_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E) :
    Jet₂ (fun _ => u) 0 0 :=
  ⟨differentiable_const _, hasDerivAt_const _ _, by simpa using hasDerivAt_const (0 : ℝ) (0 : E)⟩

private theorem jet_id : Jet₂ (fun t : ℝ => t) 1 0 :=
  ⟨differentiable_id, hasDerivAt_id 0, by simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)⟩

private theorem Jet₂.add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b c d : E} (hf : Jet₂ f a b) (hg : Jet₂ g c d) :
    Jet₂ (fun t => f t + g t) (a + c) (b + d) := by
  refine ⟨hf.diff.add hg.diff, hf.first.add hg.first, ?_⟩
  have he : deriv (fun t => f t + g t) = fun t => deriv f t + deriv g t := by
    funext t
    exact ((hf.diff t).hasDerivAt.add (hg.diff t).hasDerivAt).deriv
  rw [he]
  exact hf.second.add hg.second

private theorem Jet₂.sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b c d : E} (hf : Jet₂ f a b) (hg : Jet₂ g c d) :
    Jet₂ (fun t => f t - g t) (a - c) (b - d) := by
  refine ⟨hf.diff.sub hg.diff, hf.first.sub hg.first, ?_⟩
  have he : deriv (fun t => f t - g t) = fun t => deriv f t - deriv g t := by
    funext t
    exact ((hf.diff t).hasDerivAt.sub (hg.diff t).hasDerivAt).deriv
  rw [he]
  exact hf.second.sub hg.second

private theorem Jet₂.smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} {g : ℝ → E} {a b : ℝ} {c d : E} (hf : Jet₂ f a b) (hg : Jet₂ g c d) :
    Jet₂ (fun t => f t • g t) (f 0 • c + a • g 0)
      (f 0 • d + a • c + (a • c + b • g 0)) := by
  refine ⟨hf.diff.smul hg.diff, hf.first.smul hg.first, ?_⟩
  have he : deriv (fun t => f t • g t) = fun t => f t • deriv g t + deriv f t • g t := by
    funext t
    exact ((hf.diff t).hasDerivAt.smul (hg.diff t).hasDerivAt).deriv
  rw [he]
  have h := (hf.first.smul hg.second).add (hf.second.smul hg.first)
  change HasDerivAt (fun t => f t • deriv g t + deriv f t • g t) _ 0 at h
  simpa only [hf.first.deriv, hg.first.deriv] using h

private theorem Jet₂.tracePair {f g : ℝ → Space 3 3} {a b c d : Space 3 3}
    (hf : Jet₂ f a b) (hg : Jet₂ g c d) :
    Jet₂ (fun t => tracePair (f t) (g t)) (tracePair (f 0) c + tracePair a (g 0))
      (tracePair (f 0) d + tracePair a c + (tracePair a c + tracePair b (g 0))) := by
  let : InnerProductSpace ℝ (Space 3 3) := InnerProductSpace.rclikeToReal ℂ (Space 3 3)
  change Jet₂ (fun t => ⟪f t, g t⟫_ℝ) (⟪f 0, c⟫_ℝ + ⟪a, g 0⟫_ℝ)
    (⟪f 0, d⟫_ℝ + ⟪a, c⟫_ℝ + (⟪a, c⟫_ℝ + ⟪b, g 0⟫_ℝ))
  refine ⟨fun t => ((hf.diff t).hasDerivAt.inner ℝ (hg.diff t).hasDerivAt).differentiableAt,
    hf.first.inner ℝ hg.first, ?_⟩
  have he : deriv (fun t => ⟪f t, g t⟫_ℝ) = fun t =>
      ⟪f t, deriv g t⟫_ℝ + ⟪deriv f t, g t⟫_ℝ := by
    funext t
    exact ((hf.diff t).hasDerivAt.inner ℝ (hg.diff t).hasDerivAt).deriv
  rw [he]
  have h := (hf.first.inner ℝ hg.second).add (hf.second.inner ℝ hg.first)
  change HasDerivAt (fun t => ⟪f t, deriv g t⟫_ℝ + ⟪deriv f t, g t⟫_ℝ) _ 0 at h
  simpa only [hf.first.deriv, hg.first.deriv] using h

private def radialWeight (w : Space 3 3) (t : ℝ) : ℝ := (1 + ‖w‖ ^ 2 / 2 * t ^ 2)⁻¹

private theorem radialWeight_zero (w : Space 3 3) : radialWeight w 0 = 1 := by simp [radialWeight]

private theorem jet_radialWeight (w : Space 3 3) :
    Jet₂ (radialWeight w) 0 (-‖w‖ ^ 2) := by
  let e := ‖w‖ ^ 2 / 2
  have hn (t : ℝ) : 1 + e * t ^ 2 ≠ 0 := by positivity
  have hden (t : ℝ) : HasDerivAt (fun s : ℝ => 1 + e * s ^ 2) (e * (2 * t)) t := by
    simpa [pow_one] using (((hasDerivAt_pow 2 t).const_mul e).const_add 1)
  have h (t : ℝ) : HasDerivAt (radialWeight w) (-(e * (2 * t)) / (1 + e * t ^ 2) ^ 2) t :=
    (hden t).inv (hn t)
  refine ⟨fun t => (h t).differentiableAt, by simpa using h 0, ?_⟩
  have hd : deriv (radialWeight w) = fun t => -(e * (2 * t)) / (1 + e * t ^ 2) ^ 2 :=
    funext fun t => (h t).deriv
  rw [hd]
  have hnum := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul e).neg
  have hquot := hnum.div ((hden 0).pow 2) (by simp)
  change HasDerivAt (fun t : ℝ => -(e * (2 * t)) / (1 + e * t ^ 2) ^ 2) _ 0 at hquot
  refine hquot.congr_deriv ?_
  simp [e, Pi.pow_apply, Pi.neg_apply]

private theorem radialDifferential (w u : Space 3 3) (t : ℝ) :
    chartDifferential (t • w) u = radialWeight w t •
      (u + t • chartPolar w u - (t * tracePair w u) • traceOneChart (t • w)) := by
  rw [chartDifferential, chartPolar_real_smul_left, tracePair_smul_left, chartDenominator,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, radialWeight]
  congr 2
  ring

private theorem jet_differential (w u : Space 3 3) :
    Jet₂ (fun t => chartDifferential (t • w) u) (secondFundamental w u)
      (-‖w‖ ^ 2 • u - (2 * tracePair w u) • w) := by
  have hF : Jet₂ (fun t : ℝ => traceOneChart (t • w)) w (secondFundamental w w) :=
    ⟨differentiable_chart_line w, (chart_line_derivatives w).1, secondFundamental_diag w⟩
  have hB := jet_id.smul (jet_const (chartPolar w u))
  have hL : Jet₂ (fun t : ℝ => t * tracePair w u) (tracePair w u) 0 := by
    simpa [smul_eq_mul, mul_comm] using jet_id.smul (jet_const (tracePair w u))
  have hN := ((jet_const u).add hB).sub (hL.smul hF)
  have h := (jet_radialWeight w).smul hN
  rw [show (fun t : ℝ => chartDifferential (t • w) u) = _ from funext (radialDifferential w u)]
  convert h using 1
  · simp only [radialWeight_zero, zero_smul, one_smul, zero_add, add_zero, zero_mul,
      chartAtZero, secondFundamental, tracePair]
    rw [show ((⟪w, u⟫_ℂ).re : ℂ) • pPhase 0 = (⟪w, u⟫_ℂ).re • pPhase 0 from
      algebraMap_smul ℂ (⟪w, u⟫_ℂ).re (pPhase 0)]
  · simp only [radialWeight_zero, zero_smul, one_smul, zero_add, add_zero, zero_mul,
      zero_sub, sub_zero]
    module

/-- First radial derivative of the induced metric. -/
theorem metric_first_jet (w u v : Space 3 3) :
    HasDerivAt (fun t : ℝ => pullbackMetric (t • w) u v)
      ((tracePair u (secondFundamental w v) + tracePair (secondFundamental w u) v) / 2) 0 := by
  have h := (jet_const (1 / 2 : ℝ)).smul ((jet_differential w u).tracePair (jet_differential w v))
  convert h.first using 1
  · funext t
    simp [pullbackMetric, smul_eq_mul, div_eq_mul_inv, mul_comm]
  · simp [zero_smul, chartDifferential_zero, div_eq_mul_inv, smul_eq_mul, mul_comm]

/-- The radial second derivative of the actual metric coefficient. -/
theorem metric_second_jet (w u v : Space 3 3) :
    HasDerivAt (deriv (fun t : ℝ => pullbackMetric (t • w) u v))
      (tracePair (secondFundamental w u) (secondFundamental w v) -
        ‖w‖ ^ 2 * tracePair u v - 2 * tracePair w u * tracePair w v) 0 := by
  have h := (jet_const (1 / 2 : ℝ)).smul ((jet_differential w u).tracePair (jet_differential w v))
  convert h.second using 1
  · congr 1
    funext t
    simp [pullbackMetric, smul_eq_mul, div_eq_mul_inv, mul_comm]
  · simp [chartDifferential_zero, smul_eq_mul, sub_eq_add_neg, ← neg_smul,
      tracePair_add_left, tracePair_add_right, tracePair_smul_left, tracePair_smul_right,
      tracePair_comm u w]
    ring

end QuantumLoops.Geometry
