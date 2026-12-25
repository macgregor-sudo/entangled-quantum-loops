/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Geometry.SquareGauss
public import QuantumLoops.Cubic.Identities
public import QuantumLoops.Variable.Arbitrary

/-! The real trace-one chart, its inverse, and curvature for any admissible `h` and `ψ`. -/

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace Matrix
open Challenge.EntangledLoops QuantumLoops.Waves QuantumLoops.Cubic

namespace QuantumLoops.Geometry

/-- The inverse chart reads the traceless parts `U₁`, `U₂` of the nonconstant modes after dividing
by the first scalar coordinate. -/
def realChartInverse (x : Space 3 3) : Space 3 3 :=
  ofCoordinates 0 ![0, (alpha x 0)⁻¹ • U x 1, (alpha x 0)⁻¹ • U x 2]

private theorem trace_inverse_modes (x : Space 3 3) (s : Fin 3) :
    ((![0, (alpha x 0)⁻¹ • U x 1, (alpha x 0)⁻¹ • U x 2] : Fin 3 → Mat3) s).trace = 0 := by
  fin_cases s <;> simp [U]

@[simp] theorem alpha_realChartInverse (x : Space 3 3) (s : Fin 3) :
    alpha (realChartInverse x) s = 0 :=
  alpha_ofCoordinates _ _ (trace_inverse_modes x) s

@[simp] theorem U_realChartInverse (x : Space 3 3) (s : Fin 3) :
    U (realChartInverse x) s = ![0, (alpha x 0)⁻¹ • U x 1, (alpha x 0)⁻¹ • U x 2] s :=
  U_ofCoordinates _ _ (trace_inverse_modes x) s

private theorem real_smul_eq (r : ℝ) (x : Space 3 3) : (r : ℂ) • x = r • x :=
  algebraMap_smul ℂ r x

private theorem chart_divisor_ne_zero (w : Space 3 3) : (1 + ‖w‖ ^ 2 / 2 : ℝ) ≠ 0 := by
  positivity

/-- The first scalar coordinate on the real chart is the reciprocal of its positive trace divisor. -/
theorem traceOneChart_alpha_zero (w : Space 3 3) (hw : Tangent w) :
    alpha (traceOneChart w) 0 = (((1 + ‖w‖ ^ 2 / 2 : ℝ) : ℂ))⁻¹ := by
  have ha := ((tangent_iff w).1 hw).1
  rw [traceOneChart, ← real_smul_eq, alpha_smul, Complex.ofReal_inv]
  simp [affineChart, alpha_add, ha]

private theorem traceOneChart_alpha_zero_ne (w : Space 3 3) (hw : Tangent w) :
    alpha (traceOneChart w) 0 ≠ 0 := by
  rw [traceOneChart_alpha_zero w hw]
  exact inv_ne_zero (by exact_mod_cast chart_divisor_ne_zero w)

private theorem traceOneChart_free_wave (w : Space 3 3) (hw : Tangent w) (s : Fin 3)
    (hs : s = 1 ∨ s = 2) : U (traceOneChart w) s = alpha (traceOneChart w) 0 • U w s := by
  rw [traceOneChart_alpha_zero w hw, traceOneChart, ← real_smul_eq, U_smul, Complex.ofReal_inv]
  rcases hs with rfl | rfl <;> simp [affineChart, U_add]

/-- On real tangent parameters, reading the normalized traceless parts `U₁`, `U₂` inverts
the chart. -/
theorem realChartInverse_traceOneChart (w : Space 3 3) (hw : RealTangent w) :
    realChartInverse (traceOneChart w) = w := by
  rcases (tangent_iff w).1 hw.1 with ⟨ha, hU⟩
  have h0 := traceOneChart_alpha_zero_ne w hw.1
  have h1 := traceOneChart_free_wave w hw.1 1 (Or.inl rfl)
  have h2 := traceOneChart_free_wave w hw.1 2 (Or.inr rfl)
  apply eq_of_fourier_coordinates
  · funext s
    simp [ha]
  · funext s
    fin_cases s <;> simp [hU, h1, h2, smul_smul, inv_mul_cancel₀ h0]

private theorem realChartInverse_real {x : Space 3 3} (hx : x ∈ Jset) :
    RealTangent (realChartInverse x) := by
  rcases (tauMap_eq_self_iff_fourier x).1 hx with ⟨ha, hU⟩
  refine ⟨(tangent_iff _).2 ⟨alpha_realChartInverse x, by simp⟩, ?_, ?_⟩
  · change (U (realChartInverse x) 1)ᴴ = U (realChartInverse x) 1
    simp [Matrix.conjTranspose_smul, star_inv₀, ha, (hU 1).eq]
  · change (U (realChartInverse x) 2)ᴴ = U (realChartInverse x) 2
    simp [Matrix.conjTranspose_smul, star_inv₀, ha, (hU 2).eq]

private theorem affineChart_realChartInverse (x : Space 3 3) (hx0 : alpha x 0 ≠ 0)
    (hq : qMap x = 0) : affineChart (realChartInverse x) = (alpha x 0)⁻¹ • x := by
  let y := (alpha x 0)⁻¹ • x
  have hn : alpha y 0 = 1 ∧ (qMap x = 0 ↔ qMap y = 0) := normalize_chart x hx0
  obtain ⟨w, hw, hwy⟩ := exists_affineChart_of_qMap_eq_zero y hn.1 (hn.2.1 hq)
  rcases (tangent_iff w).1 hw with ⟨ha, hU⟩
  have hw1 : U w 1 = (alpha x 0)⁻¹ • U x 1 := by
    simpa [affineChart, U_add, y, U_smul] using congrArg (fun z => U z 1) hwy
  have hw2 : U w 2 = (alpha x 0)⁻¹ • U x 2 := by
    simpa [affineChart, U_add, y, U_smul] using congrArg (fun z => U z 2) hwy
  have he : w = realChartInverse x := by
    apply eq_of_fourier_coordinates
    · funext s
      simp [ha]
    · funext s
      fin_cases s <;> simp [hU, hw1, hw2]
  simpa only [he] using hwy

private theorem sum_alpha_eq_albert_trace (x : Space 3 3) :
    ∑ s, alpha x s = ⟪one, x⟫_ℂ := by
  have he : e0 = sqrt3⁻¹ • one := rfl
  have hone : one = ∑ s, pPhase s := by
    calc
      one = sqrt3 • e0 := by rw [he, smul_smul, mul_inv_cancel₀ sqrt3_ne_zero, one_smul]
      _ = ∑ s, pPhase s := by rw [e0_eq_sum_pPhase, smul_smul, mul_inv_cancel₀ sqrt3_ne_zero, one_smul]
  rw [hone, sum_inner]
  simp only [alpha_eq_inner]

/-- A real idempotent of trace one with `α₀ ≠ 0` is recovered by the explicit inverse. -/
theorem traceOneChart_realChartInverse (x : Space 3 3)
    (hx : x ∈ Jset ∧ jmul x x = x ∧ ⟪one, x⟫_ℂ = 1) (hx0 : alpha x 0 ≠ 0) :
    RealTangent (realChartInverse x) ∧ traceOneChart (realChartInverse x) = x := by
  let w := realChartInverse x
  have hw : RealTangent w := realChartInverse_real hx.1
  have hc := ((Measure.idempotent_iff_coherent_e0 x).1 hx).1
  have hq : qMap x = 0 := ((Triangle.isCoherent_iff x).1 hc).2
  let d : ℂ := (((1 + ‖w‖ ^ 2 / 2 : ℝ)⁻¹ : ℝ) : ℂ) * (alpha x 0)⁻¹
  have hd : traceOneChart w = d • x := by
    rw [traceOneChart, ← real_smul_eq, show affineChart w = (alpha x 0)⁻¹ • x from
      affineChart_realChartInverse x hx0 hq, smul_smul]
  have htrace := sum_alpha_traceOneChart w hw
  rw [hd, show (∑ s, alpha (d • x) s) = d * ∑ s, alpha x s by
    simp only [alpha_smul, Finset.mul_sum], sum_alpha_eq_albert_trace, hx.2.2, mul_one] at htrace
  exact ⟨hw, by simpa only [htrace, one_smul] using hd⟩

/-- The trace-one chart is a bijection from the real tangent space onto the idempotents of trace one
with `α₀ ≠ 0`. -/
theorem traceOneChart_existsUnique_iff (x : Space 3 3) :
    (∃! w, RealTangent w ∧ traceOneChart w = x) ↔
      x ∈ Jset ∧ jmul x x = x ∧ ⟪one, x⟫_ℂ = 1 ∧ alpha x 0 ≠ 0 := by
  constructor
  · rintro ⟨w, ⟨hw, rfl⟩, _⟩
    exact ⟨(traceOneChart_idempotent w hw).1, (traceOneChart_idempotent w hw).2.1,
      (traceOneChart_idempotent w hw).2.2, traceOneChart_alpha_zero_ne w hw.1⟩
  · rintro ⟨hreal, hidem, htrace, h0⟩
    refine ⟨realChartInverse x, traceOneChart_realChartInverse x ⟨hreal, hidem, htrace⟩ h0, ?_⟩
    rintro w ⟨hw, rfl⟩
    exact (realChartInverse_traceOneChart w hw).symm

/-- The square formula for the Gauss expression holds for the particular Fourier isometry
associated to any admissible `h` and `ψ`: `h` is traceless Hermitian with `ν(h) = 1`, and `ψ`
carries the isotope, the product made unital by means of `h`, to the octonion product. -/
theorem gaussCurvatureHalfTrace_eq_isotope_square
    (h : Excess.realTraceZero) (hh : Triality.modeNormSq h = 1)
    (ψ : Excess.realTraceZero ≃ₗ[ℝ] Octonion)
    (hψ : ∀ A B, ψ (Triality.hProduct h hh A B) = octMul (ψ A) (ψ B))
    (x y : Space 3 3) (hx : RealTangent x) (hy : RealTangent y)
    (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) (hxy : (⟪x, y⟫_ℂ).re = 0) :
    gaussCurvatureHalfTrace x y = 4 - 24 * detectionProbability Pi10
      (Variable.tangentToSquare (Variable.isotopeTriple h hh ψ hψ) ⟨complexPlaneInput x y,
        (tangent_iff_mem_Tp _).1 (complexPlaneInput_tangent x y hx.1 hy.1)⟩) := by
  let z : Excess.Tp := ⟨complexPlaneInput x y,
    (tangent_iff_mem_Tp _).1 (complexPlaneInput_tangent x y hx.1 hy.1)⟩
  rw [gaussCurvatureHalfTrace_eq x y hx hy hx1 hy1 hxy]
  change 4 - 30 * rDet (z : Space 3 3) = _
  rw [(Variable.isotope_compression h hh ψ hψ).1 z]
  ring

end QuantumLoops.Geometry
