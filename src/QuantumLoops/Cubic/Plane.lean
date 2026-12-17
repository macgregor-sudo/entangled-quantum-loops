/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Cubic.Expansion
public import QuantumLoops.Cubic.Norm
public import QuantumLoops.Measure.Symmetry

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
open Challenge.EntangledLoops

namespace QuantumLoops.Cubic

open QuantumLoops.Waves

private theorem okubo_line (A B C D : Mat3) (t : ℂ) :
    okubo (A + t • B) (C + t • D) =
      okubo A C + t • (okubo A D + okubo B C) + t ^ 2 • okubo B D := by
  simp only [okubo, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, traceless_add,
    traceless_smul]
  module

private theorem nu_sub (A B : Mat3) : nu (A - B) = nu A + nu B - (A * B).trace := by
  simp only [nu, sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm B A]
  ring

/-- Completing the square in the affine chart, with the transverse term retained
for differentiation in the ambient space. -/
private theorem Ncubic_completed (x : Space 3 3) :
    Ncubic x = (alpha x 1 - nu (U x 2)) * (alpha x 2 - nu (U x 1)) -
      nu (U x 0 - okubo (U x 1) (U x 2)) +
      (alpha x 0 - 1) * (alpha x 1 * alpha x 2 - nu (U x 0)) := by
  rw [Ncubic_fourier, nu_sub, nu_okubo _ _ (by simp [U]) (by simp [U])]
  simp only [Fin.sum_univ_three]
  ring

private theorem hasDerivAt_nu_quadratic (A B C : Mat3) :
    HasDerivAt (fun t : ℂ => nu (A + t • B + t ^ 2 • C)) (A * B).trace 0 := by
  have hf (t : ℂ) : nu (A + t • B + t ^ 2 • C) =
      nu A + t * (A * B).trace + t ^ 2 * (nu B + (A * C).trace) +
        t ^ 3 * (B * C).trace + t ^ 4 * nu C := by
    simp only [nu, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm B A,
      Matrix.trace_mul_comm C A, Matrix.trace_mul_comm C B]
    ring
  have h := ((((hasDerivAt_const (0 : ℂ) (nu A)).add
    ((hasDerivAt_id (0 : ℂ)).mul_const (A * B).trace)).add
    ((hasDerivAt_pow 2 (0 : ℂ)).mul_const (nu B + (A * C).trace))).add
    ((hasDerivAt_pow 3 (0 : ℂ)).mul_const (B * C).trace)).add
    ((hasDerivAt_pow 4 (0 : ℂ)).mul_const (nu C))
  convert h using 1
  · funext t
    exact hf t
  · simp

private theorem hasDerivAt_nu_line (A B : Mat3) :
    HasDerivAt (fun t : ℂ => nu (A + t • B)) (A * B).trace 0 := by
  simpa only [smul_zero, add_zero] using hasDerivAt_nu_quadratic A B 0

private def affineLine (a b t : ℂ) : ℂ := a + t * b

private theorem hasDerivAt_affineLine (a b : ℂ) : HasDerivAt (affineLine a b) b 0 := by
  convert (hasDerivAt_const (0 : ℂ) a).add ((hasDerivAt_id (0 : ℂ)).mul_const b) using 1
  · rfl
  · simp

private theorem chart_differential (x y : Space 3 3) (h0 : alpha x 0 = 1) :
    Triangle.bPair (qMap x) y =
      (alpha y 1 - (U x 2 * U y 2).trace) * (alpha x 2 - nu (U x 1)) +
      (alpha x 1 - nu (U x 2)) * (alpha y 2 - (U x 1 * U y 1).trace) -
      ((U x 0 - okubo (U x 1) (U x 2)) *
        (U y 0 - (okubo (U x 1) (U y 2) + okubo (U y 1) (U x 2)))).trace +
      alpha y 0 * (alpha x 1 * alpha x 2 - nu (U x 0)) := by
  let a (s : Fin 3) := affineLine (alpha x s) (alpha y s)
  let Z (s : Fin 3) (t : ℂ) := U x s + t • U y s
  let H := U x 0 - okubo (U x 1) (U x 2)
  let D := U y 0 - (okubo (U x 1) (U y 2) + okubo (U y 1) (U x 2))
  let E := -okubo (U y 1) (U y 2)
  have hN : (fun t : ℂ => Ncubic (x + t • y)) = fun t =>
      (a 1 t - nu (Z 2 t)) * (a 2 t - nu (Z 1 t)) - nu (H + t • D + t ^ 2 • E) +
        (a 0 t - 1) * (a 1 t * a 2 t - nu (Z 0 t)) := by
    funext t
    simp only [Ncubic_completed, alpha_add, alpha_smul, U_add, U_smul,
      a, affineLine, Z, H, D, E, okubo_line]
    have hm : U x 0 + t • U y 0 -
          (okubo (U x 1) (U x 2) + t • (okubo (U x 1) (U y 2) + okubo (U y 1) (U x 2)) +
            t ^ 2 • okubo (U y 1) (U y 2)) =
        U x 0 - okubo (U x 1) (U x 2) +
          t • (U y 0 - (okubo (U x 1) (U y 2) + okubo (U y 1) (U x 2))) +
          t ^ 2 • -okubo (U y 1) (U y 2) := by module
    rw [hm]
  have ha (s : Fin 3) := hasDerivAt_affineLine (alpha x s) (alpha y s)
  have hz (s : Fin 3) := hasDerivAt_nu_line (U x s) (U y s)
  have hb := ((ha 1).sub (hz 2)).mul ((ha 2).sub (hz 1))
  have hc := ((ha 0).sub (hasDerivAt_const (0 : ℂ) (1 : ℂ))).mul
    (((ha 1).mul (ha 2)).sub (hz 0))
  have hd := (hb.sub (hasDerivAt_nu_quadratic H D E)).add hc
  change HasDerivAt (fun t =>
    (a 1 t - nu (Z 2 t)) * (a 2 t - nu (Z 1 t)) - nu (H + t • D + t ^ 2 • E) +
      (a 0 t - 1) * (a 1 t * a 2 t - nu (Z 0 t))) _ 0 at hd
  rw [← hN] at hd
  simpa [affineLine, H, D, h0] using (Triangle.hasDerivAt_Ncubic x y).unique hd

/-- The triangle with the given scalar and trace-zero coordinates. -/
def ofCoordinates (a : Fin 3 → ℂ) (V : Fin 3 → Mat3) : Space 3 3 :=
  ofModes fun j => (a j / sqrt3) • (1 : Mat3) + V j

@[simp] theorem alpha_ofCoordinates (a : Fin 3 → ℂ) (V : Fin 3 → Mat3)
    (hV : ∀ s, (V s).trace = 0) (s : Fin 3) : alpha (ofCoordinates a V) s = a s := by
  simp only [ofCoordinates, alpha, mode_ofModes, Matrix.trace_add, Matrix.trace_smul, Waves.trace_one,
    smul_eq_mul, hV, add_zero]
  field_simp [sqrt3_ne_zero]
  rw [sqrt3_sq]

@[simp] theorem U_ofCoordinates (a : Fin 3 → ℂ) (V : Fin 3 → Mat3)
    (hV : ∀ s, (V s).trace = 0) (s : Fin 3) : U (ofCoordinates a V) s = V s := by
  simp only [ofCoordinates, U, mode_ofModes, traceless_add, traceless_smul, traceless_eq_self _ (hV s)]
  have h : traceless (1 : Mat3) = 0 := by simp [traceless]
  rw [h, smul_zero, zero_add]

private theorem eq_zero_of_trace_pair (A : Mat3) (hA : A.trace = 0)
    (h : ∀ B : Mat3, B.trace = 0 → (A * B).trace = 0) : A = 0 := by
  ext i j
  have he := h (traceless (Matrix.single j i 1)) (trace_traceless _)
  simpa [trace_mul_traceless _ _ hA, Matrix.trace_mul_single] using he

/-- `thm:plane`: the normalized first-coordinate chart of the zero set is a graph. -/
theorem qMap_eq_zero_iff_fourier (x : Space 3 3) (h0 : alpha x 0 = 1) :
    qMap x = 0 ↔ alpha x 1 = nu (U x 2) ∧ alpha x 2 = nu (U x 1) ∧
      U x 0 = okubo (U x 1) (U x 2) := by
  constructor
  · intro hx
    have h (a : Fin 3 → ℂ) (V : Fin 3 → Mat3) := chart_differential x (ofCoordinates a V) h0
    have hz : ∀ s : Fin 3, ((0 : Fin 3 → Mat3) s).trace = 0 := by simp
    have hα1 : alpha x 1 - nu (U x 2) = 0 := by
      simpa [hx, Triangle.bPair_zero_left, alpha_ofCoordinates _ _ hz, U_ofCoordinates _ _ hz,
        okubo, traceless] using (h ![0, 0, 1] 0).symm
    have hα2 : alpha x 2 - nu (U x 1) = 0 := by
      simpa [hx, Triangle.bPair_zero_left, alpha_ofCoordinates _ _ hz, U_ofCoordinates _ _ hz,
        okubo, traceless] using (h ![0, 1, 0] 0).symm
    refine ⟨sub_eq_zero.mp hα1, sub_eq_zero.mp hα2, sub_eq_zero.mp ?_⟩
    apply eq_zero_of_trace_pair
    · simp [U]
    intro B hB
    have hV : ∀ s : Fin 3, ((![B, 0, 0] : Fin 3 → Mat3) s).trace = 0 := by
      intro s
      fin_cases s <;> simp [hB]
    simpa [hx, Triangle.bPair_zero_left, alpha_ofCoordinates _ _ hV, U_ofCoordinates _ _ hV,
      okubo, traceless] using h 0 ![B, 0, 0]
  · rintro ⟨h1, h2, hU⟩
    apply Triangle.eq_zero_of_bPair
    intro y
    have hn := nu_okubo (U x 1) (U x 2) (by simp [U]) (by simp [U])
    simp [chart_differential x y h0, h1, h2, hU, hn, mul_comm]

/-- `thm:plane` in terms of the triangle's homogeneous detection polynomial. -/
theorem rDet_eq_zero_iff_fourier (x : Space 3 3) (h0 : alpha x 0 = 1) :
    rDet x = 0 ↔ alpha x 1 = nu (U x 2) ∧ alpha x 2 = nu (U x 1) ∧
      U x 0 = okubo (U x 1) (U x 2) := by
  rw [Measure.rDet_eq_zero_iff, qMap_eq_zero_iff_fourier x h0]

/-- The normalized representative of a zero ray with nonzero first scalar coordinate. -/
theorem normalize_chart (x : Space 3 3) (h : alpha x 0 ≠ 0) :
    let y := (alpha x 0)⁻¹ • x
    alpha y 0 = 1 ∧ (qMap x = 0 ↔ qMap y = 0) := by
  dsimp only
  rw [alpha_smul, inv_mul_cancel₀ h]
  exact ⟨rfl, (Triangle.qMap_smul_eq_zero_iff (inv_ne_zero h) x).symm⟩

theorem eq_of_fourier_coordinates {x y : Space 3 3}
    (ha : alpha x = alpha y) (hU : U x = U y) : x = y := by
  have hm : mode x = mode y := by
    funext s
    simp only [mode_eq_split, ha, hU]
  rw [← ofModes_mode x, ← ofModes_mode y, hm]

/-- A pair of traceless Fourier modes determines exactly one zero in the chart. -/
theorem existsUnique_chart_zero (A B : Mat3) (hA : A.trace = 0) (hB : B.trace = 0) :
    ∃! x : Space 3 3, alpha x 0 = 1 ∧ U x 1 = A ∧ U x 2 = B ∧ rDet x = 0 := by
  let a : Fin 3 → ℂ := ![1, nu B, nu A]
  let V : Fin 3 → Mat3 := ![okubo A B, A, B]
  let x := ofCoordinates a V
  have hV (s : Fin 3) : (V s).trace = 0 := by fin_cases s <;> simp [V, hA, hB]
  have hα (s : Fin 3) : alpha x s = a s := alpha_ofCoordinates a V hV s
  have hU (s : Fin 3) : U x s = V s := U_ofCoordinates a V hV s
  have h0 : alpha x 0 = 1 := by simp [hα, a]
  refine ⟨x, ⟨h0, by simp [hU, V], by simp [hU, V], ?_⟩, ?_⟩
  · rw [rDet_eq_zero_iff_fourier x h0]
    simp [hα, hU, a, V]
  · intro y hy
    rcases hy with ⟨hy0, hy1, hy2, hyr⟩
    rcases (rDet_eq_zero_iff_fourier y hy0).1 hyr with ⟨hay1, hay2, hUy0⟩
    apply eq_of_fourier_coordinates
    · funext s
      fin_cases s <;> simp [hα, a, hy0, hay1, hay2, hy1, hy2]
    · funext s
      fin_cases s <;> simp [hU, V, hUy0, hy1, hy2]

example : ∃! x : Space 3 3, alpha x 0 = 1 ∧ U x 1 = 0 ∧ U x 2 = 0 ∧ rDet x = 0 :=
  existsUnique_chart_zero 0 0 (by simp) (by simp)

end QuantumLoops.Cubic
