/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Cubic.Expansion
public import QuantumLoops.Isotopy.Product
public import QuantumLoops.Measure.Yokota

/-! # Mode coordinates (Fourier modes) for the real Albert algebra -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops
open QuantumLoops.Waves QuantumLoops.Isotopy

namespace QuantumLoops.Model

/-- The mode coordinates of the Hermitian octonionic matrix in `thm:determinant`.
The upper entries are ordered as positions 01, 02, 12. On the real form the scalars
`alpha x s` are real, so taking real parts in this formula leaves them unchanged. -/
def thetaReal (x : Space 3 3) : Hermitian3 :=
  (fun s => (alpha x s).re,
    ![leftInput (U x 2), octConj (rightInput (U x 1)), octConj (output (U x 0))])

private theorem ofReal_re_of_star_eq {z : ℂ} (hz : star z = z) : (z.re : ℂ) = z := by
  have him := congrArg Complex.im hz
  rw [Complex.star_def, Complex.conj_im] at him
  exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)

private theorem mode_hermitian {x : Space 3 3} (hx : x ∈ Jset) (s : Fin 3) :
    (mode x s).IsHermitian := by
  rw [Matrix.IsHermitian, ← mode_tauMap, show tauMap x = x from hx]

private theorem alpha_star {x : Space 3 3} (hx : x ∈ Jset) (s : Fin 3) :
    star (alpha x s) = alpha x s := by
  rw [alpha, star_div₀, star_sqrt3, ← Matrix.trace_conjTranspose, (mode_hermitian hx s).eq]

private theorem wave_hermitian {x : Space 3 3} (hx : x ∈ Jset) (s : Fin 3) :
    (U x s).IsHermitian := by
  have hm := (mode_hermitian hx s).eq
  rw [Matrix.IsHermitian, U, traceless, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, star_div₀, ← Matrix.trace_conjTranspose, hm]
  simp only [star_ofNat]

private theorem octConj_octConj (a : Octonion) : octConj (octConj a) = a := by
  ext <;> simp [octConj]

private theorem octNormSq_conj (a : Octonion) : Measure.octNormSq (octConj a) = Measure.octNormSq a := by
  simp [Measure.octNormSq, octConj]

private theorem octRe_mul_cycle (a b c : Octonion) :
    (octMul (octMul a b) c).1.re = (octMul b (octMul c a)).1.re := by
  simp [octMul]
  ring

private theorem trace_product_real (A B : Mat3) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((A * B).trace).re : ℂ) = (A * B).trace := by
  apply ofReal_re_of_star_eq
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]

/-- The Albert determinant of the prescribed mode coordinates is the cubic `N`. -/
theorem thetaReal_det {x : Space 3 3} (hx : x ∈ Jset) :
    (Measure.albertDet (thetaReal x) : ℂ) = Ncubic x := by
  have ha (s : Fin 3) : ((alpha x s).re : ℂ) = alpha x s :=
    ofReal_re_of_star_eq (alpha_star hx s)
  have h0 := octNormSq_output (U x 0) (trace_traceless _) (wave_hermitian hx 0)
  have h1 := octNormSq_rightInput (U x 1) (trace_traceless _) (wave_hermitian hx 1)
  have h2 := octNormSq_leftInput (U x 2) (trace_traceless _) (wave_hermitian hx 2)
  have htr := octInner_output (U x 0) (okubo (U x 1) (U x 2)) (trace_traceless _)
    (trace_okubo _ _) (wave_hermitian hx 0)
    (okubo_isHermitian (wave_hermitian hx 1) (wave_hermitian hx 2))
  have hc := congrArg (fun r : ℝ => (r : ℂ)) htr
  push_cast at hc
  rw [trace_product_real _ _ (wave_hermitian hx 0)
    (okubo_isHermitian (wave_hermitian hx 1) (wave_hermitian hx 2))] at hc
  have hmul := output_okubo (U x 1) (U x 2) (trace_traceless _) (trace_traceless _)
    (wave_hermitian hx 1) (wave_hermitian hx 2)
  rw [Cubic.Ncubic_fourier, Fin.sum_univ_three]
  simp only [Measure.albertDet, thetaReal, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, octConj_octConj, octNormSq_conj, octRe_mul_cycle]
  push_cast
  rw [ha, ha, ha, h0, h1, h2, ← hmul, hc]
  ring

private theorem trace_jordanSq (a : Hermitian3) :
    jordanTrace (jordanMul a a) =
      (∑ i, a.1 i ^ 2) + 2 * ∑ i, Measure.octNormSq (a.2 i) := by
  simp [jordanTrace, jordanMul, octMatrixMul, hermitianMatrix, octScalar, octMul, octConj,
    Fin.sum_univ_three, Measure.octNormSq, Quaternion.normSq_def', pow_two]
  ring

/-- The trace norm of the prescribed mode coordinates equals the Hilbert norm on `Jset`. -/
theorem thetaReal_norm {x : Space 3 3} (hx : x ∈ Jset) :
    ‖Measure.albertCoord (thetaReal x)‖ = ‖x‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), Measure.inner_albertCoord,
    trace_jordanSq, inner_eq_modes]
  have ha (s : Fin 3) : ((alpha x s).re : ℂ) = alpha x s :=
    ofReal_re_of_star_eq (alpha_star hx s)
  have hf (s : Fin 3) : Waves.frob (U x s) (U x s) = 2 * nu (U x s) := by
    rw [Waves.frob, (wave_hermitian hx s).eq, nu]
    ring
  have h0 := octNormSq_output (U x 0) (trace_traceless _) (wave_hermitian hx 0)
  have h1 := octNormSq_rightInput (U x 1) (trace_traceless _) (wave_hermitian hx 1)
  have h2 := octNormSq_leftInput (U x 2) (trace_traceless _) (wave_hermitian hx 2)
  congr 1
  simp only [Fin.sum_univ_three, thetaReal, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, octNormSq_conj, hf, alpha_star hx]
  push_cast
  rw [ha, ha, ha, h0, h1, h2]
  ring

private theorem octConj_add (a b : Octonion) : octConj (a + b) = octConj a + octConj b := by
  simp [octConj, star_add, add_comm]

private theorem octConj_smul (r : ℝ) (a : Octonion) : octConj (r • a) = r • octConj a := by
  simp [octConj]

/-- The Fourier identification as a real linear map. Its domain restriction to `Jset`
is the real Albert identification. -/
def thetaRealLinear : Space 3 3 →ₗ[ℝ] Hermitian3 where
  toFun := thetaReal
  map_add' x y := by
    apply Prod.ext
    · funext s
      change (alpha (x + y) s).re = (alpha x s).re + (alpha y s).re
      rw [alpha_add, Complex.add_re]
    · funext s
      fin_cases s <;> simp [thetaReal, U_add, leftInput_add, rightInput_add, output_add, octConj_add]
  map_smul' r x := by
    apply Prod.ext
    · funext s
      change (alpha ((r : ℂ) • x) s).re = r * (alpha x s).re
      rw [alpha_smul, Complex.re_ofReal_mul]
    · funext s
      change (thetaReal ((r : ℂ) • x)).2 s = r • (thetaReal x).2 s
      have hU (t : Fin 3) : U ((r : ℂ) • x) t = (r : ℂ) • U x t := U_smul _ _ _
      fin_cases s
      · change leftInput (U ((r : ℂ) • x) 2) = r • leftInput (U x 2)
        rw [hU, leftInput_smul]
      · change octConj (rightInput (U ((r : ℂ) • x) 1)) = r • octConj (rightInput (U x 1))
        rw [hU, rightInput_smul, octConj_smul]
      · change octConj (output (U ((r : ℂ) • x) 0)) = r • octConj (output (U x 0))
        rw [hU, output_smul, octConj_smul]

@[simp] theorem thetaRealLinear_apply (x : Space 3 3) : thetaRealLinear x = thetaReal x := rfl

private theorem mode_pPhase (s t : Fin 3) :
    mode (pPhase s) t = if t = s then sqrt3⁻¹ • (1 : Mat3) else 0 := by
  simp only [mode, block_pPhase, smul_smul]
  rw [← Finset.sum_smul]
  simp_rw [← mul_div_assoc, ← Finset.sum_div, phase_orth]
  split <;> simp

theorem pPhase_mem_Jset (s : Fin 3) : pPhase s ∈ Jset := by
  show tauMap (pPhase s) = pPhase s
  have hm : mode (tauMap (pPhase s)) = mode (pPhase s) := by
    funext t
    simp only [mode_tauMap, mode_pPhase]
    split
    · rw [Matrix.conjTranspose_smul, star_inv₀, star_sqrt3, Matrix.conjTranspose_one]
    · rw [Matrix.conjTranspose_zero]
  exact (ofModes_mode _).symm.trans ((congrArg ofModes hm).trans (ofModes_mode _))

private theorem alpha_pPhase (s t : Fin 3) :
    alpha (pPhase s) t = if t = s then 1 else 0 := by
  rw [alpha, mode_pPhase]
  split
  · simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    rw [div_eq_mul_inv, mul_comm sqrt3⁻¹, mul_assoc, sqrt3_inv_mul_inv]
    norm_num
  · simp

private theorem U_pPhase (s t : Fin 3) : U (pPhase s) t = 0 := by
  rw [U, mode_pPhase]
  split <;> simp [traceless]

/-- Each reference state `p_s` (`pPhase`) is sent to the corresponding diagonal matrix unit. -/
theorem thetaReal_pPhase (s : Fin 3) :
    thetaReal (pPhase s) = (fun t => if t = s then 1 else 0, fun _ => 0) := by
  apply Prod.ext
  · funext t
    change (alpha (pPhase s) t).re = _
    rw [alpha_pPhase]
    split <;> simp_all
  · have houtput : output (0 : Mat3) = 0 := by apply Prod.ext <;> ext <;> simp [output, coords]
    have hright : rightInput (0 : Mat3) = 0 := by simp [rightInput, okubo, traceless, houtput]
    have hleft : leftInput (0 : Mat3) = 0 := by simp [leftInput, okubo, traceless, houtput]
    funext t
    fin_cases t <;> simp [thetaReal, U_pPhase, houtput, hright, hleft, octConj]

/-- The identity element `𝟏` is sent to the identity matrix. -/
theorem thetaReal_one : thetaReal one = hermitianOne := by
  have h : one = ∑ s, pPhase s := by
    have he : e0 = sqrt3⁻¹ • one := rfl
    calc
      one = sqrt3 • e0 := by rw [he, smul_smul, mul_inv_cancel₀ sqrt3_ne_zero, one_smul]
      _ = _ := by rw [e0_eq_sum_pPhase, smul_smul, mul_inv_cancel₀ sqrt3_ne_zero, one_smul]
  rw [h, ← thetaRealLinear_apply, map_sum]
  simp only [thetaRealLinear_apply, thetaReal_pPhase]
  apply Prod.ext
  · funext t
    simp [hermitianOne, Prod.fst_sum, Finset.sum_ite_eq]
  · rw [Prod.snd_sum]
    change (∑ _ : Fin 3, (0 : Fin 3 → Octonion)) = 0
    simp

/-- The unit maximizer `e₀`, multiplied by `√3`, is sent to the identity matrix. -/
theorem thetaReal_sqrt3_e0 : thetaReal (sqrt3 • e0) = hermitianOne := by
  change thetaReal (sqrt3 • sqrt3⁻¹ • one) = hermitianOne
  rw [smul_smul, mul_inv_cancel₀ sqrt3_ne_zero, one_smul, thetaReal_one]

end QuantumLoops.Model
