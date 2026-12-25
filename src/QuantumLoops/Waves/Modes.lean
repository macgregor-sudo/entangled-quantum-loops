/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Waves.Operations
public import QuantumLoops.Core.Copies
public import QuantumLoops.Triangle.QRev

/-! Fourier modes, the reference state `pPhase 0`, and the real and tangent coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators InnerProductSpace Matrix ComplexConjugate
open Challenge.EntangledLoops

namespace QuantumLoops.Waves

def pPhase (s : Fin 3) : Space 3 3 :=
  ofBlocks fun j => (phase j s / 3) • (1 : Mat3)

def Tangent (x : Space 3 3) : Prop :=
  block x 0 + block x 1 + block x 2 = 0 ∧ ∀ j : Fin 3, (block x j).trace = 0

/-- Frobenius inner product in complex matrix coordinates. -/
def frob (A B : Mat3) : ℂ := (Aᴴ * B).trace

/-- Frobenius squared norm in complex matrix coordinates. -/
def frobSq (A : Mat3) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem mode_add (x y : Space 3 3) (s : Fin 3) :
    mode (x + y) s = mode x s + mode y s := by
  simp only [mode, Core.block_add, smul_add, Finset.sum_add_distrib]

theorem mode_smul (c : ℂ) (x : Space 3 3) (s : Fin 3) :
    mode (c • x) s = c • mode x s := by
  simp only [mode, Core.block_smul, Finset.smul_sum]
  simp only [smul_comm c]

theorem alpha_add (x y : Space 3 3) (s : Fin 3) :
    alpha (x + y) s = alpha x s + alpha y s := by
  rw [alpha, mode_add, Matrix.trace_add, add_div]
  rfl

theorem alpha_smul (c : ℂ) (x : Space 3 3) (s : Fin 3) :
    alpha (c • x) s = c * alpha x s := by
  rw [alpha, mode_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
  rfl

theorem U_add (x y : Space 3 3) (s : Fin 3) : U (x + y) s = U x s + U y s := by
  simp only [U, mode_add, traceless_add]

theorem U_smul (c : ℂ) (x : Space 3 3) (s : Fin 3) : U (c • x) s = c • U x s := by
  simp only [U, mode_smul, traceless_smul]

@[simp] theorem phase_zero_left (s : Fin 3) : phase 0 s = 1 := by
  fin_cases s <;> rfl

@[simp] theorem phase_zero_right (j : Fin 3) : phase j 0 = 1 := by
  fin_cases j <;> rfl

theorem phase_symm (j s : Fin 3) : phase j s = phase s j := by
  fin_cases j <;> fin_cases s <;> rfl

@[simp] theorem star_omega_sq : star (omega ^ 2) = omega := by
  rw [← star_omega, star_star]

@[simp] theorem omega_mul_omega_sq : omega * omega ^ 2 = 1 := by
  rw [← pow_succ', omega_cube]

@[simp] theorem omega_sq_mul_omega : omega ^ 2 * omega = 1 := by
  rw [← pow_succ, omega_cube]

@[simp] theorem omega_sq_sq : (omega ^ 2) ^ 2 = omega := by
  rw [← pow_mul, show (2 : ℕ) * 2 = 3 + 1 by decide, pow_add, omega_cube, pow_one, one_mul]

theorem phase_eq_pow (j s : Fin 3) : phase j s = omega ^ (j.val * s.val) := by
  have h : omega ^ 4 = omega := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, omega_sq_sq]
  fin_cases j <;> fin_cases s <;> norm_num [phase, h]

theorem phase_orth (s t : Fin 3) :
    ∑ j, star (phase j s) * phase j t = if s = t then (3 : ℂ) else 0 := by
  have h : omega ^ 2 * omega ^ 2 = omega := by rw [← pow_two, omega_sq_sq]
  fin_cases s <;> fin_cases t <;> norm_num [Fin.sum_univ_three, phase]
  all_goals try simp only [starRingEnd_apply, star_omega, omega_mul_omega_sq,
    omega_sq_mul_omega, omega_sq_sq, h]
  all_goals try norm_num
  all_goals linear_combination omega_sq_add_omega_add_one

theorem sqrt3_inv_mul_inv : sqrt3⁻¹ * sqrt3⁻¹ = (3 : ℂ)⁻¹ := by
  rw [← pow_two, inv_pow, sqrt3_sq]

/-- An entry of the unitary Fourier matrix. -/
def fourierCoeff (j s : Fin 3) : ℂ := sqrt3⁻¹ * phase j s

theorem fourierCoeff_symm (j s : Fin 3) : fourierCoeff j s = fourierCoeff s j := by
  rw [fourierCoeff, fourierCoeff, phase_symm j s]

theorem fourierCoeff_orth (s t : Fin 3) :
    ∑ j, star (fourierCoeff j s) * fourierCoeff j t = if s = t then (1 : ℂ) else 0 := by
  calc
    _ = (sqrt3⁻¹ * sqrt3⁻¹) * ∑ j, star (phase j s) * phase j t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [fourierCoeff, star_mul, star_inv₀, star_sqrt3]
      ring
    _ = _ := by rw [phase_orth, sqrt3_inv_mul_inv]; split <;> norm_num

theorem mode_eq_sum (x : Space 3 3) (s : Fin 3) :
    mode x s = ∑ j, star (fourierCoeff j s) • block x j := by
  simp only [mode, fourierCoeff, star_mul, star_inv₀, star_sqrt3, Finset.smul_sum, smul_smul]
  simp only [mul_comm]

theorem block_ofModes_eq_sum (M : Fin 3 → Mat3) (j : Fin 3) :
    block (ofModes M) j = ∑ s, fourierCoeff j s • M s := by
  simp only [block_ofModes, fourierCoeff, Finset.smul_sum, smul_smul]

private theorem sum_smul_sum (a : Fin 3 → ℂ) (b : Fin 3 → Fin 3 → ℂ) (M : Fin 3 → Mat3) :
    (∑ j, a j • ∑ s, b j s • M s) = ∑ s, (∑ j, a j * b j s) • M s := by
  simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]

theorem mode_ofModes (M : Fin 3 → Mat3) (s : Fin 3) : mode (ofModes M) s = M s := by
  simp only [mode_eq_sum, block_ofModes_eq_sum, sum_smul_sum, fourierCoeff_orth]
  simp [ite_smul]

theorem ofModes_mode (x : Space 3 3) : ofModes (mode x) = x := by
  apply Core.ext_block
  intro j
  simp only [block_ofModes_eq_sum, mode_eq_sum, sum_smul_sum]
  have h (t : Fin 3) :
      ∑ s, fourierCoeff j s * star (fourierCoeff t s) = if t = j then (1 : ℂ) else 0 := by
    simpa only [mul_comm, fourierCoeff_symm j, fourierCoeff_symm t] using fourierCoeff_orth t j
  simp only [h, ite_smul, one_smul, zero_smul]
  simp

theorem mode_eq_split (x : Space 3 3) (s : Fin 3) :
    mode x s = (alpha x s / sqrt3) • (1 : Mat3) + U x s := by
  have hc : alpha x s / sqrt3 = (mode x s).trace / 3 := by
    rw [alpha, div_div, ← pow_two, sqrt3_sq]
  rw [hc, U, traceless]
  abel_nf

private theorem frob_sum_left (M : Fin 3 → Mat3) (N : Mat3) :
    frob (∑ s, M s) N = ∑ s, frob (M s) N := by
  simp only [frob, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]

private theorem frob_sum_right (M : Mat3) (N : Fin 3 → Mat3) :
    frob M (∑ s, N s) = ∑ s, frob M (N s) := by
  simp only [frob, Matrix.mul_sum, Matrix.trace_sum]

theorem frob_smul_smul (a b : ℂ) (M N : Mat3) :
    frob (a • M) (b • N) = (star a * b) * frob M N := by
  simp only [frob, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, mul_assoc]
  ring

theorem inner_ofModes (M N : Fin 3 → Mat3) :
    ⟪ofModes M, ofModes N⟫_ℂ = ∑ s, frob (M s) (N s) := by
  rw [Core.inner_eq_sum_trace]
  change (∑ j, frob (block (ofModes M) j) (block (ofModes N) j)) = _
  simp only [block_ofModes_eq_sum, frob_sum_left, frob_sum_right, frob_smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, fourierCoeff_orth, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single s] <;> simp_all

theorem frob_add_left (A B C : Mat3) : frob (A + B) C = frob A C + frob B C := by
  simp only [frob, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

theorem frob_add_right (A B C : Mat3) : frob A (B + C) = frob A B + frob A C := by
  simp only [frob, Matrix.mul_add, Matrix.trace_add]

theorem frob_smul_left (a : ℂ) (M N : Mat3) : frob (a • M) N = star a * frob M N := by
  simpa only [one_smul, mul_one] using frob_smul_smul a 1 M N

theorem frob_smul_right (b : ℂ) (M N : Mat3) : frob M (b • N) = b * frob M N := by
  simpa only [one_smul, star_one, one_mul] using frob_smul_smul 1 b M N

@[simp] theorem frob_one_left (M : Mat3) : frob 1 M = M.trace := by
  simp [frob]

@[simp] theorem frob_one_right (M : Mat3) : frob M 1 = star M.trace := by
  simp [frob, Matrix.trace_conjTranspose]

theorem inner_eq_modes (x y : Space 3 3) :
    ⟪x, y⟫_ℂ = ∑ s, (star (alpha x s) * alpha y s + frob (U x s) (U y s)) := by
  calc
    _ = ⟪ofModes (mode x), ofModes (mode y)⟫_ℂ := by rw [ofModes_mode, ofModes_mode]
    _ = _ := by
      rw [inner_ofModes]
      refine Finset.sum_congr rfl fun s _ => ?_
      calc
        frob (mode x s) (mode y s) =
            frob ((alpha x s / sqrt3) • (1 : Mat3) + U x s)
              ((alpha y s / sqrt3) • (1 : Mat3) + U y s) :=
          congrArg₂ frob (mode_eq_split x s) (mode_eq_split y s)
        _ = _ := by
          have ht (z : Space 3 3) : (U z s).trace = 0 := trace_traceless _
          rw [frob_add_left, frob_add_right, frob_add_right, frob_smul_smul]
          simp only [frob_smul_left, frob_smul_right, frob_one_left,
            frob_one_right, trace_one, ht, star_zero, mul_zero, zero_add, add_zero,
            star_div₀, star_sqrt3, star_ofNat]
          rw [div_mul_div_comm, ← pow_two, sqrt3_sq]
          ring

theorem tangent_iff (x : Space 3 3) :
    Tangent x ↔ (∀ s : Fin 3, alpha x s = 0) ∧ U x 0 = 0 := by
  have h0 : mode x 0 = sqrt3⁻¹ • (block x 0 + block x 1 + block x 2) := by
    simp only [mode, phase_zero_right, star_one, one_smul, Fin.sum_univ_three]
  constructor
  · rintro ⟨hx, ht⟩
    refine ⟨fun s => ?_, ?_⟩
    · simp [alpha, mode, Matrix.trace_smul, Matrix.trace_sum, ht]
    · simp [U, traceless, h0, hx]
  · rintro ⟨ha, hu⟩
    have hs (s : Fin 3) : (mode x s).trace = 0 :=
      (div_eq_zero_iff.mp (ha s)).resolve_right sqrt3_ne_zero
    have hz : mode x 0 = 0 := by simp [mode_eq_split x 0, ha, hu]
    refine ⟨?_, fun j => ?_⟩
    · exact (smul_eq_zero.mp (h0 ▸ hz)).resolve_left (inv_ne_zero sqrt3_ne_zero)
    · conv_lhs => rw [← ofModes_mode x]
      simp [Matrix.trace_smul, Matrix.trace_sum, hs]

theorem star_phase_two (s : Fin 3) : star (phase 2 s) = phase 1 s := by
  fin_cases s <;> simp [phase, -RCLike.star_def, -Complex.star_def]

theorem star_phase_one (s : Fin 3) : star (phase 1 s) = phase 2 s := by
  rw [← star_phase_two, star_star]

theorem mode_tauMap (x : Space 3 3) (s : Fin 3) :
    mode (tauMap x) s = (mode x s)ᴴ := by
  have h0 : block (tauMap x) 0 = (block x 0)ᴴ := rfl
  have h1 : block (tauMap x) 1 = (block x 2)ᴴ := rfl
  have h2 : block (tauMap x) 2 = (block x 1)ᴴ := rfl
  simp only [mode, Fin.sum_univ_three, h0, h1, h2, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, star_inv₀, star_sqrt3, phase_zero_left, star_one,
    one_smul, star_phase_one, star_phase_two]
  abel_nf

theorem block_tangent (x : Space 3 3) (hx : Tangent x) (j : Fin 3) :
    block x j = sqrt3⁻¹ • (phase j 1 • U x 1 + phase j 2 • U x 2) := by
  obtain ⟨ha, hU⟩ := (tangent_iff x).mp hx
  have hmode (s : Fin 3) : mode x s = U x s := by simp [mode_eq_split x s, ha]
  conv_lhs => rw [← ofModes_mode x]
  simp [Fin.sum_univ_three, hmode, hU]

theorem frob_frobSq (A : Mat3) : frob A A = (frobSq A : ℂ) := by
  simp only [frob, frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change conj (A i j) * A i j = _
  rw [Complex.conj_mul']

@[simp] theorem block_pPhase (s j : Fin 3) :
    block (pPhase s) j = (phase j s / 3) • (1 : Mat3) := rfl

theorem pPhase_orthonormal : Orthonormal ℂ pPhase := by
  rw [orthonormal_iff_ite]
  intro s t
  rw [Core.inner_eq_sum_trace]
  change (∑ j, frob (block (pPhase s) j) (block (pPhase t) j)) = _
  simp only [block_pPhase, frob_smul_smul, frob_one_left, trace_one, star_div₀, star_ofNat]
  calc
    _ = (1 / 3 : ℂ) * ∑ j, star (phase j s) * phase j t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [phase_orth]; split <;> norm_num

private theorem phase_two_cube (s : Fin 3) : phase 2 s ^ 3 = 1 := by
  have h : (omega ^ 2) ^ 3 = 1 := by rw [← pow_mul, show (2 : ℕ) * 3 = 3 * 2 by decide,
    pow_mul, omega_cube, one_pow]
  fin_cases s <;> simp [phase, h, omega_cube]

private def centralSU (c : ℂ) (hc : c ^ 3 = 1) : Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  ⟨c • 1, by
    have hn := Complex.norm_eq_one_of_pow_eq_one hc (by decide : 3 ≠ 0)
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, Matrix.one_mul,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
      simp
    · simp [hc]⟩

theorem pPhase_closed (s : Fin 3) : ∃ g : Frames 3 3, pPhase s = refState g := by
  let g : Frames 3 3 := ![1, 1, centralSU (phase 2 s) (phase_two_cube s)]
  refine ⟨g, Core.ext_block fun j => ?_⟩
  have hnorm : ((Real.sqrt ((3 : ℕ) * (3 : ℕ)) : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by
    rw [show Real.sqrt ((3 : ℕ) * (3 : ℕ)) = 3 by
      simp]
    norm_num
  rw [block_pPhase, refState, Core.block_smul, Core.block_ofBlocks, Triangle.link_eq, hnorm]
  have h0 : g 0 = 1 := rfl
  have h1 : g 1 = 1 := rfl
  have h2 : (g 2 : Mat3) = phase 2 s • (1 : Mat3) := rfl
  fin_cases j
  · change (phase 0 s / 3) • (1 : Mat3) = 3⁻¹ • ((g 0 : Mat3) * star (g 1 : Mat3))
    simp [h0, h1, div_eq_mul_inv]
  · change (phase 1 s / 3) • (1 : Mat3) = 3⁻¹ • ((g 1 : Mat3) * star (g 2 : Mat3))
    simp [h1, h2, star_smul, star_phase_two, smul_smul, div_eq_mul_inv, mul_comm,
      -RCLike.star_def]
  · change (phase 2 s / 3) • (1 : Mat3) = 3⁻¹ • ((g 2 : Mat3) * star (g 0 : Mat3))
    simp [h0, h2, smul_smul, div_eq_mul_inv, mul_comm]

theorem e0_eq_sum_pPhase : e0 = sqrt3⁻¹ • ∑ s, pPhase s := by
  apply Core.ext_block
  intro j
  rw [e0, Core.block_smul, Core.block_smul]
  congr 1
  rw [Fin.sum_univ_three, Core.block_add, Core.block_add]
  simp only [block_pPhase]
  rw [← add_smul, ← add_smul]
  have hsum : phase j 0 / 3 + phase j 1 / 3 + phase j 2 / 3 = if j = 0 then 1 else 0 := by
    fin_cases j <;> norm_num [phase] <;> linear_combination omega_sq_add_omega_add_one / 3
  rw [hsum]
  fin_cases j <;> simp [one]

theorem pPhase_eq_ofModes (s : Fin 3) :
    pPhase s = ofModes (fun t => if t = s then sqrt3⁻¹ • (1 : Mat3) else 0) := by
  apply Core.ext_block
  intro j
  rw [block_pPhase, block_ofModes]
  simp only [smul_ite, smul_zero, smul_smul]
  rw [Finset.sum_eq_single s] <;> simp only [Finset.mem_univ, not_true_eq_false, false_implies,
    ite_true, smul_smul]
  · congr 1
    rw [div_eq_mul_inv, ← sqrt3_inv_mul_inv]
    ring
  · exact fun t _ ht => ite_eq_right ht

theorem alpha_eq_inner (x : Space 3 3) (s : Fin 3) : alpha x s = ⟪pPhase s, x⟫_ℂ := by
  calc
    _ = ∑ t, frob (if t = s then sqrt3⁻¹ • (1 : Mat3) else 0) (mode x t) := by
      rw [Finset.sum_eq_single s]
      · simp [frob_smul_left, alpha, div_eq_mul_inv, mul_comm, -Complex.star_def]
      · intro t _ h
        simp [h, frob]
      · simp
    _ = _ := by rw [← inner_ofModes, ← pPhase_eq_ofModes, ofModes_mode]

theorem exists_modes (a : Fin 3 → ℂ) (W : Fin 3 → Mat3) (hW : ∀ s, (W s).trace = 0) :
    ∃ x : Space 3 3, ∀ s, alpha x s = a s ∧ U x s = W s := by
  let M : Fin 3 → Mat3 := fun s => (a s / sqrt3) • (1 : Mat3) + W s
  refine ⟨ofModes M, fun s => ?_⟩
  have hm : (M s).trace = a s * sqrt3 := by
    simp only [M, Matrix.trace_add, Matrix.trace_smul, trace_one, hW, add_zero, smul_eq_mul]
    field_simp [sqrt3_ne_zero]
    linear_combination -(a s) * sqrt3_sq
  constructor
  · rw [alpha, mode_ofModes, hm, mul_div_cancel_right₀ _ sqrt3_ne_zero]
  · rw [U, mode_ofModes, traceless, hm]
    change (a s / sqrt3) • (1 : Mat3) + W s - ((a s * sqrt3) / 3) • (1 : Mat3) = W s
    have h : a s * sqrt3 / 3 = a s / sqrt3 := by
      rw [← sqrt3_sq, pow_two, mul_div_mul_right _ _ sqrt3_ne_zero]
    rw [h]
    abel_nf

theorem exists_nonzero_tangent : ∃ x : Space 3 3, Tangent x ∧ x ≠ 0 := by
  let A : Mat3 := Matrix.single 0 1 1
  let W : Fin 3 → Mat3 := ![0, A, 0]
  have hW (s : Fin 3) : (W s).trace = 0 := by
    fin_cases s <;> simp [W, A]
  obtain ⟨x, hx⟩ := exists_modes 0 W hW
  refine ⟨x, (tangent_iff x).mpr ⟨fun s => (hx s).1, (hx 0).2⟩, ?_⟩
  intro hz
  have hA := (hx 1).2
  change U x 1 = A at hA
  rw [hz] at hA
  have hzU : U 0 1 = 0 := by simp [U, mode, traceless]
  rw [hzU] at hA
  have hb := congrFun₂ hA.symm 0 1
  norm_num [A, Matrix.single_apply] at hb

end QuantumLoops.Waves
