/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Excess.Converse

/-! Further identities for the two probabilities `R₊` and `R₋`. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Matrix ComplexConjugate
open Challenge.EntangledLoops QuantumLoops.Measure

namespace QuantumLoops.Excess

theorem rDet_eq_omega (x : Space 3 3) : rDet x = 2 / 5 * ‖omegaMap x‖ ^ 2 := by
  rw [Triangle.rDet_eq, omegaMap, norm_neg]

theorem B_symmetric (a v : Space 3 3) : B a v = B v a := by
  rw [B_eq_neg_qPolarization, B_eq_neg_qPolarization, qPolarization_comm]

theorem B_add_left (a a' v : Space 3 3) : B (a + a') v = B a v + B a' v := by
  simp only [B_eq_neg_qPolarization, qPolarization_eq, qPolar_add_left, smul_add, neg_add]

theorem B_add_right (a v v' : Space 3 3) : B a (v + v') = B a v + B a v' := by
  simp only [B_eq_neg_qPolarization, qPolarization_eq, qPolar_add_right, smul_add, neg_add]

theorem B_smul_left (c : ℂ) (a v : Space 3 3) : B (c • a) v = c • B a v := by
  simp only [B_eq_neg_qPolarization, qPolarization_eq, qPolar_smul_left, smul_neg, smul_comm c (2 : ℂ)]

theorem B_smul_right (c : ℂ) (a v : Space 3 3) : B a (c • v) = c • B a v := by
  simp only [B_eq_neg_qPolarization, qPolarization_eq, qPolar_smul_right, smul_neg, smul_comm c (2 : ℂ)]

theorem omegaMap_add_smul (s t : ℂ) (a v : Space 3 3) :
    omegaMap (s • a + t • v) = s ^ 2 • omegaMap a + (s * t) • B a v + t ^ 2 • omegaMap v := by
  simp only [omegaMap, B_eq_neg_qPolarization, qMap_add, Triangle.qMap_smul, qPolar_smul_left,
    qPolar_smul_right, qPolarization_eq, smul_neg]
  module

theorem norm_p : ‖p‖ = 1 := by
  rw [p_eq_reference, Core.norm_refState (by decide) (by decide)]

theorem norm_pReverse : ‖pReverse‖ = 1 := by
  rw [pReverse_eq_reversal, Core.norm_revState (by decide) (by decide)]

theorem readings_full :
    ‖p‖ = 1 ∧ ‖pReverse‖ = 1 ∧ ‖e‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪e, y⟫_ℂ = 0 ∧
    p = (Real.sqrt 3 : ℂ)⁻¹ • (e + (Real.sqrt 2 : ℂ) • y) ∧
    -pReverse = (Real.sqrt 3 : ℂ)⁻¹ • (e - (Real.sqrt 2 : ℂ) • y) ∧
    rDet p = 0 ∧ rDet e = 2 / 15 ∧ rDet y = 1 / 10 ∧ rDet pReverse = 16 / 135 := by
  obtain ⟨hp, he, hy, hp', hplus, hminus⟩ := readings
  exact ⟨norm_p, norm_pReverse, norm_e0, norm_y, inner_e_y, hplus, hminus, hp, he, hy, hp'⟩

theorem original_sign_excess :
    Rplus e y = 0 ∧ Rminus e y = 16 / 135 ∧ (rDet e + 4 * rDet y) / 9 = 8 / 135 ∧ excess e y = 0 := by
  obtain ⟨hp, he, hy, hp', hplus, hminus⟩ := readings
  have hRplus : Rplus e y = 0 := by rw [Rplus, ← hplus, hp]
  have hRminus : Rminus e y = 16 / 135 := by
    rw [Rminus, ← hminus, Triangle.rDet_eq, show -pReverse = (-1 : ℂ) • pReverse by simp,
      Triangle.qMap_smul]
    norm_num
    rw [Triangle.rDet_eq] at hp'
    exact hp'
  have hsum : (rDet e + 4 * rDet y) / 9 = 8 / 135 := by rw [he, hy]; norm_num
  refine ⟨hRplus, hRminus, hsum, ?_⟩
  rw [excess, hRplus, hRminus, hsum]
  norm_num

theorem excess_invariant (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3)
    (hg : ∀ x, rDet (g x) = rDet x) (a v : Space 3 3) : excess (g a) (g v) = excess a v := by
  unfold excess Rplus Rminus
  simp only [← map_smul, ← map_add, ← map_sub, hg]

/-- The coefficient of t² in the quartic evaluated on a real line is the four-point second
difference. -/
theorem rDet_real_line (a v : Space 3 3) (t : ℝ) :
    rDet (a + (t : ℂ) • v) =
      rDet a + (4 / 5 * (⟪omegaMap a, B a v⟫_ℂ).re) * t + fourPoint a v * t ^ 2 +
        (4 / 5 * (⟪B a v, omegaMap v⟫_ℂ).re) * t ^ 3 + rDet v * t ^ 4 := by
  have he : omegaMap (a + (t : ℂ) • v) =
      omegaMap a + (t : ℂ) • B a v + (t : ℂ) ^ 2 • omegaMap v := by
    simpa using omegaMap_add_smul 1 (t : ℂ) a v
  rw [rDet_eq_omega, rDet_eq_omega, rDet_eq_omega, he, fourPoint_eq, B_eq_neg_qPolarization,
    omegaMap, omegaMap, @norm_add_sq ℂ, @norm_add_sq ℂ]
  simp only [inner_add_left, inner_smul_left, inner_smul_right, inner_neg_neg, norm_smul, norm_neg,
    Complex.norm_real, norm_pow, Real.norm_eq_abs, RCLike.re_to_complex, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, Complex.add_re, Complex.conj_ofReal, mul_pow,
    sq_abs]
  ring

theorem inner_p_eq_trace (v : Space 3 3) :
    ⟪p, v⟫_ℂ = ((1 / 3 : ℂ) *
      ((block v 0).trace + (block v 1).trace + (block v 2).trace)) := by
  simp [Core.inner_eq_sum_trace, p, Fin.sum_univ_three, Matrix.conjTranspose_smul, Matrix.trace_smul,
    mul_add]

theorem Tp_orthogonal_p {v : Space 3 3} (hv : v ∈ Tp) : ⟪p, v⟫_ℂ = 0 := by
  have h := ((mem_Tp_iff _).1 hv).2
  simp [inner_p_eq_trace, h]

theorem excess_p_nonnegative {v : Space 3 3} (hv : ⟪p, v⟫_ℂ = 0) : 0 ≤ excess p v := by
  rw [excess_p_eq_dist hv]
  positivity

theorem excess_p_eq_zero_iff {v : Space 3 3} (hv : ⟪p, v⟫_ℂ = 0) :
    excess p v = 0 ↔ v ∈ Tp := by
  rw [excess_p_eq_dist hv]
  have hc : IsClosed (Tp : Set (Space 3 3)) := Submodule.isClosed_of_finiteDimensional Tp
  have hm := hc.mem_iff_infDist_zero (x := v) (show (Tp : Set (Space 3 3)).Nonempty from ⟨0, Tp.zero_mem⟩)
  change _ ↔ v ∈ (Tp : Set (Space 3 3))
  rw [hm]
  norm_num

theorem inner_e_eq_zero_iff (v : Space 3 3) : ⟪e, v⟫_ℂ = 0 ↔ (block v 0).trace = 0 := by
  have ht : ⟪one, v⟫_ℂ = (block v 0).trace := by
    rw [inner_one_eq]
    simp [Matrix.trace, Fin.sum_univ_three, Core.block_apply]
  rw [← ht, inner_one_eq_mul_inner_e0]
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  simp [h3]

theorem Le_orthogonal_e {v : Space 3 3} (hv : v ∈ Le) : ⟪e, v⟫_ℂ = 0 :=
  (inner_e_eq_zero_iff _).2 ((mem_Le_iff _).1 hv).2.1

theorem tau_preserves_e_orthogonal {v : Space 3 3} (h : ⟪e, v⟫_ℂ = 0) :
    ⟪e, tauMap v⟫_ℂ = 0 := by
  have ht := inner_tauMap_tauMap e0 v
  rw [tauMap_e0] at ht
  rw [ht]
  exact inner_eq_zero_symm.mp h

theorem tau_real_split (v : Space 3 3) :
    ∃ a b : Space 3 3, tauMap a = a ∧ tauMap b = b ∧ v = a + Complex.I • b ∧
      (⟪a, Complex.I • b⟫_ℂ).re = 0 := by
  refine ⟨jRe v, jIm v, jRe_mem v, jIm_mem v, (jRe_add_I_jIm v).symm, ?_⟩
  have h := inner_tauMap_tauMap (jRe v) (jIm v)
  rw [jRe_mem v, jIm_mem v] at h
  have hc : conj (⟪jRe v, jIm v⟫_ℂ) = ⟪jRe v, jIm v⟫_ℂ :=
    (inner_conj_symm (jIm v) (jRe v)).trans h.symm
  have hi : (⟪jRe v, jIm v⟫_ℂ).im = 0 := by
    have hh := congrArg Complex.im hc
    rw [Complex.conj_im] at hh
    linarith
  simp [inner_smul_right, Complex.mul_re, hi]

theorem B_e_eq_swap {v : Space 3 3} (hv : ⟪e, v⟫_ℂ = 0) :
    (Real.sqrt 3 : ℂ) • B e v = swapBlocks v := by
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  have ht : swapBlocks (-v) = -swapBlocks v := by
    apply Core.ext_block
    intro j
    fin_cases j <;> rfl
  rw [B_eq_neg_qPolarization, qPolarization_e0, trUnit_eq_zero_of_inner_e0 hv, zero_smul, zero_sub, ht]
  simp only [smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ h3, one_smul]

theorem excess_e_eq_trace {v : Space 3 3} (hv : ⟪e, v⟫_ℂ = 0) (hn : ‖v‖ = 1) :
    excess e v = 4 / 135 * (1 - (((block v 0)^2 + (2 : ℂ) • (block v 1 * block v 2)).trace).re) := by
  rw [excess_e_eq_norm hv, @norm_sub_sq ℂ, norm_tauMap, hn]
  rw [← inner_conj_symm v (tauMap v), RCLike.re_to_complex, Complex.conj_re, inner_tauMap_eq_trace,
    Matrix.trace_mul_comm (block v 2) (block v 1)]
  simp [Matrix.trace_add, Matrix.trace_smul, pow_two, Complex.add_re, Complex.mul_re]
  ring

theorem excess_e_nonnegative {v : Space 3 3} (hv : ⟪e, v⟫_ℂ = 0) : 0 ≤ excess e v := by
  rw [excess_e_eq_norm hv]
  positivity

theorem excess_e_eq_zero_iff {v : Space 3 3} (hv : ⟪e, v⟫_ℂ = 0) :
    excess e v = 0 ↔ v ∈ Le := by
  rw [excess_e_eq_norm hv]
  change (2 / 135 : ℝ) * ‖v - tauMap v‖ ^ 2 = 0 ↔ tauMap v = v ∧ ⟪one, v⟫_ℂ = 0
  rw [inner_one_eq_mul_inner_e0, hv, mul_zero]
  have h : (2 / 135 : ℝ) ≠ 0 := by norm_num
  rw [mul_eq_zero, or_iff_right h, pow_eq_zero_iff two_ne_zero, norm_eq_zero, sub_eq_zero]
  simp [eq_comm]

end QuantumLoops.Excess
