/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Spin.SpinorBridge

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix

namespace QuantumLoops.Spin

section Coordinates

variable {ι : Type*} [Fintype ι]

def vecRe (q : ι → ℂ) : ι → ℝ := fun i => (q i).re
def vecIm (q : ι → ℂ) : ι → ℝ := fun i => (q i).im
def vecOfReal (q : ι → ℝ) : ι → ℂ := fun i => q i

theorem vecOfReal_dot (x y : ι → ℝ) :
    vecOfReal x ⬝ᵥ vecOfReal y = ((x ⬝ᵥ y : ℝ) : ℂ) := by
  simp [vecOfReal, dotProduct, Complex.ofReal_sum]

theorem dot_self_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

theorem complex_dot_self_re (q : ι → ℂ) :
    (q ⬝ᵥ q).re = vecRe q ⬝ᵥ vecRe q - vecIm q ⬝ᵥ vecIm q := by
  simp [dotProduct, vecRe, vecIm, Complex.mul_re, Finset.sum_sub_distrib, Complex.re_sum]

theorem complex_dot_self_im (q : ι → ℂ) :
    (q ⬝ᵥ q).im = 2 * (vecRe q ⬝ᵥ vecIm q) := by
  simp only [dotProduct, vecRe, vecIm, Complex.im_sum, Complex.mul_im]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem complex_vec_norm_sq (q : ι → ℂ) :
    ‖(WithLp.toLp 2 q : EuclideanSpace ℂ ι)‖ ^ 2 =
      vecRe q ⬝ᵥ vecRe q + vecIm q ⬝ᵥ vecIm q := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, vecRe, vecIm, Complex.sq_norm, Complex.normSq_apply,
    Finset.sum_add_distrib]

theorem complex_vec_null (q : ι → ℂ) (hq : q ⬝ᵥ q = 0) :
    vecRe q ⬝ᵥ vecRe q = vecIm q ⬝ᵥ vecIm q ∧ vecRe q ⬝ᵥ vecIm q = 0 := by
  have hr := congrArg Complex.re hq
  have hi := congrArg Complex.im hq
  rw [complex_dot_self_re, Complex.zero_re] at hr
  rw [complex_dot_self_im, Complex.zero_im] at hi
  exact ⟨sub_eq_zero.mp hr, (mul_eq_zero.mp hi).resolve_left (by norm_num)⟩

theorem vec_im_zero_of_dot_re (q : ι → ℂ)
    (h : (q ⬝ᵥ q).re = ‖(WithLp.toLp 2 q : EuclideanSpace ℂ ι)‖ ^ 2) : vecIm q = 0 := by
  rw [complex_dot_self_re, complex_vec_norm_sq] at h
  exact dotProduct_self_eq_zero.mp (by linarith)

/-- An isometry which fixes a specified unit line and negates its orthogonal complement. -/
def lineReflection (n x : ι → ℝ) : ι → ℝ := (2 * (n ⬝ᵥ x)) • n - x

theorem lineReflection_dot {n : ι → ℝ} (hn : n ⬝ᵥ n = 1) (x y : ι → ℝ) :
    lineReflection n x ⬝ᵥ lineReflection n y = x ⬝ᵥ y := by
  simp only [lineReflection, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hn]
  rw [dotProduct_comm x n]
  ring

theorem exists_lineReflection_to {x y fallback : ι → ℝ} (hx : x ⬝ᵥ x = 1)
    (hy : y ⬝ᵥ y = 1) (hf : fallback ⬝ᵥ fallback = 1) (hfy : fallback ⬝ᵥ y = 0) :
    ∃ n : ι → ℝ, n ⬝ᵥ n = 1 ∧ lineReflection n x = y ∧
      (∀ z, x ⬝ᵥ z = 0 → y ⬝ᵥ z = 0 → fallback ⬝ᵥ z = 0 → n ⬝ᵥ z = 0) := by
  by_cases h : x + y = 0
  · have hyx : x = -y := eq_neg_of_add_eq_zero_left h
    refine ⟨fallback, hf, ?_, fun z _ _ hz => hz⟩
    simp [lineReflection, hyx, hfy]
  · let s := x + y
    let d := s ⬝ᵥ s
    have hd : 0 < d :=
      lt_of_le_of_ne (dot_self_nonneg s) (Ne.symm (mt dotProduct_self_eq_zero.mp h))
    let r := Real.sqrt d
    have hr : r ≠ 0 := (Real.sqrt_pos.2 hd).ne'
    have hrsq : r * r = d := Real.mul_self_sqrt hd.le
    have hds : d = 2 * (s ⬝ᵥ x) := by
      dsimp [d, s]
      simp only [dotProduct_add, add_dotProduct, hx, hy]
      rw [dotProduct_comm x y]
      ring
    refine ⟨r⁻¹ • s, ?_, ?_, ?_⟩
    · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      change r⁻¹ * (r⁻¹ * d) = 1
      rw [← hrsq]
      field_simp
    · simp only [lineReflection, smul_dotProduct, smul_eq_mul, smul_smul]
      have he : 2 * (r⁻¹ * (s ⬝ᵥ x)) * r⁻¹ = 1 := by
        field_simp
        linarith
      rw [he, one_smul]
      simp [s]
    · intro z hxz hyz _
      simp [s, smul_dotProduct, add_dotProduct, hxz, hyz]

end Coordinates

end QuantumLoops.Spin
