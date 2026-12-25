/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Spin.Bound

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate Matrix
open Matrix
open Challenge.EntangledLoops QuantumLoops.Square

namespace QuantumLoops.Spin

theorem spinPhase_I_quadratic (z : SpinSpace) :
    spinQuadratic (spinPhase Complex.I Complex.norm_I z) = -spinQuadratic z := by
  rw [spinPhase_apply]
  change spinQuadratic (Complex.I • (z : SpinIndex → ℂ)) = _
  rw [spinQuadratic_smul, Complex.I_mul_I, neg_one_smul]

theorem exists_align_normal_pair_of_pos (z : SpinSpace) (hz : 0 < spinEnergy z) :
    ∃ U : SpinSpace ≃ₗᵢ[ℂ] SpinSpace, (∀ w, spinEnergy (U w) = spinEnergy w) ∧
      vecRe (spinQuadratic (U z)) = Real.sqrt (spinEnergy z / 2) • axis0 ∧
      vecIm (spinQuadratic (U z)) = Real.sqrt (spinEnergy z / 2) • axis1 := by
  obtain ⟨U₁, hU₁, hRe⟩ := exists_align_real_normal z hz
  let r := Real.sqrt (spinEnergy z / 2)
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  let w := U₁ z
  let q := vecIm (spinQuadratic w)
  let x := r⁻¹ • q
  have hnull := complex_vec_null (spinQuadratic w) (spinQuadratic_null w)
  rw [show vecRe (spinQuadratic w) = r • axis0 from hRe] at hnull
  have hq : q ⬝ᵥ q = r * r := by
    rw [← hnull.1, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      axis0_unit, mul_one]
  have hx : x ⬝ᵥ x = 1 := by
    rw [show x = r⁻¹ • q from rfl, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hq]
    field_simp
  have hx0 : x ⬝ᵥ axis0 = 0 := by
    have ho := hnull.2
    change (r • axis0) ⬝ᵥ q = 0 at ho
    rw [smul_dotProduct, smul_eq_mul] at ho
    rw [show x = r⁻¹ • q from rfl, smul_dotProduct, dotProduct_comm q axis0,
      (mul_eq_zero.mp ho).resolve_left hr0, smul_eq_mul, mul_zero]
  obtain ⟨n, hn, hn1, hnorth⟩ :=
    exists_lineReflection_to hx axis1_unit axis2_unit axis2_dot_axis1
  have hn0 := hnorth axis0 hx0 axis1_dot_axis0 axis2_dot_axis0
  have hflip1 : realNormalFlip axis1 = -axis1 := realNormalFlip_fix axis1 axis1_dot_axis0
  have hline0 : lineReflection n axis0 = -axis0 := by simp [lineReflection, hn0]
  have hs : r • x = q := by
    change r • (r⁻¹ • q) = _
    rw [smul_smul, mul_inv_cancel₀ hr0, one_smul]
  have hf0 : realNormalFlip axis0 = axis0 := realNormalFlip_normal0
  have hr : vecRe (spinQuadratic (spinMatrixEquiv hn w)) = -(r • axis0) := by
    rw [spinMatrixEquiv_re, show vecRe (spinQuadratic w) = r • axis0 from hRe,
      lineReflection_smul, hline0, realNormalFlip_smul, realNormalFlip_neg, hf0, smul_neg]
  have hi : vecIm (spinQuadratic (spinMatrixEquiv hn w)) = -(r • axis1) := by
    rw [spinMatrixEquiv_im, show vecIm (spinQuadratic w) = q from rfl, ← hs,
      lineReflection_smul, hn1, realNormalFlip_smul, hflip1, smul_neg]
  refine ⟨U₁.trans ((spinMatrixEquiv hn).trans (spinPhase Complex.I Complex.norm_I)), ?_, ?_, ?_⟩
  · intro t
    simp only [LinearIsometryEquiv.trans_apply, spinPhase_energy, spinMatrixEquiv_energy, hU₁]
  · change vecRe (spinQuadratic (spinPhase Complex.I Complex.norm_I (spinMatrixEquiv hn w))) = _
    rw [spinPhase_I_quadratic]
    change -vecRe (spinQuadratic (spinMatrixEquiv hn w)) = _
    rw [hr, neg_neg]
  · change vecIm (spinQuadratic (spinPhase Complex.I Complex.norm_I (spinMatrixEquiv hn w))) = _
    rw [spinPhase_I_quadratic]
    change -vecIm (spinQuadratic (spinMatrixEquiv hn w)) = _
    rw [hi, neg_neg]

theorem exists_align_normal_pair (z : SpinSpace) (hz : spinEnergy z = 2) :
    ∃ U : SpinSpace ≃ₗᵢ[ℂ] SpinSpace, (∀ w, spinEnergy (U w) = spinEnergy w) ∧
      vecRe (spinQuadratic (U z)) = axis0 ∧ vecIm (spinQuadratic (U z)) = axis1 := by
  obtain ⟨U, hU, hRe, hIm⟩ := exists_align_normal_pair_of_pos z (by rw [hz]; norm_num)
  rw [hz, show (2 : ℝ) / 2 = 1 by norm_num, Real.sqrt_one, one_smul] at hRe hIm
  exact ⟨U, hU, hRe, hIm⟩

theorem spinCoordinates_of_aligned_normal (z : SpinSpace) (hz : ‖z‖ = 1)
    (hRe : vecRe (spinQuadratic z) = axis0) (hIm : vecIm (spinQuadratic z) = axis1) :
    ∃ u : Fin 8 → ℝ, u ⬝ᵥ u = 1 ∧ z = WithLp.toLp 2 (Sum.elim (vecOfReal u) 0) := by
  have h0 : spinQuadratic z normal0 = 1 := by
    apply Complex.ext
    · simpa [vecRe, axis0] using congrFun hRe normal0
    · simpa [vecIm, axis1, normal1, normal0] using congrFun hIm normal0
  have h1 : spinQuadratic z normal1 = Complex.I := by
    apply Complex.ext
    · simpa [vecRe, axis0, normal1, normal0] using congrFun hRe normal1
    · simpa [vecIm, axis1] using congrFun hIm normal1
  have hreal : vecIm (z : SpinIndex → ℂ) = 0 := by
    apply vec_im_zero_of_dot_re
    rw [← spinQuadratic_normal0, h0, Complex.one_re]
    change 1 = ‖z‖ ^ 2
    rw [hz, one_pow]
  have hval (j) : (z j) = (((z j).re : ℝ) : ℂ) := by
    apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    · simpa [vecIm] using congrFun hreal j
  let u : Fin 8 → ℝ := fun j => (z (Sum.inl j)).re
  let v : Fin 8 → ℝ := fun j => (z (Sum.inr j)).re
  have hul : (z : SpinIndex → ℂ) ∘ Sum.inl = vecOfReal u := funext fun j => hval (Sum.inl j)
  have hvl : (z : SpinIndex → ℂ) ∘ Sum.inr = vecOfReal v := funext fun j => hval (Sum.inr j)
  change ((z : SpinIndex → ℂ) ∘ Sum.inl) ⬝ᵥ ((z : SpinIndex → ℂ) ∘ Sum.inl) +
    ((z : SpinIndex → ℂ) ∘ Sum.inr) ⬝ᵥ ((z : SpinIndex → ℂ) ∘ Sum.inr) = 1 at h0
  change Complex.I * (((z : SpinIndex → ℂ) ∘ Sum.inl) ⬝ᵥ ((z : SpinIndex → ℂ) ∘ Sum.inl) -
    ((z : SpinIndex → ℂ) ∘ Sum.inr) ⬝ᵥ ((z : SpinIndex → ℂ) ∘ Sum.inr)) = Complex.I at h1
  rw [hul, hvl, vecOfReal_dot, vecOfReal_dot] at h0 h1
  have hsum : u ⬝ᵥ u + v ⬝ᵥ v = 1 := by exact_mod_cast h0
  have hdiff : u ⬝ᵥ u - v ⬝ᵥ v = 1 := by
    have ht := mul_left_cancel₀ Complex.I_ne_zero (h1.trans (mul_one Complex.I).symm)
    exact_mod_cast ht
  have hv : v = 0 := dotProduct_self_eq_zero.mp (by linarith)
  refine ⟨u, by linarith, ?_⟩
  ext (j | j)
  · exact congrFun hul j
  · rw [hv] at hvl
    exact congrFun hvl j

def realOctNormal (u : Fin 8 → ℝ) : NormalReal := Sum.elim 0 (Sum.elim 0 u)

theorem realOctNormal_unit {u : Fin 8 → ℝ} (hu : u ⬝ᵥ u = 1) :
    realOctNormal u ⬝ᵥ realOctNormal u = 1 := by
  simpa [realOctNormal] using hu

theorem spinMatrixEquiv_oct_apply {n : Fin 8 → ℝ} (hn : n ⬝ᵥ n = 1) (u v : OctVec) :
    spinMatrixEquiv (realOctNormal_unit hn) (WithLp.toLp 2 (Sum.elim u v)) =
      WithLp.toLp 2
        (Sum.elim (Complex.I • octVecMul (vecOfReal n) (octBar v))
          (Complex.I • octVecMul (octBar u) (vecOfReal n))) := by
  apply (WithLp.equiv 2 (SpinIndex → ℂ)).injective
  change (spinMatrixEquiv (realOctNormal_unit hn)
    (WithLp.toLp 2 (Sum.elim u v)) : SpinIndex → ℂ) = _
  rw [spinMatrixEquiv_apply, spinMatrix, Matrix.fromBlocks_mulVec]
  have h0 : (vecOfReal (realOctNormal n)) normal0 = 0 := rfl
  have h1 : (vecOfReal (realOctNormal n)) normal1 = 0 := rfl
  have ho : normalOct (vecOfReal (realOctNormal n)) = vecOfReal n := rfl
  have hul : Sum.elim u v ∘ Sum.inl = u := rfl
  have hvl : Sum.elim u v ∘ Sum.inr = v := rfl
  simp only [h0, h1, ho, mul_zero, zero_add, sub_zero, zero_smul, zero_mulVec,
    hul, hvl, Matrix.smul_mulVec, zero_add, add_zero, octCoefficient_mulVec,
    octCoefficient_transpose_mulVec]
  rfl

theorem octBar_one : octBar octVecOne = octVecOne := by
  have h : octVecOne 0 = 1 := Pi.single_eq_same _ _
  rw [octBar, h, mul_one]
  module

theorem octBar_smul (c : ℂ) (u : OctVec) : octBar (c • u) = c • octBar u := by
  simp only [octBar, Pi.smul_apply, smul_eq_mul, smul_sub, smul_smul]
  congr 2
  ring

theorem octBar_zero : octBar 0 = 0 := by simp [octBar]

theorem octVecMul_zero_left (v : OctVec) : octVecMul 0 v = 0 :=
  by
    change octVecBilin 0 v = 0
    rw [map_zero]
    rfl

theorem octVecMul_zero_right (v : OctVec) : octVecMul v 0 = 0 :=
  (octVecBilin v).map_zero

theorem exists_move_real_left_spinor (u : Fin 8 → ℝ) (hu : u ⬝ᵥ u = 1) :
    ∃ U : SpinSpace ≃ₗᵢ[ℂ] SpinSpace, (∀ w, spinEnergy (U w) = spinEnergy w) ∧
      U (WithLp.toLp 2 (Sum.elim (vecOfReal u) 0)) = spinCoordinates xStar := by
  let unitOct : Fin 8 → ℝ := Pi.single 0 1
  have hunit : unitOct ⬝ᵥ unitOct = 1 := by simp [unitOct]
  have hunitC : vecOfReal unitOct = octVecOne := by
    funext j
    by_cases hj : j = 0 <;> simp [unitOct, vecOfReal, octVecOne, hj]
  have huC : vecOfReal u ⬝ᵥ vecOfReal u = 1 := by simp [vecOfReal_dot, hu]
  have hneg : ‖(-1 : ℂ)‖ = 1 := by norm_num
  refine ⟨(spinMatrixEquiv (realOctNormal_unit hu)).trans
    ((spinMatrixEquiv (realOctNormal_unit hunit)).trans (spinPhase (-1) hneg)), ?_, ?_⟩
  · intro t
    simp only [LinearIsometryEquiv.trans_apply, spinMatrixEquiv_energy, spinPhase_energy]
  · simp only [LinearIsometryEquiv.trans_apply]
    rw [spinMatrixEquiv_oct_apply hu]
    simp only [octBar_zero, octVecMul_zero_right, smul_zero, octVecMul_bar_self, huC, one_smul]
    rw [spinMatrixEquiv_oct_apply hunit]
    simp only [octBar_zero, octVecMul_zero_left, smul_zero, hunitC, octBar_smul, octBar_one,
      octVecMul_smul_right, octVecMul_one_left, smul_smul, Complex.I_mul_I, spinPhase_apply,
      spinCoordinates_xStar]
    ext (j | j) <;> simp

/-- On every unit vector the square test `Π₁₀` has detection probability at most `1/8`. The states
attaining it can be carried to `x⋆` by a unitary preserving the detection probability of `Π₁₀` on
all states. -/
theorem square_maximum_transport (a : Space 4 2) (ha : ‖a‖ = 1) :
    detectionProbability Pi10 a ≤ 1 / 8 ∧
      (detectionProbability Pi10 a = 1 / 8 ↔
        ∃ U : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2,
          (∀ x, detectionProbability Pi10 (U x) = detectionProbability Pi10 x) ∧ U a = xStar) := by
  refine ⟨square_detectionProbability_le a ha, ?_, ?_⟩
  · intro hmax
    let z := spinCoordinates a
    have hz : spinEnergy z = 2 := by
      change spinEnergy (spinCoordinates a) = _
      rw [spinEnergy, spinQuadratic_norm_sq, hmax]
      norm_num
    obtain ⟨U, hU, hRe, hIm⟩ := exists_align_normal_pair z hz
    have hUz : ‖U z‖ = 1 := by rw [U.norm_map]; exact (spinCoordinates.norm_map a).trans ha
    obtain ⟨u, hu, hbody⟩ := spinCoordinates_of_aligned_normal (U z) hUz hRe hIm
    obtain ⟨V, hV, htarget⟩ := exists_move_real_left_spinor u hu
    let Z := U.trans V
    have hZ (x : SpinSpace) : spinEnergy (Z x) = spinEnergy x := (hV (U x)).trans (hU x)
    have hZa : Z z = spinCoordinates xStar := by
      change V (U z) = _
      rw [hbody, htarget]
    let W := (spinCoordinates.trans Z).trans spinCoordinates.symm
    have hW (x : Space 4 2) : spinCoordinates (W x) = Z (spinCoordinates x) := by simp [W]
    refine ⟨W, fun x => ?_, spinCoordinates.injective ((hW a).trans hZa)⟩
    have he := hZ (spinCoordinates x)
    rw [← hW, spinEnergy, spinEnergy, spinQuadratic_norm_sq, spinQuadratic_norm_sq] at he
    linarith
  · rintro ⟨U, hU, hUa⟩
    rw [← hU a, hUa]
    exact detectionProbability_Pi10_xStar

end QuantumLoops.Spin
