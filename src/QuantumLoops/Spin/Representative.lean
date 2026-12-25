/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Spin.Maximum
public import QuantumLoops.SquarePhase.Reflection

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate Matrix InnerProductSpace
open Matrix
open Challenge.EntangledLoops QuantumLoops.Square QuantumLoops.Core

namespace QuantumLoops.Spin

private theorem split_complex_vec {ι : Type*} (z : ι → ℂ) :
    vecOfReal (vecRe z) + Complex.I • vecOfReal (vecIm z) = z := by
  funext j
  change ((z j).re : ℂ) + Complex.I * (z j).im = z j
  rw [mul_comm]
  exact Complex.re_add_im _

private theorem im_eq_zero_of_conj {z : ℂ} (h : conj z = z) : z.im = 0 := by
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  linarith

private theorem cast_re_of_conj {ι : Type*} {z : ι → ℂ} (h : ∀ i, conj (z i) = z i) :
    vecOfReal (vecRe z) = z := by
  funext j
  apply Complex.ext
  · simp [vecOfReal, vecRe]
  · simp [vecOfReal, vecRe, im_eq_zero_of_conj (h j)]

private theorem vecRe_zero {ι : Type*} : vecRe (0 : ι → ℂ) = 0 := by
  funext i
  simp [vecRe]

private theorem vecIm_zero {ι : Type*} : vecIm (0 : ι → ℂ) = 0 := by
  funext i
  simp [vecIm]

private theorem vecOfReal_zero {ι : Type*} : vecOfReal (0 : ι → ℝ) = 0 := by
  funext i
  simp [vecOfReal]

private theorem octVec_ofReal_mul_real (x y : Fin 8 → ℝ) (j : Fin 8) :
    conj (octVecMul (vecOfReal x) (vecOfReal y) j) = octVecMul (vecOfReal x) (vecOfReal y) j :=
  octVecMul_conj_eq (by simp [vecOfReal]) (by simp [vecOfReal]) j

private theorem octBar_add (u v : OctVec) : octBar (u + v) = octBar u + octBar v := by
  simp only [octBar, Pi.add_apply, mul_add, add_smul]
  abel

private theorem octBar_octBar (u : OctVec) : octBar (octBar u) = u := by
  unfold octBar
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, show octVecOne 0 = 1 from
    Pi.single_eq_same 0 1, mul_one]
  have hc : 2 * (2 * u 0 - u 0) = 2 * u 0 := by ring
  rw [hc]
  abel

private theorem spinQuadratic_aligned (z : SpinSpace) (r : ℝ)
    (hre : vecRe (spinQuadratic z) = r • axis0)
    (him : vecIm (spinQuadratic z) = r • axis1) :
    let u := (z : SpinIndex → ℂ) ∘ Sum.inl
    let v := (z : SpinIndex → ℂ) ∘ Sum.inr
    u ⬝ᵥ u = (r : ℂ) ∧ v ⬝ᵥ v = 0 ∧ octVecMul u v = 0 := by
  let u := (z : SpinIndex → ℂ) ∘ Sum.inl
  let v := (z : SpinIndex → ℂ) ∘ Sum.inr
  have h0 : spinQuadratic z normal0 = (r : ℂ) := by
    apply Complex.ext
    · simpa [vecRe, axis0] using congrFun hre normal0
    · simpa [vecIm, axis1, normal0, normal1] using congrFun him normal0
  have h1 : spinQuadratic z normal1 = Complex.I * r := by
    apply Complex.ext
    · simpa [vecRe, axis0, normal0, normal1, Complex.mul_re] using congrFun hre normal1
    · simpa [vecIm, axis1, Complex.mul_im] using congrFun him normal1
  change u ⬝ᵥ u + v ⬝ᵥ v = (r : ℂ) at h0
  change Complex.I * (u ⬝ᵥ u - v ⬝ᵥ v) = Complex.I * r at h1
  have hd := mul_left_cancel₀ Complex.I_ne_zero h1
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (h0 + hd) / 2
  · linear_combination (h0 - hd) / 2
  · funext j
    let k : NormalIndex := Sum.inr (Sum.inr j)
    have hk : spinQuadratic z k = 0 := by
      apply Complex.ext
      · simpa [vecRe, axis0, k, normal0] using congrFun hre k
      · simpa [vecIm, axis1, k, normal1] using congrFun him k
    change (2 * Complex.I) * (octVecMul u v j) = 0 at hk
    exact (mul_eq_zero.mp hk).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)

private theorem spinMatrixEquiv_lower {n : NormalReal} (hn : n ⬝ᵥ n = 1) (z : SpinSpace) :
    (spinMatrixEquiv hn z : SpinIndex → ℂ) ∘ Sum.inr =
      Complex.I • octVecMul (octBar ((z : SpinIndex → ℂ) ∘ Sum.inl)) (normalOct (vecOfReal n)) +
        ((vecOfReal n) normal0 - Complex.I * (vecOfReal n) normal1) •
          ((z : SpinIndex → ℂ) ∘ Sum.inr) := by
  rw [spinMatrixEquiv_apply, spinMatrix, Matrix.fromBlocks_mulVec]
  change (Complex.I • (octCoefficient (normalOct (vecOfReal n)))ᵀ) *ᵥ
      ((z : SpinIndex → ℂ) ∘ Sum.inl) +
    (((vecOfReal n) normal0 - Complex.I * (vecOfReal n) normal1) •
        (1 : Matrix (Fin 8) (Fin 8) ℂ)) *ᵥ ((z : SpinIndex → ℂ) ∘ Sum.inr) = _
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    octCoefficient_transpose_mulVec]

private theorem pure_octVec_real_parts (u v : OctVec) (huv : octVecMul u v = 0) :
    octVecMul (vecOfReal (vecRe u)) (vecOfReal (vecRe v)) =
      octVecMul (vecOfReal (vecIm u)) (vecOfReal (vecIm v)) := by
  let x := vecOfReal (vecRe u)
  let y := vecOfReal (vecIm u)
  let h := vecOfReal (vecRe v)
  let k := vecOfReal (vecIm v)
  have hz : octVecMul (x + Complex.I • y) (h + Complex.I • k) = 0 := by
    rw [show x + Complex.I • y = u from split_complex_vec u,
      show h + Complex.I • k = v from split_complex_vec v, huv]
  simp only [octVecMul_add_left, octVecMul_add_right, octVecMul_smul_left,
    octVecMul_smul_right] at hz
  have him₀ (a b : Fin 8 → ℝ) (j) : (octVecMul (vecOfReal a) (vecOfReal b) j).im = 0 :=
    im_eq_zero_of_conj (octVec_ofReal_mul_real a b j)
  have hreal : vecRe (octVecMul x h) = vecRe (octVecMul y k) := by
    funext j
    have he := congrArg (fun t : OctVec => (t j).re) hz
    simp only [x, y, h, k, Pi.add_apply, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, him₀, sub_zero, add_zero, zero_add,
      Complex.zero_re] at he
    change (octVecMul (vecOfReal (vecRe u)) (vecOfReal (vecRe v)) j).re =
      (octVecMul (vecOfReal (vecIm u)) (vecOfReal (vecIm v)) j).re
    linarith
  rw [← cast_re_of_conj (octVec_ofReal_mul_real (vecRe u) (vecRe v)),
    ← cast_re_of_conj (octVec_ofReal_mul_real (vecIm u) (vecIm v)), hreal]

private theorem pure_second_zero (z : SpinSpace)
    (hu : ((z : SpinIndex → ℂ) ∘ Sum.inl) ⬝ᵥ ((z : SpinIndex → ℂ) ∘ Sum.inl) = 0)
    (huv : octVecMul ((z : SpinIndex → ℂ) ∘ Sum.inl) ((z : SpinIndex → ℂ) ∘ Sum.inr) = 0) :
    ∃ U : SpinSpace ≃ₗᵢ[ℂ] SpinSpace, (∀ s, spinEnergy (U s) = spinEnergy s) ∧
      ((U z : SpinIndex → ℂ) ∘ Sum.inr) = 0 := by
  let u := (z : SpinIndex → ℂ) ∘ Sum.inl
  let v := (z : SpinIndex → ℂ) ∘ Sum.inr
  by_cases hu0 : u = 0
  · let n : NormalReal := realOctNormal (Pi.single 0 1)
    have hn : n ⬝ᵥ n = 1 := realOctNormal_unit (by simp)
    refine ⟨spinMatrixEquiv hn, spinMatrixEquiv_energy hn, ?_⟩
    rw [spinMatrixEquiv_lower, show ((z : SpinIndex → ℂ) ∘ Sum.inl) = u from rfl,
      hu0, octBar_zero, octVecMul_zero_left, smul_zero,
      show (vecOfReal n) normal0 = 0 from rfl, show (vecOfReal n) normal1 = 0 from rfl]
    simp
  · let x := vecOfReal (vecRe u)
    let y := vecOfReal (vecIm u)
    let h := vecOfReal (vecRe v)
    let k := vecOfReal (vecIm v)
    let δ := vecRe u ⬝ᵥ vecRe u
    have hδ₀ : 0 < δ := by
      refine lt_of_le_of_ne (dot_self_nonneg _) ?_
      intro hδ
      have hx0 : vecRe u = 0 := dotProduct_self_eq_zero.mp hδ.symm
      have hy0 : vecIm u = 0 := dotProduct_self_eq_zero.mp
        ((complex_vec_null u hu).1.symm.trans hδ.symm)
      apply hu0
      rw [← split_complex_vec u, hx0, hy0]
      rw [vecOfReal_zero, smul_zero, add_zero]
    have hxδ : x ⬝ᵥ x = (δ : ℂ) := vecOfReal_dot _ _
    have hyδ : y ⬝ᵥ y = (δ : ℂ) := by
      rw [show y = vecOfReal (vecIm u) from rfl, vecOfReal_dot, ← (complex_vec_null u hu).1]
    let b := octVecMul x h
    have hb : b = octVecMul y k := pure_octVec_real_parts u v huv
    have hbC : vecOfReal (vecRe b) = b := cast_re_of_conj (octVec_ofReal_mul_real _ _)
    have hadj : octVecMul (octBar u) b = (δ : ℂ) • v := by
      conv_lhs => rw [← split_complex_vec u]
      change octVecMul (octBar (x + Complex.I • y)) b = _
      rw [octBar_add, octBar_smul, octVecMul_add_left, octVecMul_smul_left,
        show octVecMul (octBar x) b = (δ : ℂ) • h by
          rw [show b = octVecMul x h from rfl, octVecMul_bar_cancel_left, hxδ],
        show octVecMul (octBar y) b = (δ : ℂ) • k by
          rw [hb, octVecMul_bar_cancel_left, hyδ]]
      conv_rhs => rw [← split_complex_vec v]
      rw [smul_add, smul_comm Complex.I (δ : ℂ)]
    let m : NormalReal := Sum.elim 0 (Sum.elim (fun _ => δ) (vecRe b))
    have hm0 : m ≠ 0 := by
      intro hm
      exact hδ₀.ne' (congrFun hm normal1)
    let r := Real.sqrt (m ⬝ᵥ m)
    have hr : r ≠ 0 := (Real.sqrt_pos.2
      (lt_of_le_of_ne (dot_self_nonneg m) (Ne.symm (mt dotProduct_self_eq_zero.mp hm0)))).ne'
    have hrr : r * r = m ⬝ᵥ m := Real.mul_self_sqrt (dot_self_nonneg m)
    let n : NormalReal := r⁻¹ • m
    have hn : n ⬝ᵥ n = 1 := by
      change (r⁻¹ • m) ⬝ᵥ (r⁻¹ • m) = 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrr]
      field_simp
    refine ⟨spinMatrixEquiv hn, spinMatrixEquiv_energy hn, ?_⟩
    rw [spinMatrixEquiv_lower, show (vecOfReal n) normal0 = 0 by simp [vecOfReal, n, m, normal0],
      show (vecOfReal n) normal1 = ((r⁻¹ : ℝ) : ℂ) * δ by simp [vecOfReal, n, m, normal1],
      show normalOct (vecOfReal n) = ((r⁻¹ : ℝ) : ℂ) • b by
        funext j
        change (((r⁻¹ * (vecRe b j)) : ℝ) : ℂ) = _
        rw [Complex.ofReal_mul]
        exact congrArg (((r⁻¹ : ℝ) : ℂ) * ·) (congrFun hbC j)]
    change Complex.I • octVecMul (octBar u) (((r⁻¹ : ℝ) : ℂ) • b) +
      (0 - Complex.I * (((r⁻¹ : ℝ) : ℂ) * δ)) • v = 0
    rw [octVecMul_smul_right, hadj, smul_smul, smul_smul, ← add_smul]
    rw [show Complex.I * ((r⁻¹ : ℝ) : ℂ) * δ +
      (0 - Complex.I * (((r⁻¹ : ℝ) : ℂ) * δ)) = 0 by ring, zero_smul]

theorem exists_reduce_second_octonion (z : SpinSpace) :
    ∃ U : SpinSpace ≃ₗᵢ[ℂ] SpinSpace, (∀ s, spinEnergy (U s) = spinEnergy s) ∧
      ((U z : SpinIndex → ℂ) ∘ Sum.inr) = 0 ∧
      ∃ r : ℝ, 0 ≤ r ∧ ((U z : SpinIndex → ℂ) ∘ Sum.inl) ⬝ᵥ
        ((U z : SpinIndex → ℂ) ∘ Sum.inl) = (r : ℂ) := by
  by_cases hz : 0 < spinEnergy z
  · obtain ⟨U, hU, hre, him⟩ := exists_align_normal_pair_of_pos z hz
    let r := Real.sqrt (spinEnergy z / 2)
    have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
    obtain ⟨hu, _, huv⟩ := spinQuadratic_aligned (U z) r hre him
    have hv : ((U z : SpinIndex → ℂ) ∘ Sum.inr) = 0 := by
      have hc := octVecMul_bar_cancel_left ((U z : SpinIndex → ℂ) ∘ Sum.inl)
        ((U z : SpinIndex → ℂ) ∘ Sum.inr)
      rw [huv, octVecMul_zero_right, hu] at hc
      exact (smul_eq_zero.mp hc.symm).resolve_left (by exact_mod_cast hr.ne')
    exact ⟨U, hU, hv, r, hr.le, hu⟩
  · have hq : spinQuadratic z = 0 := by
      have hsq : spinEnergy z = 0 := le_antisymm (le_of_not_gt hz) (sq_nonneg _)
      have ht : (WithLp.toLp 2 (spinQuadratic z) : NormalSpace) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      exact congrArg (WithLp.equiv 2 (NormalIndex → ℂ)) ht
    have hp := spinQuadratic_aligned z 0 (by simp [hq, vecRe_zero]) (by simp [hq, vecIm_zero])
    obtain ⟨U, hU, hv⟩ := pure_second_zero z hp.1 hp.2.2
    have hq' : spinQuadratic (U z) = 0 := by
      have ht : spinEnergy (U z) = 0 := by rw [hU, spinEnergy, hq]; simp
      exact congrArg (WithLp.equiv 2 (NormalIndex → ℂ))
        (norm_eq_zero.mp (sq_eq_zero_iff.mp ht) :
          (WithLp.toLp 2 (spinQuadratic (U z)) : NormalSpace) = 0)
    exact ⟨U, hU, hv, 0, le_rfl,
      (spinQuadratic_aligned (U z) 0 (by simp [hq', vecRe_zero]) (by simp [hq', vecIm_zero])).1⟩

private theorem exists_left_multiplication (h : Fin 8 → ℝ) (hh : h ⬝ᵥ h = 1) :
    ∃ U : SpinSpace ≃ₗᵢ[ℂ] SpinSpace, (∀ s, spinEnergy (U s) = spinEnergy s) ∧
      ∀ u : OctVec, U (WithLp.toLp 2 (Sum.elim u 0)) =
        WithLp.toLp 2 (Sum.elim (octVecMul (vecOfReal h) u) 0) := by
  let unitOct : Fin 8 → ℝ := Pi.single 0 1
  have hunit : unitOct ⬝ᵥ unitOct = 1 := by simp [unitOct]
  have hunitC : vecOfReal unitOct = octVecOne := by
    funext j
    by_cases hj : j = 0 <;> simp [unitOct, vecOfReal, octVecOne, hj]
  have hneg : ‖(-1 : ℂ)‖ = 1 := by norm_num
  refine ⟨(spinMatrixEquiv (realOctNormal_unit hunit)).trans
    ((spinMatrixEquiv (realOctNormal_unit hh)).trans (spinPhase (-1) hneg)), ?_, ?_⟩
  · intro t
    simp only [LinearIsometryEquiv.trans_apply, spinMatrixEquiv_energy, spinPhase_energy]
  · intro u
    simp only [LinearIsometryEquiv.trans_apply]
    rw [spinMatrixEquiv_oct_apply hunit]
    simp only [octBar_zero, octVecMul_zero_right, smul_zero, hunitC, octVecMul_one_right]
    rw [spinMatrixEquiv_oct_apply hh]
    simp only [octBar_zero, octVecMul_zero_left, smul_zero, octBar_smul, octBar_octBar,
      octVecMul_smul_right, smul_smul, Complex.I_mul_I, spinPhase_apply]
    ext (j | j) <;> simp

private theorem spinSpace_eq_of_lower_zero (z : SpinSpace)
    (h : (z : SpinIndex → ℂ) ∘ Sum.inr = 0) :
    z = WithLp.toLp 2 (Sum.elim ((z : SpinIndex → ℂ) ∘ Sum.inl) 0) := by
  ext (j | j)
  · rfl
  · exact congrFun h j

private theorem angle_of_lengths {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hsq : α ^ 2 + β ^ 2 = 1) (horder : β ^ 2 ≤ α ^ 2) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / 4 ∧ Real.cos θ = α ∧ Real.sin θ = β := by
  have ha1 : α ≤ 1 := by nlinarith [sq_nonneg β]
  refine ⟨Real.arccos α, Real.arccos_nonneg _, ?_, Real.cos_arccos (by linarith) ha1, ?_⟩
  · have hleft : Real.sqrt 2 / 2 ≤ α := by
      apply (sq_le_sq₀ (by positivity) ha).mp
      have hr : (Real.sqrt 2 / 2) ^ 2 = (1 : ℝ) / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hr]
      linarith
    rw [← Real.cos_pi_div_four] at hleft
    exact (Real.arccos_le_arccos hleft).trans_eq
      (Real.arccos_cos (by positivity) (by linarith [Real.pi_pos]))
  · apply (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi
      (Real.arccos_nonneg _) (Real.arccos_le_pi _)) hb).mp
    have hs := Real.sin_sq_add_cos_sq (Real.arccos α)
    rw [Real.cos_arccos (by linarith) ha1] at hs
    linarith

private theorem exists_real_octonion_representative (u : OctVec)
    (hu : ‖(WithLp.toLp 2 (Sum.elim u 0) : SpinSpace)‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) (hR : u ⬝ᵥ u = (r : ℂ)) :
    ∃ U : SpinSpace ≃ₗᵢ[ℂ] SpinSpace, (∀ s, spinEnergy (U s) = spinEnergy s) ∧
      ∃ θ : ℝ, ∃ w : Fin 8 → ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / 4 ∧ w 0 = 0 ∧ w ⬝ᵥ w = 1 ∧
        U (WithLp.toLp 2 (Sum.elim u 0)) =
          WithLp.toLp 2 (Sum.elim
            ((Real.cos θ : ℂ) • octVecOne + (Complex.I * Real.sin θ) • vecOfReal w) 0) := by
  let p := vecRe u
  let q := vecIm u
  let α := Real.sqrt (p ⬝ᵥ p)
  let β := Real.sqrt (q ⬝ᵥ q)
  have ha : 0 ≤ α := Real.sqrt_nonneg _
  have hb : 0 ≤ β := Real.sqrt_nonneg _
  have hasq : α ^ 2 = p ⬝ᵥ p := Real.sq_sqrt (dot_self_nonneg _)
  have hbsq : β ^ 2 = q ⬝ᵥ q := Real.sq_sqrt (dot_self_nonneg _)
  have hs : α ^ 2 + β ^ 2 = 1 := by
    have hs := congrArg (· ^ (2 : ℕ)) hu
    rw [complex_vec_norm_sq] at hs
    rw [hasq, hbsq]
    simpa [p, q, vecRe, vecIm, dotProduct, Fintype.sum_sum_type] using hs
  have hdiff : β ^ 2 ≤ α ^ 2 := by
    have h := congrArg Complex.re hR
    rw [complex_dot_self_re, Complex.ofReal_re] at h
    change p ⬝ᵥ p - q ⬝ᵥ q = r at h
    linarith
  have hpq : p ⬝ᵥ q = 0 := by
    have h := congrArg Complex.im hR
    rw [complex_dot_self_im, Complex.ofReal_im] at h
    change 2 * (p ⬝ᵥ q) = 0 at h
    linarith
  have ha0 : α ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs hdiff
    linarith
  let A : ℂ := (α : ℂ)
  have hA : A ≠ 0 := by
    change (α : ℂ) ≠ 0
    exact_mod_cast ha0
  let hC : OctVec := A⁻¹ • octBar (vecOfReal p)
  have hhC : ∀ j, conj (hC j) = hC j := by
    intro j
    simp [hC, A, octBar_real (show ∀ j, conj (vecOfReal p j) = vecOfReal p j from
      fun j => by simp [vecOfReal])]
  let h := vecRe hC
  have hcast : vecOfReal h = hC := cast_re_of_conj hhC
  have hsqC : vecOfReal p ⬝ᵥ vecOfReal p = A ^ 2 := by
    rw [vecOfReal_dot, ← hasq]
    change ((α ^ 2 : ℝ) : ℂ) = (α : ℂ) ^ 2
    norm_cast
  have hhCC : hC ⬝ᵥ hC = 1 := by
    change (A⁻¹ • octBar (vecOfReal p)) ⬝ᵥ (A⁻¹ • octBar (vecOfReal p)) = 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, octBar_dot, hsqC]
    field_simp
  have hh : h ⬝ᵥ h = 1 := by
    rw [← hcast, vecOfReal_dot] at hhCC
    exact_mod_cast hhCC
  obtain ⟨U, hU, hmul⟩ := exists_left_multiplication h hh
  have hfirst : octVecMul hC (vecOfReal p) = A • octVecOne := by
    rw [show hC = A⁻¹ • octBar (vecOfReal p) from rfl, octVecMul_smul_left,
      octVecMul_bar_self, hsqC, smul_smul]
    congr 1
    field_simp
  let y := octVecMul hC (vecOfReal q)
  have hyC : vecOfReal (vecRe y) = y :=
    cast_re_of_conj (octVecMul_conj_eq hhC (by simp [vecOfReal]))
  have hyorth : vecRe y 0 = 0 := by
    have h := octVec_mul_dot_left hC (vecOfReal p) (vecOfReal q)
    rw [hfirst, show octVecMul hC (vecOfReal q) = y from rfl, hhCC, vecOfReal_dot,
      hpq, Complex.ofReal_zero, mul_zero, smul_dotProduct, smul_eq_mul,
      show octVecOne ⬝ᵥ y = y 0 by simp [octVecOne]] at h
    exact congrArg Complex.re ((mul_eq_zero.mp h).resolve_left hA)
  have hyNorm : vecRe y ⬝ᵥ vecRe y = β ^ 2 := by
    have h := dotProduct_octVecMul hC (vecOfReal q)
    rw [show octVecMul hC (vecOfReal q) = y from rfl, hhCC, one_mul, ← hyC,
      vecOfReal_dot, vecOfReal_dot, ← hbsq] at h
    exact_mod_cast h
  have hw : ∃ w : Fin 8 → ℝ, w 0 = 0 ∧ w ⬝ᵥ w = 1 ∧ vecRe y = β • w := by
    by_cases hb0 : β = 0
    · refine ⟨Pi.single 1 1, by simp, by simp, ?_⟩
      rw [hb0, zero_smul]
      exact dotProduct_self_eq_zero.mp (by simpa [hb0] using hyNorm)
    · refine ⟨β⁻¹ • vecRe y, by simp [hyorth], ?_, ?_⟩
      · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hyNorm]
        field_simp
      · rw [smul_smul, mul_inv_cancel₀ hb0, one_smul]
  obtain ⟨w, hw0, hwunit, hwy⟩ := hw
  obtain ⟨θ, hθ₀, hθ₄, hcos, hsin⟩ := angle_of_lengths ha hb hs hdiff
  refine ⟨U, hU, θ, w, hθ₀, hθ₄, hw0, hwunit, ?_⟩
  rw [hmul, hcast, hcos, hsin]
  have hy : y = (β : ℂ) • vecOfReal w := by
    rw [← hyC, hwy]
    funext i
    exact Complex.ofReal_mul β (w i)
  have ho : octVecMul hC u = A • octVecOne + (Complex.I * β) • vecOfReal w := by
    conv_lhs => rw [← split_complex_vec u]
    change octVecMul hC (vecOfReal p + Complex.I • vecOfReal q) = _
    rw [octVecMul_add_right, octVecMul_smul_right, hfirst,
      show octVecMul hC (vecOfReal q) = y from rfl, hy, smul_smul]
  rw [ho]

/-- Every unit square input can be carried by a unitary preserving the detection probability of
`Π₁₀` to the half-spin representative with angle in the closed interval from zero to π/4. -/
theorem square_spinor_representative (a : Space 4 2) (ha : ‖a‖ = 1) :
    ∃ U : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2, (∀ x, detectionProbability Pi10 (U x) =
      detectionProbability Pi10 x) ∧
      ∃ θ : ℝ, ∃ w : OctC, 0 ≤ θ ∧ θ ≤ Real.pi / 4 ∧
        IsRealOct w ∧ w.1.trace = 0 ∧ octCNorm w = 1 ∧
        spinorU (U a) = ((Real.sqrt 2 : ℂ)⁻¹) •
          ((Real.cos θ : ℂ) • octCOne + (Complex.I * Real.sin θ) • w) ∧
        spinorV (U a) = 0 ∧ detectionProbability Pi10 a = Real.cos (2 * θ) ^ 2 / 8 := by
  let z := spinCoordinates a
  obtain ⟨U₁, hU₁, hv, r, hr, hu⟩ := exists_reduce_second_octonion z
  let u := (U₁ z : SpinIndex → ℂ) ∘ Sum.inl
  have hbody : U₁ z = WithLp.toLp 2 (Sum.elim u 0) :=
    spinSpace_eq_of_lower_zero (U₁ z) hv
  have hunit : ‖(WithLp.toLp 2 (Sum.elim u 0) : SpinSpace)‖ = 1 := by
    rw [← hbody, U₁.norm_map]
    exact (spinCoordinates.norm_map a).trans ha
  obtain ⟨U₂, hU₂, θ, w, hθ₀, hθ₄, hw₀, hwunit, huw⟩ :=
    exists_real_octonion_representative u hunit hr hu
  let V := U₁.trans U₂
  let U := (spinCoordinates.trans V).trans spinCoordinates.symm
  have hU (x : Space 4 2) : spinCoordinates (U x) = V (spinCoordinates x) := by simp [U]
  have hsymm (x : Space 4 2) : detectionProbability Pi10 (U x) =
      detectionProbability Pi10 x := by
    have h := (hU₂ (U₁ (spinCoordinates x))).trans (hU₁ (spinCoordinates x))
    change spinEnergy (V (spinCoordinates x)) = spinEnergy (spinCoordinates x) at h
    rw [← hU, spinEnergy, spinEnergy, spinQuadratic_norm_sq, spinQuadratic_norm_sq] at h
    linarith
  let wOct := octFromVec (vecOfReal w)
  have hrw : IsRealOct wOct := octFromVec_isReal (by simp [vecOfReal])
  have htr : wOct.1.trace = 0 := by
    simp [wOct, octFromVec, quaternionMatrix, Matrix.trace_fin_two, vecOfReal, hw₀]
  have hnw : octCNorm wOct = 1 := by
    rw [show wOct = octFromVec (vecOfReal w) from rfl, octCNorm_octFromVec,
      vecOfReal_dot, hwunit, Complex.ofReal_one]
  have hzrep : spinCoordinates (U a) = WithLp.toLp 2 (Sum.elim
      ((Real.cos θ : ℂ) • octVecOne + (Complex.I * Real.sin θ) • vecOfReal w) 0) := by
    rw [hU]
    change U₂ (U₁ z) = _
    rw [hbody, huw]
  have hcu : sqrtTwoC • octToVec (spinorU (U a)) =
      (Real.cos θ : ℂ) • octVecOne + (Complex.I * Real.sin θ) • vecOfReal w := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, ← spinCoordinates_inl, hzrep]
    rfl
  have hcv : sqrtTwoC • octToVec (spinorV (U a)) = 0 := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, ← spinCoordinates_inr, hzrep]
    rfl
  have hus : spinorU (U a) = ((Real.sqrt 2 : ℂ)⁻¹) •
      ((Real.cos θ : ℂ) • octCOne + (Complex.I * Real.sin θ) • wOct) := by
    apply octVecLinear.injective
    rw [map_smul, map_add, map_smul, map_smul, ← octFromVec_octVecOne]
    change octToVec (spinorU (U a)) = sqrtTwoC⁻¹ •
      ((Real.cos θ : ℂ) • octToVec (octFromVec octVecOne) +
        (Complex.I * Real.sin θ) • octToVec (octFromVec (vecOfReal w)))
    rw [octToVec_octFromVec, octToVec_octFromVec, ← hcu, smul_smul,
      inv_mul_cancel₀ sqrtTwoC_ne_zero, one_smul]
  have hvs : spinorV (U a) = 0 := by
    apply octVecLinear.injective
    rw [map_zero]
    exact (smul_eq_zero.mp hcv).resolve_left sqrtTwoC_ne_zero
  refine ⟨U, hsymm, θ, wOct, hθ₀, hθ₄, hrw, htr, hnw, hus, hvs, ?_⟩
  rw [← hsymm a]
  exact detectionProbability_Pi10_of_spinor θ wOct htr hnw (U a) hus hvs

/-- The reference state of the square with all four site frames equal to the identity. -/
def identityClosedSquare : Space 4 2 := refState (fun _ : Fin 4 => (1 : Matrix.specialUnitaryGroup (Fin 2) ℂ))

theorem identityClosedSquare_blocks :
    identityClosedSquare = ofBlocks (fun _ => loopScale • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  simp [identityClosedSquare, Square.refState_eq, linkSU]

theorem identityClosedSquare_norm : ‖identityClosedSquare‖ = 1 :=
  norm_refState (by decide) (by decide) _

theorem identityClosedSquare_detection : detectionProbability Pi10 identityClosedSquare = 0 := by
  unfold identityClosedSquare detectionProbability
  rw [isUnambiguous_Pi10.2, inner_zero_right, Complex.zero_re]

/-- For a reference state of the square the overlap with the unit maximizer `x⋆` is determined by
the trace of its first link. -/
theorem refState_xStar_overlap (g : Frames 4 2) :
    ‖⟪xStar, refState g⟫_ℂ‖ ^ 2 =
      ‖(linkSU g 0 : Matrix (Fin 2) (Fin 2) ℂ).trace‖ ^ 2 / 16 := by
  rw [inner_xStar, Square.refState_eq, Core.block_ofBlocks]
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_add, ← Matrix.trace_fin_two,
    norm_mul, mul_pow]
  have h₂ : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = 1 / 2 := by
    change ‖sqrtTwoC⁻¹‖ ^ 2 = _
    rw [norm_inv, inv_pow, sqrtTwoC_norm_sq]
    norm_num
  have h₈ : ‖loopScale‖ ^ 2 = 1 / 8 := by
    rw [pow_two, ← norm_mul, loopScale_mul_self]
    norm_num
  rw [h₂, h₈]
  ring

theorem identityClosedSquare_overlap : Complex.normSq (⟪xStar, identityClosedSquare⟫_ℂ) = 1 / 4 := by
  rw [← Complex.sq_norm, identityClosedSquare, refState_xStar_overlap]
  simp [linkSU]
  norm_num

private theorem first_link_reflection_coefficient (c : Space 4 2) :
    (2 * ⟪xStar, c⟫_ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) = (block c 0).trace := by
  rw [inner_xStar, Matrix.trace_fin_two]
  change (2 * (sqrtTwoC⁻¹ * (block c 0 0 0 + block c 0 1 1))) * sqrtTwoC⁻¹ = _
  field_simp [sqrtTwoC_ne_zero]
  linear_combination -(block c 0 0 0 + block c 0 1 1) * sqrtTwoC_mul

/-- When the first link is a scalar matrix, the reflection along `x⋆` is the reversal of that
link. -/
theorem refState_reflect_eq_reversal_of_scalar (g : Frames 4 2) (scalar : ℂ)
    (hscalar : (linkSU g 0 : Matrix (Fin 2) (Fin 2) ℂ) =
      scalar • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    refState g - (2 * ⟪xStar, refState g⟫_ℂ) • xStar = revState 0 g := by
  have hc := first_link_reflection_coefficient (refState g)
  apply Core.ext_block
  intro j
  rw [Core.block_sub, Core.block_smul]
  by_cases hj : j = 0
  · subst j
    have hs : block xStar 0 = ((Real.sqrt 2 : ℂ)⁻¹) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    rw [hs, smul_smul, hc, Square.refState_eq, Square.revState_eq]
    simp [Core.block_ofBlocks, hscalar, smul_smul, Matrix.trace_smul, ← sub_smul]
    rw [show loopScale * scalar - loopScale * scalar * 2 = -(loopScale * scalar) by ring, neg_smul]
  · have hs : block xStar j = 0 := by
      fin_cases j <;> simp_all [xStar, Core.block_ofBlocks]
    rw [hs, smul_zero, sub_zero, Square.refState_eq, Square.revState_eq]
    simp [Core.block_ofBlocks, hj]

theorem refState_reflect_eq_reversal_of_first_link_identity (g : Frames 4 2)
    (hg : (linkSU g 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1) :
    refState g - (2 * ⟪xStar, refState g⟫_ℂ) • xStar = revState 0 g :=
  refState_reflect_eq_reversal_of_scalar g 1 (by simpa using hg)

theorem refState_reflect_eq_reversal_of_first_link_neg_identity (g : Frames 4 2)
    (hg : (linkSU g 0 : Matrix (Fin 2) (Fin 2) ℂ) = -1) :
    refState g - (2 * ⟪xStar, refState g⟫_ℂ) • xStar = revState 0 g :=
  refState_reflect_eq_reversal_of_scalar g (-1) (by simpa using hg)

/-- Every reference state of the square with first link equal to the identity attains the reflection
bound. -/
theorem refState_reflect_detection_of_first_link_identity (g : Frames 4 2)
    (hg : (linkSU g 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1) :
    detectionProbability Pi10 (refState g - (2 * ⟪xStar, refState g⟫_ℂ) • xStar) =
      1 / 8 := by
  rw [refState_reflect_eq_reversal_of_first_link_identity g hg]
  exact detectionProbability_revState_of_le Pi8_le_Pi10 Pi10_le_Pi11 0 g

/-- These reference states belong to the octonionic equality family. -/
theorem refState_reflectionEquality_of_first_link_identity (g : Frames 4 2)
    (hg : (linkSU g 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1) :
    SquarePhase.firstLinkOverlap (refState g) = 1 / 4 ∧
      SquarePhase.ReflectionEquality (refState g) :=
  (SquarePhase.reflectionAtXStar_eq_iff (refState g)
    (norm_refState (by decide) (by decide) g) (isUnambiguous_Pi10.2 g)).mp
      (refState_reflect_detection_of_first_link_identity g hg)

theorem identityClosedSquare_reflect_detection :
    detectionProbability Pi10 (identityClosedSquare -
      (2 * ⟪xStar, identityClosedSquare⟫_ℂ) • xStar) = 1 / 8 := by
  unfold identityClosedSquare
  apply refState_reflect_detection_of_first_link_identity
  simp [linkSU]

end QuantumLoops.Spin
