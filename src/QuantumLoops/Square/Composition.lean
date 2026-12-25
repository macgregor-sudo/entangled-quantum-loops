/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Square.Spinors

/-!
# The complexified octonions as a composition algebra and their real form

On `𝕆_ℂ = M₂(ℂ) ⊕ M₂(ℂ)` with the Cayley–Dickson product
`(a, b)(c, d) = (ac − adj d · b, da + b · adj c)` and norm `ν(a, b) = det a + det b`, the pair `(I, 0)`
is a two-sided identity, `ν` is nondegenerate and multiplicative, so `𝕆_ℂ` is an eight-dimensional
composition algebra. Its real form consists of the pairs of real quaternions,
`ℍ = ℝ · SU(2) ⊂ M₂(ℂ)`; on `ℍ` the adjugate is the quaternion conjugate `a ↦ a†`, and on the real
form `ν` is half the squared Frobenius norm.

## Main results

* `octCMul_one_left`, `octCMul_one_right`: `(I, 0)` is the identity.
* `octCPolar_nondegenerate`: the polar form of `ν` is nondegenerate.
* `octC_composition`: identity element, nondegeneracy and multiplicativity together.
* `isRealQuat_iff_exists_smul_specialUnitary`: `ℍ = ℝ · SU(2)`, with `ℍ` described by entries as the
  matrices `[[α, β], [−β̄, ᾱ]]` (`IsRealQuat`).
* `adjugate_eq_star_of_isRealQuat`: on `ℍ` the adjugate is the conjugate transpose, the quaternion
  conjugate.
* `IsRealOct.octCMul`, `isRealOct_one`, `IsRealOct.add`, `IsRealOct.smul_real`: the pairs of real
  quaternions form a real subalgebra containing the identity.
* `octCNorm_eq_half_frob_of_isRealOct`: `ν = ½ (|a|² + |b|²)` on the real form.
* `exists_unique_isRealQuat_add_I_smul`: `M₂(ℂ) = ℍ ⊕ i ℍ`, so the pairs of real quaternions are a
  real form of `𝕆_ℂ`.

The paper extends multiplicativity from real to complexified octonions by polynomiality.
The identity `octCNorm_mul` follows by expanding the doubling formula.

## References

* T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups* (2000),
  Ch. 1: the Cayley–Dickson doubling and composition algebras.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Square

/-! ## The identity and the polar form -/

/-- The identity `(I, 0)` of `𝕆_ℂ`. -/
def octCOne : OctC := (1, 0)

/-- `(I, 0) s = s`. -/
theorem octCMul_one_left (s : OctC) : octCMul octCOne s = s := by
  obtain ⟨a, b⟩ := s
  simp [octCMul, octCOne]

/-- `s (I, 0) = s`. -/
theorem octCMul_one_right (s : OctC) : octCMul s octCOne = s := by
  obtain ⟨a, b⟩ := s
  simp [octCMul, octCOne]

/-- The polar form `ν(s + t) − ν(s) − ν(t)` of the norm. -/
def octCPolar (s t : OctC) : ℂ := octCNorm (s + t) - octCNorm s - octCNorm t

/-- The norm `ν` is nondegenerate: a vector orthogonal to everything for its polar form is zero. -/
theorem octCPolar_nondegenerate (s : OctC) (h : ∀ t, octCPolar s t = 0) : s = 0 := by
  obtain ⟨a, b⟩ := s
  -- test against the sixteen pairs with one matrix unit in one slot
  have e1 : ∀ i j : Fin 2, octCPolar (a, b) (Matrix.single i j 1, 0) = 0 := fun i j => h _
  have e2 : ∀ i j : Fin 2, octCPolar (a, b) (0, Matrix.single i j 1) = 0 := fun i j => h _
  simp only [octCPolar, octCNorm, Prod.mk_add_mk, add_zero, Matrix.det_fin_two, Matrix.add_apply,
    Matrix.single_apply, Matrix.zero_apply] at e1 e2
  have a00 := e1 1 1
  have a01 := e1 1 0
  have a10 := e1 0 1
  have a11 := e1 0 0
  have b00 := e2 1 1
  have b01 := e2 1 0
  have b10 := e2 0 1
  have b11 := e2 0 0
  simp at a00 a01 a10 a11 b00 b01 b10 b11
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;>
    first
    | linear_combination a00 | linear_combination a01 | linear_combination a10
    | linear_combination a11 | linear_combination b00 | linear_combination b01
    | linear_combination b10 | linear_combination b11
    | linear_combination -a00 | linear_combination -a01 | linear_combination -a10
    | linear_combination -a11 | linear_combination -b00 | linear_combination -b01
    | linear_combination -b10

/-- The algebra of complexified octonions has identity `(I, 0)` and nondegenerate multiplicative
norm `ν`. -/
theorem octC_composition :
    (∀ s, octCMul octCOne s = s ∧ octCMul s octCOne = s) ∧
      (∀ s, (∀ t, octCPolar s t = 0) → s = 0) ∧
      ∀ s t, octCNorm (octCMul s t) = octCNorm s * octCNorm t :=
  ⟨fun s => ⟨octCMul_one_left s, octCMul_one_right s⟩, octCPolar_nondegenerate, octCNorm_mul⟩

/-! ## Real quaternions inside `M₂(ℂ)` -/

/-- A real quaternion in `M₂(ℂ)`: a matrix `[[α, β], [−β̄, ᾱ]]`. -/
def IsRealQuat (a : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  a 1 1 = conj (a 0 0) ∧ a 1 0 = -conj (a 0 1)

/-- A special unitary `2 × 2` matrix has adjugate equal to its conjugate transpose. -/
theorem adjugate_eq_star_of_mem_specialUnitaryGroup {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : U.adjugate = star U := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hU
  obtain ⟨hu, hdet⟩ := hU
  have h1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hu
  calc U.adjugate = U.adjugate * (U * star U) := by rw [h1, mul_one]
    _ = (U.adjugate * U) * star U := by rw [mul_assoc]
    _ = star U := by rw [Matrix.adjugate_mul, hdet, one_smul, one_mul]

/-- The defining equations of `ℍ` in terms of the entries. -/
theorem isRealQuat_iff (a : Matrix (Fin 2) (Fin 2) ℂ) :
    IsRealQuat a ↔ a 1 1 = conj (a 0 0) ∧ a 1 0 = -conj (a 0 1) := Iff.rfl

/-- On `ℍ` the adjugate is the conjugate transpose, the quaternion conjugate. -/
theorem adjugate_eq_star_of_isRealQuat {a : Matrix (Fin 2) (Fin 2) ℂ} (ha : IsRealQuat a) :
    a.adjugate = star a := by
  obtain ⟨h1, h2⟩ := ha
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.star_apply, h1, h2]

/-- Conversely, a matrix whose adjugate is its conjugate transpose is a real quaternion. -/
theorem isRealQuat_of_adjugate_eq_star {a : Matrix (Fin 2) (Fin 2) ℂ}
    (h : a.adjugate = star a) : IsRealQuat a := by
  have e00 := congrFun (congrFun h 0) 0
  have e10 := congrFun (congrFun h 1) 0
  simp [Matrix.adjugate_fin_two, Matrix.star_apply] at e00 e10
  refine ⟨?_, ?_⟩
  · rw [e00]
  · rw [← e10, neg_neg]

/-- Real quaternions are closed under real scalars. -/
theorem IsRealQuat.smul_real {a : Matrix (Fin 2) (Fin 2) ℂ} (ha : IsRealQuat a) (r : ℝ) :
    IsRealQuat ((r : ℂ) • a) := by
  obtain ⟨h1, h2⟩ := ha
  refine ⟨?_, ?_⟩ <;> simp [h1, h2]

/-- Real quaternions are closed under addition. -/
theorem IsRealQuat.add {a b : Matrix (Fin 2) (Fin 2) ℂ} (ha : IsRealQuat a) (hb : IsRealQuat b) :
    IsRealQuat (a + b) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  refine ⟨?_, ?_⟩ <;> simp [h1, h2, h3, h4]
  ring

/-- Real quaternions are closed under multiplication. -/
theorem IsRealQuat.mul {a b : Matrix (Fin 2) (Fin 2) ℂ} (ha : IsRealQuat a) (hb : IsRealQuat b) :
    IsRealQuat (a * b) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  refine ⟨?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]
  ring

/-- The conjugate transpose of a real quaternion is a real quaternion. -/
theorem IsRealQuat.star {a : Matrix (Fin 2) (Fin 2) ℂ} (ha : IsRealQuat a) :
    IsRealQuat (star a) := by
  obtain ⟨h1, h2⟩ := ha
  refine ⟨?_, ?_⟩ <;> simp [Matrix.star_apply, h1, h2]

/-- For a real quaternion, `a a† = det a · I`. -/
theorem mul_star_of_isRealQuat {a : Matrix (Fin 2) (Fin 2) ℂ} (ha : IsRealQuat a) :
    a * star a = a.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨h1, h2⟩ := ha
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.det_fin_two, h1, h2] <;>
    ring

/-- On `ℍ` the determinant is half the squared Frobenius norm, `|α|² + |β|²`. -/
theorem det_eq_half_frob_of_isRealQuat {a : Matrix (Fin 2) (Fin 2) ℂ} (ha : IsRealQuat a) :
    a.det = ((frob a / 2 : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := ha
  rw [Matrix.det_fin_two, h1, h2]
  simp only [frob, Fin.sum_univ_two, h1, h2, norm_neg, Complex.norm_conj]
  rw [mul_neg, sub_neg_eq_add, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- `ℍ = ℝ · SU(2)`: the real quaternions in `M₂(ℂ)` are the real multiples of special unitary
matrices. -/
theorem isRealQuat_iff_exists_smul_specialUnitary (a : Matrix (Fin 2) (Fin 2) ℂ) :
    IsRealQuat a ↔ ∃ r : ℝ, ∃ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, a = (r : ℂ) • U := by
  constructor
  · intro ha
    set n : ℝ := frob a / 2 with hn
    have hdet : a.det = (n : ℂ) := det_eq_half_frob_of_isRealQuat ha
    have hn0 : 0 ≤ n := by
      rw [hn]; unfold frob; positivity
    rcases hn0.eq_or_lt with h0 | hpos
    · -- `n = 0` forces `a = 0`
      refine ⟨0, 1, one_mem _, ?_⟩
      have hf : frob a = 0 := by linarith
      have hz : ∀ i j, a i j = 0 := by
        intro i j
        have hle : ‖a i j‖ ^ 2 ≤ frob a := by
          unfold frob
          refine (Finset.single_le_sum (f := fun j => ‖a i j‖ ^ 2) (fun _ _ => by positivity)
            (Finset.mem_univ j)).trans ?_
          exact Finset.single_le_sum (f := fun i => ∑ j, ‖a i j‖ ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ i)
        have : ‖a i j‖ ^ 2 = 0 := le_antisymm (hf ▸ hle) (by positivity)
        simpa using this
      ext i j
      simp [hz]
    · -- otherwise `a = √n · U` with `U = a / √n` special unitary
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hpos
      have hsC : (Real.sqrt n : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have hsq : (Real.sqrt n : ℂ) ^ 2 = (n : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
      refine ⟨Real.sqrt n, ((Real.sqrt n : ℂ)⁻¹) • a, ?_, ?_⟩
      · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        refine ⟨?_, ?_⟩
        · rw [star_smul, smul_mul_smul_comm, mul_star_of_isRealQuat ha, hdet, smul_smul]
          have : star ((Real.sqrt n : ℂ)⁻¹) = (Real.sqrt n : ℂ)⁻¹ := by
            rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
          rw [this, ← mul_inv, ← sq, hsq, inv_mul_cancel₀ hnC, one_smul]
        · rw [Matrix.det_smul, hdet, Fintype.card_fin, inv_pow, hsq, inv_mul_cancel₀ hnC]
      · rw [smul_smul, mul_inv_cancel₀ hsC, one_smul]
  · rintro ⟨r, U, hU, rfl⟩
    exact (isRealQuat_of_adjugate_eq_star
      (adjugate_eq_star_of_mem_specialUnitaryGroup hU)).smul_real r

/-! ## The real form: pairs of real quaternions -/

/-- A real octonion: a pair of real quaternions. -/
def IsRealOct (s : OctC) : Prop := IsRealQuat s.1 ∧ IsRealQuat s.2

/-- The identity `(I, 0)` is a real octonion. -/
theorem isRealOct_one : IsRealOct octCOne := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [octCOne]

/-- Real octonions are closed under addition. -/
theorem IsRealOct.add {s t : OctC} (hs : IsRealOct s) (ht : IsRealOct t) : IsRealOct (s + t) :=
  ⟨hs.1.add ht.1, hs.2.add ht.2⟩

/-- Real octonions are closed under real scalars. -/
theorem IsRealOct.smul_real {s : OctC} (hs : IsRealOct s) (r : ℝ) : IsRealOct ((r : ℂ) • s) :=
  ⟨hs.1.smul_real r, hs.2.smul_real r⟩

/-- Real octonions are closed under the Cayley–Dickson product: on pairs of real quaternions the
adjugate is the quaternion conjugate, so the product only multiplies, adds and conjugates real
quaternions. -/
theorem IsRealOct.octCMul {s t : OctC} (hs : IsRealOct s) (ht : IsRealOct t) :
    IsRealOct (octCMul s t) := by
  obtain ⟨a, b⟩ := s
  obtain ⟨c, d⟩ := t
  obtain ⟨ha, hb⟩ := hs
  obtain ⟨hc, hd⟩ := ht
  simp only at ha hb hc hd
  refine ⟨?_, ?_⟩
  · change IsRealQuat (a * c - d.adjugate * b)
    rw [adjugate_eq_star_of_isRealQuat hd, sub_eq_add_neg, ← neg_one_smul ℂ (star d * b)]
    have : ((-1 : ℝ) : ℂ) = -1 := by norm_num
    rw [← this]
    exact (ha.mul hc).add ((hd.star.mul hb).smul_real (-1))
  · change IsRealQuat (d * a + b * c.adjugate)
    rw [adjugate_eq_star_of_isRealQuat hc]
    exact (hd.mul ha).add (hb.mul hc.star)

/-- On the real form, `ν` is half the squared Frobenius norm: `ν(a, b) = ½ (|a|² + |b|²)`. -/
theorem octCNorm_eq_half_frob_of_isRealOct {s : OctC} (hs : IsRealOct s) :
    octCNorm s = (((frob s.1 + frob s.2) / 2 : ℝ) : ℂ) := by
  rw [octCNorm, det_eq_half_frob_of_isRealQuat hs.1, det_eq_half_frob_of_isRealQuat hs.2]
  push_cast
  ring

/-- The antilinear involution `σ` of `M₂(ℂ)` fixing `ℍ`: `σ a = (adj a)†`. -/
def quatConj (a : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![conj (a 1 1), -conj (a 1 0); -conj (a 0 1), conj (a 0 0)]

/-- `M₂(ℂ) = ℍ ⊕ iℍ`: every complex `2 × 2` matrix is uniquely `h + i k` with `h, k` real quaternions.
Applied in both slots, the pairs of real quaternions form a real form of `𝕆_ℂ`. -/
theorem exists_unique_isRealQuat_add_I_smul (a : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃! hk : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ,
      IsRealQuat hk.1 ∧ IsRealQuat hk.2 ∧ a = hk.1 + Complex.I • hk.2 := by
  -- `h = (a + σ a)/2` and `k = −i (a − σ a)/2`
  refine ⟨((1 / 2 : ℂ) • (a + quatConj a), (-Complex.I / 2) • (a - quatConj a)),
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp [quatConj, map_ofNat]; ring
  · simp [quatConj, map_ofNat]; ring
  · simp [quatConj, map_ofNat]; ring
  · simp [quatConj, map_ofNat]; ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [quatConj] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · rintro ⟨h, k⟩ ⟨⟨h1, h2⟩, ⟨k1, k2⟩, rfl⟩
    simp only at h1 h2 k1 k2
    refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [quatConj, h1, h2, k1, k2] <;> ring_nf <;> simp [Complex.I_sq]

end QuantumLoops.Square
