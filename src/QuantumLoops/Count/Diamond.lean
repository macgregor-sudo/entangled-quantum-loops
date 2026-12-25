/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Count.Two
public import QuantumLoops.Count.TriangleKForms

/-!
# The two-path diamond

This is the example with a changed orientation after `note:tolerance` in the paper, where the four
blocks have the ordered frame pairs `(1,2)`, `(2,3)`, `(1,4)`, `(4,3)`.

* The two-path diamond. Sites `u, a, b, v` (`0, 1, 2, 3`) and the four directed links
  `u → a`, `a → v`, `u → b`, `b → v` (indices `0, 1, 2, 3`, blocks `x₁, x₂, x₃, x₄`); a link from `s` to `t`
  carries the block `U_s U_t†`, normalized by `1/√(4d)` (the reference state `diamondRef`), and the
  reversal of link `i` changes the sign of block `i` (`diamondRev`). On every reference state, even
  with frames in `U(d)`, `x₁x₂ = x₃x₄` (`diamond_form_refState`). Reversing one link gives the value
  `∓(2/(4d)) I` at the identity frames (`diamond_form_revState_one`). So the diamond has an
  unambiguous two-copy test of positive power in every dimension `d ≥ 1`
  (`exists_diamond_unambiguous_power_pos`).

The test used for the diamond is the Gram test of a family of vectors `wᵢ` of `Sym² H`
(`gramTest`): `E v = C⁻¹ ∑ᵢ ⟪wᵢ, v⟫ wᵢ` with `C = ∑ᵢ ‖wᵢ‖²`. It is a test (`isTest_gramTest`)
by Cauchy–Schwarz, and its detection probability is `C⁻¹ ∑ᵢ |⟪wᵢ, x ⊗ x⟫|²`. With `wᵢ` the vectors
representing the entries of `x₁x₂ − x₃x₄`, this is a positive constant on every reversed state.

`QuantumLoops.Count.Network` extends the test criterion to networks.
`QuantumLoops.Count.NetworkCentre` shows that a link detectable with two copies in dimension
`d ≥ 2` lies on a triangle or a four-cycle.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops QuantumLoops.Core QuantumLoops.Loops

namespace QuantumLoops.Count

/-! ## The Gram test of a family of vectors -/

section Gram

variable {m d : ℕ} {ι : Type} [Fintype ι]

/-- The Gram test of vectors `wᵢ`: `E v = C⁻¹ ∑ᵢ ⟪wᵢ, v⟫ wᵢ` with `C = ∑ᵢ ‖wᵢ‖²`. -/
def gramTest (w : ι → Copies m d 2) : Op m d 2 :=
  (((∑ i, ‖w i‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i, (innerSL ℂ (w i)).smulRight (w i)

theorem gramTest_apply (w : ι → Copies m d 2) (v : Copies m d 2) :
    gramTest w v = (((∑ i, ‖w i‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i, ⟪w i, v⟫_ℂ • w i := by
  simp [gramTest, ContinuousLinearMap.smulRight_apply]

/-- The expectation of the Gram test: `⟪E v, v⟫ = C⁻¹ ∑ᵢ |⟪wᵢ, v⟫|²`, a real number. -/
theorem inner_gramTest_apply_self (w : ι → Copies m d 2) (v : Copies m d 2) :
    ⟪gramTest w v, v⟫_ℂ = (((∑ i, ‖w i‖ ^ 2 : ℝ)⁻¹ * ∑ i, ‖⟪w i, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [gramTest_apply, inner_smul_left, sum_inner]
  simp only [inner_smul_left, Complex.conj_ofReal]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm (w i) v, Complex.conj_conj, ← Complex.mul_conj', mul_comm]
  rw [← inner_conj_symm v (w i)]
  simp

/-- The Gram test of vectors of `Sym² H` is a two-copy test. -/
theorem isTest_gramTest (w : ι → Copies m d 2) (hw : ∀ i, w i ∈ symSub m d 2) :
    IsTest (gramTest w) := by
  set C : ℝ := ∑ i, ‖w i‖ ^ 2 with hC
  set P := symProj m d 2 with hP
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => by positivity
  -- `⟪P v, v⟫ = ‖P v‖²`.
  have hPv : ∀ v, ⟪P v, v⟫_ℂ = ((‖P v‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    have h1 : ⟪P v, v⟫_ℂ = ⟪P v, P v⟫_ℂ := by
      rw [hP, symProj, ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
    rw [h1, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  -- Cauchy–Schwarz: `|⟪wᵢ, v⟫| = |⟪wᵢ, P v⟫| ≤ ‖wᵢ‖ ‖P v‖`.
  have hcs : ∀ v i, ‖⟪w i, v⟫_ℂ‖ ^ 2 ≤ ‖w i‖ ^ 2 * ‖P v‖ ^ 2 := by
    intro v i
    have hwi : ⟪w i, v⟫_ℂ = ⟪w i, P v⟫_ℂ := by
      rw [hP, symProj, ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (hw i)]
    rw [hwi, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have hsum : ∀ v, C⁻¹ * ∑ i, ‖⟪w i, v⟫_ℂ‖ ^ 2 ≤ ‖P v‖ ^ 2 := by
    intro v
    have h2 : ∑ i, ‖⟪w i, v⟫_ℂ‖ ^ 2 ≤ C * ‖P v‖ ^ 2 := by
      rw [hC, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hcs v i
    rcases hC0.lt_or_eq with hpos | hzero
    · rw [inv_mul_le_iff₀ hpos]; exact h2
    · rw [← hzero, inv_zero, zero_mul]; positivity
  refine ⟨?_, ?_⟩
  · refine ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((ContinuousLinearMap.isPositive_iff_complex _).mpr fun v => ?_)
    rw [inner_gramTest_apply_self]
    refine ⟨by simp only [RCLike.re_to_complex, Complex.ofReal_re], ?_⟩
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.mpr hC0) (Finset.sum_nonneg fun i _ => by positivity)
  · rw [ContinuousLinearMap.le_def]
    refine (ContinuousLinearMap.isPositive_iff_complex _).mpr fun v => ?_
    rw [sub_apply, inner_sub_left, inner_gramTest_apply_self, ← hP, hPv, ← Complex.ofReal_sub]
    refine ⟨by simp only [RCLike.re_to_complex, Complex.ofReal_re], ?_⟩
    simp only [RCLike.re_to_complex, Complex.ofReal_re, sub_nonneg]
    exact hsum v

/-- The detection probability of the Gram test: `C⁻¹ ∑ᵢ |⟪wᵢ, x ⊗ x⟫|²`. -/
theorem detectionProbability_gramTest (w : ι → Copies m d 2) (x : Space m d) :
    detectionProbability (gramTest w) x =
      (∑ i, ‖w i‖ ^ 2 : ℝ)⁻¹ * ∑ i, ‖⟪w i, tpow 2 x⟫_ℂ‖ ^ 2 := by
  rw [detectionProbability, ← inner_conj_symm, inner_gramTest_apply_self, Complex.conj_ofReal,
    Complex.ofReal_re]

end Gram

/-! ## The diamond -/

section Diamond

variable {d : ℕ}

/-- The tail site of each link of the diamond: `u → a`, `a → v`, `u → b`, `b → v` with
`u, a, b, v = 0, 1, 2, 3`. -/
def diamondSrc : Fin 4 → Fin 4 := ![0, 1, 0, 2]

/-- The head site of each link of the diamond. -/
def diamondTgt : Fin 4 → Fin 4 := ![1, 3, 2, 3]

/-- The block `U_s U_t†` of a link from site `s` to site `t`, for frame matrices `U`. -/
def diamondLink (U : Fin 4 → Matrix (Fin d) (Fin d) ℂ) (l : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  U (diamondSrc l) * star (U (diamondTgt l))

/-- The reference state of the diamond in the frames `U`, normalized by `1/√(4d)`. -/
def diamondRef (U : Fin 4 → Matrix (Fin d) (Fin d) ℂ) : Space 4 d :=
  ((Real.sqrt (4 * d) : ℂ)⁻¹) • ofBlocks (diamondLink U)

/-- The reference state of the diamond with link `i` reversed: the sign of block `i` changed. -/
def diamondRev (i : Fin 4) (U : Fin 4 → Matrix (Fin d) (Fin d) ℂ) : Space 4 d :=
  ((Real.sqrt (4 * d) : ℂ)⁻¹) •
    ofBlocks (fun l => if l = i then -diamondLink U l else diamondLink U l)

/-- The matrices of special unitary frames. -/
def frameMats (g : Frames 4 d) : Fin 4 → Matrix (Fin d) (Fin d) ℂ :=
  fun s => (g s : Matrix (Fin d) (Fin d) ℂ)

/-- A two-copy test on the diamond is unambiguous if it annihilates every reference state. -/
def IsDiamondUnambiguous (E : Op 4 d 2) : Prop :=
  IsTest E ∧ ∀ g : Frames 4 d, E (tpow 2 (diamondRef (frameMats g))) = 0

/-- The power of a test on the diamond: its least detection probability over all frames and all
reversed links. -/
def diamondPower (E : Op 4 d 2) : ℝ :=
  ⨅ g : Frames 4 d, ⨅ i : Fin 4, detectionProbability E (diamondRev i (frameMats g))

/-- The matrix `x₁x₂ − x₃x₄` of the diamond. -/
def diamondForm (x : Space 4 d) : Matrix (Fin d) (Fin d) ℂ :=
  block x 0 * block x 1 - block x 2 * block x 3

/-- Blocks of a scaled vector given by blocks. -/
theorem block_smul_ofBlocks (c : ℂ) (B : Fin 4 → Matrix (Fin d) (Fin d) ℂ) (l : Fin 4) :
    block (c • ofBlocks B) l = c • B l := rfl

/-- Along each of the two paths from `u` to `v` the link blocks multiply to `U_u U_v†`. -/
theorem diamondLink_mul (U : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    diamondLink U 0 * diamondLink U 1 = U 0 * star (U 3) ∧
      diamondLink U 2 * diamondLink U 3 = U 0 * star (U 3) := by
  constructor
  · show U 0 * star (U 1) * (U 1 * star (U 3)) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (star (U 1)), Matrix.mem_unitaryGroup_iff'.mp (hU 1),
      Matrix.one_mul]
  · show U 0 * star (U 2) * (U 2 * star (U 3)) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (star (U 2)), Matrix.mem_unitaryGroup_iff'.mp (hU 2),
      Matrix.one_mul]

/-- `x₁x₂ − x₃x₄` on a reversed state: `±2 c² U_u U_v†`, with `c = 1/√(4d)`, sign `−` for the
links of the first path and `+` for those of the second. -/
theorem diamondForm_diamondRev (U : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin 4) :
    diamondForm (diamondRev i U) =
      ((if (i : ℕ) < 2 then -1 else 1) * 2 * ((Real.sqrt (4 * d) : ℂ)⁻¹) ^ 2) •
        (U 0 * star (U 3)) := by
  obtain ⟨h01, h23⟩ := diamondLink_mul U hU
  simp only [diamondForm, diamondRev, block_smul_ofBlocks]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ite_true, ite_false,
      Fin.reduceEq, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_neg,
      smul_smul, h01, h23] <;>
    norm_num <;> module

/-- A unitary `d × d` matrix has squared Frobenius norm `d`. -/
theorem sum_norm_sq_of_mem_unitaryGroup {W : Matrix (Fin d) (Fin d) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) : ∑ i, ∑ j, ‖W i j‖ ^ 2 = (d : ℝ) := by
  have h := congrArg Matrix.trace (Matrix.mem_unitaryGroup_iff'.1 hW)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  have h' : ((∑ i, ∑ j, ‖W i j‖ ^ 2 : ℝ) : ℂ) = d := by
    rw [nsmul_eq_mul, mul_one] at h
    rw [← h]
    conv_rhs => rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Complex.conj_mul']
    rfl
  exact_mod_cast h'

/-- The two-path diamond example: on every reference state of the diamond `x₁x₂ = x₃x₄`, for frames in
`U(d)`. -/
theorem diamond_form_refState (U : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin d) ℂ) : diamondForm (diamondRef U) = 0 := by
  obtain ⟨h01, h23⟩ := diamondLink_mul U hU
  simp only [diamondForm, diamondRef, block_smul_ofBlocks, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, h01, h23, sub_self]

/-- The two-path diamond example: reversing one link gives `x₁x₂ − x₃x₄ = ∓(2/(4d)) I` at the identity frames,
with the sign `−` for links `0, 1` and `+` for links `2, 3`. -/
theorem diamond_form_revState_one (hd : 1 ≤ d) (i : Fin 4) :
    diamondForm (diamondRev i (fun _ => (1 : Matrix (Fin d) (Fin d) ℂ))) =
      ((if (i : ℕ) < 2 then -1 else 1) * (2 / (4 * d) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [diamondForm_diamondRev _ (fun _ => one_mem _) i, star_one, Matrix.one_mul]
  congr 1
  have hsq : ((Real.sqrt (4 * d) : ℂ)⁻¹) ^ 2 = ((4 * d : ℝ) : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  rw [hsq]
  push_cast
  ring

/-- The two-path diamond example: the diamond has an unambiguous two-copy test of positive power, in every
dimension `d ≥ 1`. -/
theorem exists_diamond_unambiguous_power_pos (hd : 1 ≤ d) :
    ∃ E : Op 4 d 2, IsDiamondUnambiguous E ∧ 0 < diamondPower E := by
  -- The entries of `x₁x₂ − x₃x₄` are quadratic forms; take representing vectors in `Sym² H`.
  set F : Fin d × Fin d → Space 4 d → ℂ := fun p x => diamondForm x p.1 p.2 with hF
  have hform : ∀ p, TriangleK.IsForm 2 (F p) := by
    intro p
    have hfun : F p = fun x : Space 4 d =>
        (∑ l, x (0, p.1, l) * x (1, l, p.2)) - ∑ l, x (2, p.1, l) * x (3, l, p.2) := by
      funext x
      simp [hF, diamondForm, Matrix.sub_apply, Matrix.mul_apply, block]
    rw [hfun]
    refine TriangleK.IsForm.sub ?_ ?_ <;>
      exact TriangleK.IsForm.sum _ _ fun l _ =>
        (TriangleK.isForm_coord _).mul (TriangleK.isForm_coord _)
  choose w hwS hwF using fun p => (hform p).exists_symSub
  set C : ℝ := ∑ p, ‖w p‖ ^ 2 with hC
  have hunit : ∀ g : Frames 4 d, ∀ s, frameMats g s ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    fun g s => (Matrix.mem_specialUnitaryGroup_iff.mp (g s).2).1
  -- On every reversed state the entries of the form have squared norms summing to `1/(4d)`.
  have hval : ∀ (g : Frames 4 d) (i : Fin 4),
      ∑ p, ‖F p (diamondRev i (frameMats g))‖ ^ 2 = 1 / (4 * d) := by
    intro g i
    have hM : frameMats g 0 * star (frameMats g 3) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      mul_mem (hunit g 0) (Unitary.star_mem (hunit g 3))
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hc : ‖((Real.sqrt (4 * d) : ℂ)⁻¹) ^ 2‖ = 1 / (4 * d) := by
      rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (by positivity), one_div]
    have hσ : ‖(if (i : ℕ) < 2 then -1 else 1 : ℂ)‖ = 1 := by split_ifs <;> simp
    rw [Fintype.sum_prod_type]
    simp only [hF, diamondForm_diamondRev _ (hunit g) i, Matrix.smul_apply, smul_eq_mul, norm_mul,
      mul_pow, hσ, hc]
    simp_rw [← Finset.mul_sum]
    rw [sum_norm_sq_of_mem_unitaryGroup hM]
    field_simp
    norm_num
  -- The Gram test of these vectors.
  refine ⟨gramTest w, ⟨isTest_gramTest w hwS, fun g => ?_⟩, ?_⟩
  · rw [gramTest_apply]
    have h0 : ∀ p, ⟪w p, tpow 2 (diamondRef (frameMats g))⟫_ℂ = 0 := by
      intro p
      rw [hwF p, hF]
      simp only [diamond_form_refState _ (hunit g), Matrix.zero_apply]
    simp [h0]
  · -- The detection probability is `C⁻¹/(4d)` on every reversed state.
    have hdet : ∀ (g : Frames 4 d) (i : Fin 4),
        detectionProbability (gramTest w) (diamondRev i (frameMats g)) = C⁻¹ * (1 / (4 * d)) := by
      intro g i
      rw [detectionProbability_gramTest, ← hval g i]
      simp only [hwF]
      rfl
    have hne : Nonempty (Frames 4 d) := ⟨fun _ => 1⟩
    have hpow : diamondPower (gramTest w) = C⁻¹ * (1 / (4 * d)) := by
      simp only [diamondPower, hdet, ciInf_const]
    rw [hpow]
    -- `C > 0`: otherwise every `w p` vanishes, and so does the form, which is not zero.
    have hC0 : 0 < C := by
      rcases (Finset.sum_nonneg fun p _ => by positivity : 0 ≤ C).lt_or_eq with h | h
      · exact h
      · exfalso
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => by positivity).mp h.symm
        have hw0 : ∀ p, w p = 0 := fun p => by
          have := hall p (Finset.mem_univ _)
          simpa using this
        have h1 := hval (fun _ => 1) 0
        simp only [← hwF, hw0, inner_zero_left, norm_zero] at h1
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        norm_num at h1
        omega
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity

end Diamond

end QuantumLoops.Count
