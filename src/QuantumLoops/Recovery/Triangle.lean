/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.Reflection
public import QuantumLoops.Measure.NormalForm
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.PosDef

/-! # Recovery of the reference states of the triangle by the reversal of a link -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Recovery

abbrev Link := Matrix (Fin 3) (Fin 3) ℂ
abbrev SpecialUnitary := Matrix.specialUnitaryGroup (Fin 3) ℂ

/-- Negate the entire first link. -/
def reverseFirst (x : Space 3 3) : Space 3 3 :=
  ofBlocks ![-block x 0, block x 1, block x 2]

/-- The reference state `(U, V, (UV)†)/3` of the triangle, with first two links `U` and `V`. -/
def closedTriangle (U V : SpecialUnitary) : Space 3 3 :=
  (1 / 3 : ℂ) • ofBlocks ![(U : Link), (V : Link), ((U : Link) * (V : Link))ᴴ]

private def frobeniusSq (A : Link) : ℝ := (Aᴴ * A).trace.re

private theorem norm_sq_blocks (x : Space 3 3) :
    ‖x‖ ^ 2 = frobeniusSq (block x 0) + frobeniusSq (block x 1) + frobeniusSq (block x 2) := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), Core.inner_eq_sum_trace]
  simp [Fin.sum_univ_three, frobeniusSq, Complex.add_re]

private theorem norm_reverseFirst (x : Space 3 3) : ‖reverseFirst x‖ = ‖x‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  simp [norm_sq_blocks, reverseFirst, frobeniusSq]

private theorem gram_amgm (A : Link) (k : ℂ) (hk : k ^ 3 = A.det) :
    3 * ‖k‖ ^ 2 ≤ frobeniusSq A ∧
      (frobeniusSq A = 3 * ‖k‖ ^ 2 → Aᴴ * A = (↑(‖k‖ ^ 2) : ℂ) • (1 : Link)) := by
  let H : Matrix.IsHermitian (Aᴴ * A) := Matrix.isHermitian_conjTranspose_mul_self A
  let eigenvalues := H.eigenvalues
  let t : ℝ := ‖k‖ ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have heigenvalues : ∀ i, 0 ≤ eigenvalues i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg A
  have htrace : frobeniusSq A = ∑ i, eigenvalues i := by
    unfold frobeniusSq
    rw [H.trace_eq_sum_eigenvalues]
    simp [eigenvalues]
  have hdet : ∏ i, eigenvalues i = t ^ 3 := by
    apply Complex.ofReal_injective
    push_cast
    change (∏ i, (H.eigenvalues i : ℂ)) = (t : ℂ) ^ 3
    have hd : (Aᴴ * A).det = ∏ i, (H.eigenvalues i : ℂ) := H.det_eq_prod_eigenvalues
    rw [← hd, Matrix.det_mul, Matrix.det_conjTranspose, ← hk]
    change (starRingEnd ℂ) (k ^ 3) * k ^ 3 = _
    rw [Complex.conj_mul', norm_pow]
    dsimp [t]
    push_cast
    ring
  let w : Fin 3 → ℝ := fun _ => 1 / 3
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by intro i hi; norm_num [w]
  have hw' : ∑ i, w i = 1 := by norm_num [w, Fin.sum_univ_three]
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ eigenvalues i := fun i _ => heigenvalues i
  have hmean : ∑ i, w i * eigenvalues i = frobeniusSq A / 3 := by
    rw [htrace]
    rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]
    simp [w, div_eq_mul_inv]
  have hgeom : ∏ i, eigenvalues i ^ w i = t := by
    rw [Fin.prod_univ_three]
    change eigenvalues 0 ^ (1 / 3 : ℝ) * eigenvalues 1 ^ (1 / 3 : ℝ) * eigenvalues 2 ^ (1 / 3 : ℝ) = t
    rw [← Real.mul_rpow (heigenvalues 0) (heigenvalues 1),
      ← Real.mul_rpow (mul_nonneg (heigenvalues 0) (heigenvalues 1)) (heigenvalues 2)]
    rw [← Fin.prod_univ_three, hdet, ← Real.rpow_natCast_mul ht]
    norm_num
  have hamb := Real.geom_mean_le_arith_mean_weighted Finset.univ w eigenvalues hw hw' hnonneg
  rw [hgeom, hmean] at hamb
  refine ⟨by linarith, fun he => ?_⟩
  have hEq : (∏ i, eigenvalues i ^ w i) = ∑ i, w i * eigenvalues i := by rw [hgeom, hmean, he]; ring
  have hsame := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg
    Finset.univ w eigenvalues hw hw' hnonneg).mp hEq
  have heq0 (i : Fin 3) : eigenvalues i = eigenvalues 0 :=
    hsame i (Finset.mem_univ i) (by norm_num [w]) 0 (Finset.mem_univ 0) (by norm_num [w])
  have hf : eigenvalues = fun _ => t := by
    rw [htrace, Fin.sum_univ_three, heq0 1, heq0 2] at he
    funext i
    rw [heq0 i]
    linarith
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ H.eigenvalues) = (t : ℂ) • (1 : Link) := by
    change Matrix.diagonal (RCLike.ofReal ∘ eigenvalues) = _
    rw [hf]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [H.spectral_theorem, hdiag, map_smul, map_one]

private theorem adjugate_eq_of_qMap_zero {x : Space 3 3} (hx : qMap x = 0) :
    (block x 0).adjugate = block x 1 * block x 2 ∧
    (block x 1).adjugate = block x 2 * block x 0 ∧
    (block x 2).adjugate = block x 0 * block x 1 := by
  have h (i : Fin 3) := congrArg (fun y => block y i) hx
  refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
  · simpa [qMap] using h 0
  · simpa [qMap] using h 1
  · simpa [qMap] using h 2

private theorem common_det {x : Space 3 3} (hx : qMap x = 0) :
    (block x 1).det = (block x 0).det ∧ (block x 2).det = (block x 0).det ∧
      block x 0 * block x 1 * block x 2 = (block x 0).det • (1 : Link) := by
  obtain ⟨hX, hY, hZ⟩ := adjugate_eq_of_qMap_zero hx
  have hprodX : block x 0 * block x 1 * block x 2 = (block x 0).det • (1 : Link) := by
    rw [Matrix.mul_assoc, ← hX, Matrix.mul_adjugate]
  have hprodY : block x 1 * block x 2 * block x 0 = (block x 1).det • (1 : Link) := by
    rw [Matrix.mul_assoc, ← hY, Matrix.mul_adjugate]
  have hprodZ : block x 2 * block x 0 * block x 1 = (block x 2).det • (1 : Link) := by
    rw [Matrix.mul_assoc, ← hZ, Matrix.mul_adjugate]
  have htY := Matrix.trace_mul_cycle (block x 1) (block x 2) (block x 0)
  have htZ := Matrix.trace_mul_cycle (block x 0) (block x 1) (block x 2)
  rw [hprodY, hprodX] at htY
  rw [hprodZ, hprodX] at htZ
  simp [Matrix.trace_smul, Matrix.trace_one] at htY htZ
  exact ⟨htY, htZ.symm, hprodX⟩

private theorem cubic_reverseFirst {x : Space 3 3} (hx : qMap x = 0) :
    Ncubic (reverseFirst x) = 4 * (block x 0).det := by
  obtain ⟨hY, hZ, hprod⟩ := common_det hx
  simp [Ncubic, reverseFirst, Matrix.det_neg, Matrix.trace_neg, Matrix.trace_smul,
    Matrix.trace_one, hY, hZ, hprod]
  ring

private theorem cubic_diagonal (l : Fin 3 → ℝ) :
    Ncubic (Measure.diagState l) = (l 0 : ℂ) * l 1 * l 2 := by
  simp [Ncubic, Measure.diagState, Matrix.det_diagonal, Fin.prod_univ_three]

private theorem pair_sum_bound (a b c : ℝ) (hsum : a + b + c = 1)
    (hs : a ≤ 1 / 9) (hq : 8 / 27 ≤ a * b + b * c + c * a) :
    a * b * c = 16 / 729 ∧ a * b + b * c + c * a = 8 / 27 := by
  have hgap : 0 ≤ (1 / 9 - a) * (2 - 3 * (a + 1 / 9)) :=
    mul_nonneg (by linarith) (by linarith)
  have heq : (a * b + b * c + c * a) + (b - c) ^ 2 / 4 +
      (1 / 9 - a) * (2 - 3 * (a + 1 / 9)) / 4 = 8 / 27 := by
    linear_combination ((3 * a + b + c + 1) / 4) * hsum
  have hq' : a * b + b * c + c * a = 8 / 27 := by linarith [sq_nonneg (b - c)]
  have h0 : (b - c) ^ 2 = 0 := by linarith [sq_nonneg (b - c)]
  have h0' : (1 / 9 - a) * (2 - 3 * (a + 1 / 9)) = 0 := by linarith
  have hbc : b = c := by nlinarith
  have ha : a = 1 / 9 := by
    rcases mul_eq_zero.mp h0' with h | h <;> linarith
  have hb : b = 4 / 9 := by linarith
  exact ⟨by rw [ha, ← hbc, hb]; norm_num, hq'⟩

private theorem diagonal_bound (a b c : ℝ) (hsum : a + b + c = 1)
    (hp : a * b * c ≤ 16 / 729) :
    a * b + b * c + c * a ≤ 8 / 27 ∧
      (a * b + b * c + c * a = 8 / 27 → a * b * c = 16 / 729) := by
  by_cases hq : 8 / 27 ≤ a * b + b * c + c * a
  · have hfactor : 0 ≤ (1 / 9 - a) * (1 / 9 - b) * (1 / 9 - c) := by
      have hpoly : (1 / 9 - a) * (1 / 9 - b) * (1 / 9 - c) =
          (a * b + b * c + c * a - 8 / 27) / 9 + (16 / 729 - a * b * c) := by
        linear_combination -(1 / 81 : ℝ) * hsum
      rw [hpoly]
      linarith
    have hsmall : a ≤ 1 / 9 ∨ b ≤ 1 / 9 ∨ c ≤ 1 / 9 := by
      by_contra! h
      have hneg := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (sub_neg.mpr h.1) (sub_neg.mpr h.2.1)) (sub_neg.mpr h.2.2)
      exact (not_lt_of_ge hfactor) hneg
    have hres : a * b * c = 16 / 729 ∧ a * b + b * c + c * a = 8 / 27 := by
      rcases hsmall with ha | hb | hc
      · exact pair_sum_bound a b c hsum ha hq
      · obtain ⟨hr, hs⟩ := pair_sum_bound b c a (by linarith) hb (by linarith)
        exact ⟨by linear_combination hr, by linear_combination hs⟩
      · obtain ⟨hr, hs⟩ := pair_sum_bound c a b (by linarith) hc (by linarith)
        exact ⟨by linear_combination hr, by linear_combination hs⟩
    exact ⟨hres.2.le, fun _ => hres.1⟩
  · exact ⟨(lt_of_not_ge hq).le, fun h => (hq h.ge).elim⟩

theorem closedTriangle_refState (U V : SpecialUnitary) :
    ∃ g : Frames 3 3, closedTriangle U V = refState g := by
  apply (Core.refState_iff_links _).mpr
  refine ⟨![U, V, (U * V)⁻¹], ?_, ?_⟩
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    change (U : Link) * ((V : Link) * (((U * V)⁻¹ : SpecialUnitary) : Link)) = 1
    rw [← Matrix.mul_assoc]
    exact Core.su_mul_star_self (U * V)
  · have hsqrt : (Real.sqrt ((↑(3 : ℕ) : ℝ) * ↑(3 : ℕ)) : ℂ) = 3 := by
      norm_num [show (3 : ℝ) * 3 = 9 by norm_num, Real.sqrt_eq_iff_mul_self_eq]
    unfold closedTriangle loopState
    rw [hsqrt, one_div]
    congr 1
    apply Core.ext_block
    intro i
    fin_cases i <;> rfl

private theorem reverseFirst_smul (ζ : ℂ) (x : Space 3 3) :
    reverseFirst (ζ • x) = ζ • reverseFirst x := by
  apply Core.ext_block
  intro i
  fin_cases i <;> simp [reverseFirst]

private theorem reverseFirst_refState (g : Frames 3 3) :
    reverseFirst (refState g) = revState 0 g := by
  apply Core.ext_block
  intro i
  fin_cases i <;> simp [reverseFirst, refState, revState]

private theorem normalization_su {A : Link} {k : ℂ} (hk : k ^ 3 = A.det) (hk0 : k ≠ 0)
    (hGram : Aᴴ * A = (↑(‖k‖ ^ 2) : ℂ) • (1 : Link)) :
    k⁻¹ • A ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
  · change (k⁻¹ • A)ᴴ * (k⁻¹ • A) = 1
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hGram, smul_smul]
    have hcast : (↑(‖k‖ ^ 2) : ℂ) = (starRingEnd ℂ) k * k := by
      simpa only [Complex.ofReal_pow] using (Complex.conj_mul' k).symm
    rw [hcast]
    have hscalar : star k⁻¹ * k⁻¹ * ((starRingEnd ℂ) k * k) = 1 := by
      rw [star_inv₀]
      have hsk : star k ≠ 0 := by simpa using hk0
      change (star k)⁻¹ * k⁻¹ * (star k * k) = 1
      field_simp
    rw [hscalar, one_smul]
  · rw [Matrix.det_smul, Fintype.card_fin, ← hk, inv_pow, inv_mul_cancel₀ (pow_ne_zero 3 hk0)]

private theorem closedTriangle_of_gram {x : Space 3 3} {k : ℂ}
    (hnorm : ‖k‖ ^ 2 = 1 / 9) (hdet : ∀ i, k ^ 3 = (block x i).det)
    (hgram : ∀ i, (block x i)ᴴ * block x i = (↑(‖k‖ ^ 2) : ℂ) • (1 : Link))
    (hprod : block x 0 * block x 1 * block x 2 = k ^ 3 • (1 : Link)) :
    ∃ (ζ : ℂ) (U V : SpecialUnitary), ‖ζ‖ = 1 ∧ x = ζ • closedTriangle U V := by
  have hk0 : k ≠ 0 := by
    intro hk
    norm_num [hk] at hnorm
  let S : Fin 3 → SpecialUnitary := fun i => ⟨k⁻¹ • block x i,
    normalization_su (hdet i) hk0 (hgram i)⟩
  have hblock (i : Fin 3) : block x i = k • (S i : Link) := by
    change block x i = k • k⁻¹ • block x i
    rw [smul_smul, mul_inv_cancel₀ hk0, one_smul]
  have hSprod : S 0 * S 1 * S 2 = 1 := by
    apply Subtype.ext
    change (S 0 : Link) * (S 1 : Link) * (S 2 : Link) = 1
    have hp := congrArg (fun A : Link => (k ^ 3)⁻¹ • A) hprod
    rw [hblock 0, hblock 1, hblock 2] at hp
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hp
    rw [show k ^ 3 = k * (k * k) by ring] at hp
    simpa [pow_ne_zero 3 hk0, hk0, mul_assoc] using hp
  have hS2 : (S 2 : Link) = ((S 0 : Link) * (S 1 : Link))ᴴ :=
    congrArg Subtype.val (eq_inv_of_mul_eq_one_right hSprod)
  have hkn : ‖k‖ = 1 / 3 := by
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) (by decide : (2 : ℕ) ≠ 0)).mp
      (by norm_num [hnorm])
  refine ⟨3 * k, S 0, S 1, by simp [hkn], ?_⟩
  apply Core.ext_block
  intro i
  rw [hblock i]
  have hscalar : (3 : ℂ) * k * (1 / 3) = k := by ring
  simp only [closedTriangle, Core.block_smul, Core.block_ofBlocks, smul_smul, hscalar]
  fin_cases i
  · rfl
  · rfl
  · exact congrArg (fun A : Link => k • A) hS2

private theorem qMap_zero_of_rDet_zero {x : Space 3 3} (hzero : rDet x = 0) : qMap x = 0 := by
  rw [Triangle.rDet_eq] at hzero
  have hnorm : ‖qMap x‖ ^ 2 = 0 := by linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- `thm:recovery`. Among unit zeros, the maximum after a first-link reversal is
`16/135`. Equality characterizes the reference states up to phase. -/
theorem triangle_recovery {x : Space 3 3} (hx : ‖x‖ = 1) (hzero : rDet x = 0) :
    rDet (reverseFirst x) ≤ 16 / 135 ∧
      (rDet (reverseFirst x) = 16 / 135 ↔
        ∃ (ζ : ℂ) (U V : SpecialUnitary), ‖ζ‖ = 1 ∧ x = ζ • closedTriangle U V) := by
  have hq := qMap_zero_of_rDet_zero hzero
  obtain ⟨hY, hZ, hprod⟩ := common_det hq
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (block x 0).det (by decide : 0 < 3)
  have hdet : ∀ i, k ^ 3 = (block x i).det := by
    intro i
    fin_cases i
    · exact hk
    · exact hk.trans hY.symm
    · exact hk.trans hZ.symm
  have hgram (i : Fin 3) := gram_amgm (block x i) k (hdet i)
  have hsum := norm_sq_blocks x
  rw [hx, one_pow] at hsum
  have hk_le : ‖k‖ ^ 2 ≤ 1 / 9 := by
    linarith [(hgram 0).1, (hgram 1).1, (hgram 2).1]
  let y := reverseFirst x
  have hyn : ‖y‖ = 1 := (norm_reverseFirst x).trans hx
  have hcub : ‖Ncubic y‖ ^ 2 = 16 * (‖k‖ ^ 2) ^ 3 := by
    rw [cubic_reverseFirst hq, ← hk, norm_mul, norm_pow]
    norm_num [Complex.norm_natCast]
    ring
  obtain ⟨ζ, hζ, g, hg, l, -, hy⟩ := Measure.quoted_a y
  change y = ζ • g (Measure.diagState l) at hy
  let a := l 0 ^ 2
  let b := l 1 ^ 2
  let c := l 2 ^ 2
  have hsum' : a + b + c = 1 := by
    have hn := congrArg (fun z : Space 3 3 => ‖z‖ ^ 2) hy
    simpa [hyn, norm_smul, hζ, Measure.norm_sq_diagState, a, b, c] using hn.symm
  have habc : a * b * c = ‖Ncubic y‖ ^ 2 := by
    rw [hy, Measure.Ncubic_smul,
      show Ncubic (g (Measure.diagState l)) = Ncubic (Measure.diagState l) from hg _,
      cubic_diagonal, norm_mul, norm_pow, hζ, one_pow, one_mul]
    simp [a, b, c, mul_pow]
  have hr : rDet y = 2 / 5 * (a * b + b * c + c * a) :=
    (Measure.r_normal hyn hζ hg l hy).1
  have hlim : a * b * c ≤ 16 / 729 := by
    rw [habc, hcub]
    have := pow_le_pow_left₀ (sq_nonneg ‖k‖) hk_le 3
    linarith
  obtain ⟨hbound, heq⟩ := diagonal_bound a b c hsum' hlim
  refine ⟨by linarith, ⟨fun h => ?_, ?_⟩⟩
  · have hEq := heq (by linarith)
    rw [habc, hcub] at hEq
    have hEq' : ‖k‖ ^ 2 = 1 / 9 := by
      apply (pow_left_inj₀ (sq_nonneg _) (by norm_num) (by decide : (3 : ℕ) ≠ 0)).mp
      linarith
    have h0 := (hgram 0).1
    have h1 := (hgram 1).1
    have h2 := (hgram 2).1
    have hGramEq (i : Fin 3) : frobeniusSq (block x i) = 3 * ‖k‖ ^ 2 := by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl <;> linarith
    exact closedTriangle_of_gram hEq' hdet (fun i => (hgram i).2 (hGramEq i))
      (by rw [hk]; exact hprod)
  · rintro ⟨η, U, V, hη, rfl⟩
    obtain ⟨f, hf⟩ := closedTriangle_refState U V
    rw [reverseFirst_smul, hf, reverseFirst_refState, Measure.rDet_smul, hη,
      one_pow, one_mul, Triangle.rDet_revState]

open scoped ComplexOrder in
private theorem trace_sat_scalar (U : SpecialUnitary) (ht : ‖(U : Link).trace‖ = 3) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ 3 = 1 ∧ (U : Link) = z • (1 : Link) := by
  let z : ℂ := (U : Link).trace / 3
  have hz : ‖z‖ = 1 := by simp [z, ht]
  have hconj : star z * z = 1 := by
    change (starRingEnd ℂ) z * z = 1
    rw [Complex.conj_mul', hz]
    norm_num
  have htr : (U : Link).trace = 3 * z := by dsimp [z]; ring
  have htrace : (((U : Link) - z • (1 : Link))ᴴ * ((U : Link) - z • (1 : Link))).trace = 0 := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one,
      Core.su_conjTranspose_mul_self, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_conjTranspose,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have htrStar : star (U : Link).trace = 3 * star z := by
      simpa [star_mul, mul_comm] using congrArg star htr
    rw [htrStar, htr]
    linear_combination -(3 : ℂ) * hconj
  have hU : (U : Link) = z • (1 : Link) := sub_eq_zero.mp
    (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htrace)
  have hu := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
  rw [hU, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hu
  exact ⟨z, hz, hu, hU⟩

/-- The inner product with `e₀`, which determines the reflection along `e₀`, reads the trace of the
first link. -/
theorem inner_e0_closedTriangle (ζ : ℂ) (U V : SpecialUnitary) :
    ⟪e0, ζ • closedTriangle U V⟫_ℂ =
      ζ * ((Real.sqrt 3 : ℂ)⁻¹ * ((1 / 3 : ℂ) * (U : Link).trace)) := by
  rw [inner_smul_right, e0, inner_smul_left]
  simp [one, closedTriangle, Core.inner_eq_sum_trace, Fin.sum_univ_three, Matrix.trace_smul]

private theorem overlap_closedTriangle {ζ : ℂ} (hζ : ‖ζ‖ = 1) (U V : SpecialUnitary) :
    ‖⟪e0, ζ • closedTriangle U V⟫_ℂ‖ ^ 2 = 1 / 3 ↔ ‖(U : Link).trace‖ = 3 := by
  have hnorm : ‖⟪e0, ζ • closedTriangle U V⟫_ℂ‖ ^ 2 = ‖(U : Link).trace‖ ^ 2 / 27 := by
    rw [inner_e0_closedTriangle]
    simp only [norm_mul, hζ, one_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      norm_div, norm_one, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num; ring
  rw [hnorm]
  constructor
  · intro h
    apply (pow_left_inj₀ (norm_nonneg _) (by norm_num) (by decide : (2 : ℕ) ≠ 0)).mp
    linarith
  · intro h
    norm_num [h]

private theorem rephase_closedTriangle {U V : SpecialUnitary} {z : ℂ} (hz : ‖z‖ = 1)
    (hdet : z ^ 3 = 1) (hU : (U : Link) = z • (1 : Link)) :
    ∃ W : SpecialUnitary, closedTriangle U V = z • closedTriangle 1 W := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hkV : z ^ 3 = (V : Link).det := hdet.trans (Matrix.mem_specialUnitaryGroup_iff.mp V.2).2.symm
  have hV : (V : Link)ᴴ * (V : Link) = (↑(‖z‖ ^ 2) : ℂ) • (1 : Link) := by
    simp [hz, Core.su_conjTranspose_mul_self V]
  let W : SpecialUnitary := ⟨z⁻¹ • (V : Link), normalization_su hkV hz0 hV⟩
  have hW : (W : Link) = z⁻¹ • (V : Link) := rfl
  have hconj : star z * z = 1 := by
    change (starRingEnd ℂ) z * z = 1
    rw [Complex.conj_mul', hz]
    norm_num
  have hstar : star z = z⁻¹ := eq_inv_of_mul_eq_one_left hconj
  have hstarInv : star z⁻¹ = z := by rw [star_inv₀, hstar, inv_inv]
  have hsquare : star z = z * z := by
    apply mul_right_cancel₀ hz0
    rw [hconj, ← pow_two, ← pow_succ, hdet]
  refine ⟨W, ?_⟩
  apply Core.ext_block
  intro i
  fin_cases i
  · change (1 / 3 : ℂ) • (U : Link) = z • ((1 / 3 : ℂ) • (1 : Link))
    rw [hU, smul_smul, smul_smul, mul_comm (1 / 3 : ℂ) z]
  · change (1 / 3 : ℂ) • (V : Link) = z • ((1 / 3 : ℂ) • (W : Link))
    rw [hW, smul_smul, smul_smul, mul_comm z (1 / 3 : ℂ), mul_assoc,
      mul_inv_cancel₀ hz0, mul_one]
  · change (1 / 3 : ℂ) • ((U : Link) * (V : Link))ᴴ =
        z • ((1 / 3 : ℂ) • ((1 : Link) * (W : Link))ᴴ)
    rw [hU, hW, Matrix.smul_mul, one_mul, one_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hstarInv, hsquare]
    simp only [smul_smul]
    congr 1
    ring

/-- `rem:two-operations`. The two equality sets meet in the rays of reference states
whose first link is the identity. -/
theorem triangle_two_operations {x : Space 3 3} (hx : ‖x‖ = 1) (hzero : rDet x = 0) :
    (rDet (x - (2 * ⟪e0, x⟫_ℂ) • e0) = 16 / 135 ∧ rDet (reverseFirst x) = 16 / 135) ↔
      ∃ (ζ : ℂ) (V : SpecialUnitary), ‖ζ‖ = 1 ∧ x = ζ • closedTriangle 1 V := by
  have hc := (Triangle.isCoherent_iff x).mpr ⟨hx, qMap_zero_of_rDet_zero hzero⟩
  constructor
  · rintro ⟨hreflect, hwhole⟩
    obtain ⟨ζ, U, V, hζ, rfl⟩ := (triangle_recovery hx hzero).2.mp hwhole
    have htrace := (overlap_closedTriangle hζ U V).mp
      ((Measure.rDet_reflection_e0_eq_iff hc).mp hreflect)
    obtain ⟨z, hz, hdet, hU⟩ := trace_sat_scalar U htrace
    obtain ⟨W, hW⟩ := rephase_closedTriangle (V := V) hz hdet hU
    exact ⟨ζ * z, W, by simp [hζ, hz], by rw [hW, smul_smul]⟩
  · rintro ⟨ζ, V, hζ, rfl⟩
    refine ⟨(Measure.rDet_reflection_e0_eq_iff hc).mpr
      ((overlap_closedTriangle hζ 1 V).mpr ?_), (triangle_recovery hx hzero).2.mpr
      ⟨ζ, 1, V, hζ, rfl⟩⟩
    change ‖(1 : Link).trace‖ = 3
    simp [Matrix.trace_one]

end QuantumLoops.Recovery
