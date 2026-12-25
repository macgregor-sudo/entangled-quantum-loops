/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Spin.Representative
public import QuantumLoops.SquarePhase.Transport
public import QuantumLoops.LinkSign.Square

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Matrix
open Challenge.EntangledLoops QuantumLoops.Core QuantumLoops.Square QuantumLoops.SquarePhase

namespace QuantumLoops.Spin

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin 2) ℂ

private theorem frame_pair (U V W : SU) (A B : Mat) :
    ((U : Mat) * A * star (V : Mat)) * ((V : Mat) * B * star (W : Mat)) =
      (U : Mat) * (A * B) * star (W : Mat) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star (V : Mat)) (V : Mat), su_star_mul_self, Matrix.one_mul]

private theorem adjugate_star_su (U : SU) : (star (U : Mat)).adjugate = (U : Mat) := by
  rw [← adjugate_eq_star_of_mem_specialUnitaryGroup U.2, Matrix.adjugate_adjugate']
  simp

private theorem frame_pair_adjugate (U V : SU) (A : Mat) :
    ((U : Mat) * A * star (V : Mat)).adjugate =
      (V : Mat) * A.adjugate * star (U : Mat) := by
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, adjugate_star_su,
    adjugate_eq_star_of_mem_specialUnitaryGroup U.2, Matrix.mul_assoc]

/-- Site frames transform the two product differences `P`, `R` on the two sides and leave `ρ₁`, `ρ₂`
unchanged. -/
theorem square_frameAction_forms (g : Frames 4 2) (x : Space 4 2) :
    pForm (frameAction g x) = (g 0 : Mat) * pForm x * star (g 2 : Mat) ∧
    rForm (frameAction g x) = (g 1 : Mat) * rForm x * star (g 3 : Mat) ∧
    rho1 (frameAction g x) = rho1 x ∧ rho2 (frameAction g x) = rho2 x := by
  have hdet (i : Fin 4) : (block (frameAction g x) i).det = (block x i).det := by
    have hU : (g i : Mat).det = 1 := (g i).2.2
    have hstar : (star (g (finRotate 4 i) : Mat)).det = 1 := ((g (finRotate 4 i))⁻¹).2.2
    rw [block_frameAction, Matrix.det_mul, Matrix.det_mul, hU, hstar, one_mul, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pForm, block_frameAction, finRotate_four_zero, finRotate_four_one,
      finRotate_four_two, finRotate_four_three, frame_pair, frame_pair_adjugate]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  · simp only [rForm, block_frameAction, finRotate_four_zero, finRotate_four_one,
      finRotate_four_two, finRotate_four_three, frame_pair, frame_pair_adjugate]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  · simp only [rho1, hdet]
  · simp only [rho2, hdet]

private theorem frob_su_left_right (U V : SU) (M : Mat) :
    frob ((U : Mat) * M * star (V : Mat)) = frob M := by
  rw [frob_eq_re_trace, frob_eq_re_trace]
  have h : star ((U : Mat) * M * star (V : Mat)) * ((U : Mat) * M * star (V : Mat)) =
      (V : Mat) * (star M * M) * star (V : Mat) := by
    simp only [star_mul, star_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Mat)) (U : Mat), su_star_mul_self, Matrix.one_mul]
  rw [h, Matrix.trace_mul_comm ((V : Mat) * (star M * M)) (star (V : Mat)),
    ← Matrix.mul_assoc, su_star_mul_self, Matrix.one_mul]

theorem square_frameAction_detection (g : Frames 4 2) (x : Space 4 2) :
    detectionProbability Pi10 (frameAction g x) = detectionProbability Pi10 x := by
  obtain ⟨hP, hR, h₁, h₂⟩ := square_frameAction_forms g x
  rw [detectionProbability_Pi10, detectionProbability_Pi10, hP, hR, h₁, h₂,
    frob_su_left_right, frob_su_left_right]

/-- The unit vector supported on the first link whose block there is `V/√2`. -/
def alignedSquareAxis (V : SU) : Space 4 2 :=
  ofBlocks ![((Real.sqrt 2 : ℂ)⁻¹) • (V : Mat), 0, 0, 0]

theorem frameAction_xStar_eq_alignedSquareAxis (g : Frames 4 2) :
    frameAction g xStar = alignedSquareAxis (linkSU g 0) := by
  apply Core.ext_block
  intro i
  fin_cases i <;> simp [block_frameAction, xStar, alignedSquareAxis, Core.block_ofBlocks,
    linkSU, Submonoid.coe_mul]
  rfl

/-- Changing only the first site frame carries `x⋆` to the unit vector supported on the first link
with block `V/√2`. -/
theorem firstSite_frameAction_xStar (V : SU) :
    frameAction (![V, 1, 1, 1] : Frames 4 2) xStar = alignedSquareAxis V := by
  rw [frameAction_xStar_eq_alignedSquareAxis]
  have hV : linkSU (![V, 1, 1, 1] : Frames 4 2) 0 = V := by simp [linkSU]
  rw [hV]

theorem alignedSquareAxis_unit_maximum (V : SU) :
    ‖alignedSquareAxis V‖ = 1 ∧ detectionProbability Pi10 (alignedSquareAxis V) = 1 / 8 := by
  have hx := quoted_rem_sq_sphere_orbit_converse
    (V := LinearIsometryEquiv.refl ℂ (Space 4 2)) refl_mem_tenFormSymmetries
  rw [← firstSite_frameAction_xStar V, (frameAction _).norm_map, square_frameAction_detection]
  exact hx

/-- On a reference state of the square with first link `V`, reflection along `alignedSquareAxis V`
is the reversal of that link. -/
theorem refState_alignedSquareAxis (g : Frames 4 2) :
    ‖⟪alignedSquareAxis (linkSU g 0), refState g⟫_ℂ‖ ^ 2 = 1 / 4 ∧
    reflect (alignedSquareAxis (linkSU g 0)) (refState g) = revState 0 g ∧
    detectionProbability Pi10 (reflect (alignedSquareAxis (linkSU g 0)) (refState g)) = 1 / 8 := by
  have hbase : reflect xStar (refState (1 : Frames 4 2)) = revState 0 1 := by
    exact refState_reflect_eq_reversal_of_first_link_identity 1 (by simp [linkSU])
  have hmap := reflect_map (frameAction g) xStar (refState (1 : Frames 4 2))
  rw [hbase, frameAction_revState, frameAction_refState, mul_one,
    frameAction_xStar_eq_alignedSquareAxis] at hmap
  refine ⟨?_, hmap.symm, ?_⟩
  · rw [← frameAction_xStar_eq_alignedSquareAxis, refState_eq_frameAction g,
      (frameAction g).inner_map_map]
    change ‖⟪xStar, identityClosedSquare⟫_ℂ‖ ^ 2 = 1 / 4
    rw [Complex.sq_norm, identityClosedSquare_overlap]
  · rw [← hmap]
    exact detectionProbability_revState_of_le Pi8_le_Pi10 Pi10_le_Pi11 0 g

private theorem loopScale_ne_zero' : loopScale ≠ 0 := by
  intro h
  have hsq := loopScale_mul_self
  norm_num [h] at hsq

/-- Reflection along `x⋆` is reversal of the first link exactly for the two scalar special
unitary first links. -/
theorem refState_fixed_axis_reflect_eq_reversal_iff (g : Frames 4 2) :
    reflect xStar (refState g) = revState 0 g ↔
      (linkSU g 0 : Mat) = 1 ∨ (linkSU g 0 : Mat) = -1 := by
  constructor
  · intro h
    let V : Mat := linkSU g 0
    let q : ℂ := (2 * ⟪xStar, refState g⟫_ℂ) * ((Real.sqrt 2 : ℂ)⁻¹)
    have hb := congrArg (fun x => block x 0) h
    have hx : block xStar 0 = ((Real.sqrt 2 : ℂ)⁻¹) • (1 : Mat) := rfl
    simp only [reflect, Core.block_sub, Core.block_smul] at hb
    rw [hx, smul_smul] at hb
    change block (refState g) 0 - q • (1 : Mat) = block (revState 0 g) 0 at hb
    rw [Square.refState_eq, Square.revState_eq, Core.block_ofBlocks, Core.block_ofBlocks] at hb
    change loopScale • V - q • (1 : Mat) = (loopScale * -1) • V at hb
    have hscalar : (2 * loopScale) • V = q • (1 : Mat) := by
      have hb' := sub_eq_iff_eq_add.mp hb
      calc
        _ = loopScale • V - (loopScale * -1) • V := by module
        _ = _ := by rw [hb']; abel
    let c : ℂ := (2 * loopScale)⁻¹ * q
    have hc : V = c • (1 : Mat) := by
      have h := congrArg (fun a : Mat => (2 * loopScale)⁻¹ • a) hscalar
      have hk : (2 : ℂ) * loopScale ≠ 0 := mul_ne_zero (by norm_num) loopScale_ne_zero'
      simpa only [smul_smul, inv_mul_cancel₀ hk,
        one_smul] using h
    have hd : V.det = 1 := (linkSU g 0).2.2
    rw [hc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hd
    have hor : c = 1 ∨ c = -1 := by
      have hh : (c - 1) * (c + 1) = 0 := by linear_combination hd
      rcases mul_eq_zero.mp hh with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    change V = 1 ∨ V = -1
    rcases hor with h | h
    · exact Or.inl (by simp [hc, h])
    · exact Or.inr (by simp [hc, h])
  · rintro (h | h)
    · exact refState_reflect_eq_reversal_of_first_link_identity g h
    · exact refState_reflect_eq_reversal_of_first_link_neg_identity g h

/-- The same alignment claim written for four special unitary links with ordered product `I`. -/
theorem loopState_alignedSquareAxis (V : Fin 4 → SU)
    (hV : (List.ofFn fun i => (V i : Mat)).prod = 1) :
    ‖⟪alignedSquareAxis (V 0), loopState V⟫_ℂ‖ ^ 2 = 1 / 4 ∧
      reflect (alignedSquareAxis (V 0)) (loopState V) =
        QuantumLoops.LinkSign.reverseSquareLink 0 (loopState V) ∧
      detectionProbability Pi10 (reflect (alignedSquareAxis (V 0)) (loopState V)) = 1 / 8 := by
  obtain ⟨g, hg⟩ := (refState_iff_links (loopState V)).mpr ⟨V, hV, rfl⟩
  have hlinks (i : Fin 4) : linkSU g i = V i := by
    have he := congrArg (fun x => block x i) hg
    rw [Square.loopState_eq, Square.refState_eq, Core.block_ofBlocks, Core.block_ofBlocks] at he
    exact Subtype.ext ((smul_right_injective _ loopScale_ne_zero') he.symm)
  have hrev : QuantumLoops.LinkSign.reverseSquareLink 0 (refState g) = revState 0 g := by
    apply Core.ext_block
    intro i
    rw [QuantumLoops.LinkSign.reverseSquareLink, Core.block_ofBlocks,
      Square.revState_eq, Core.block_ofBlocks]
    have hb : block (refState g) i = loopScale • (linkSU g i : Mat) := by
      rw [Square.refState_eq, Core.block_ofBlocks]
    rw [hb]
    by_cases hi : i = 0 <;> simp [hi, neg_smul]
  rw [hg, hrev, ← hlinks 0]
  exact refState_alignedSquareAxis g

/-- The traceless link D = diag(i, −i) belongs to SU(2). -/
def squareTracelessLink : SU := by
  let D : Mat := Matrix.diagonal ![Complex.I, -Complex.I]
  refine ⟨D, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
  · apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Complex.I_mul_I]
  · simp [D, Complex.I_mul_I]

theorem squareTracelessLink_trace : (squareTracelessLink : Mat).trace = 0 := by
  simp [squareTracelessLink]

/-- A reference frame whose links are D, D†, I, I. -/
def squareZeroOverlapFrame : Frames 4 2 := ![1, squareTracelessLink⁻¹, 1, 1]

theorem squareZeroOverlapFrame_blocks :
    refState squareZeroOverlapFrame = ofBlocks
      ![loopScale • (squareTracelessLink : Mat), loopScale • star (squareTracelessLink : Mat),
        loopScale • (1 : Mat), loopScale • (1 : Mat)] := by
  rw [Square.refState_eq]
  congr 1
  funext i
  fin_cases i <;> simp [squareZeroOverlapFrame, linkSU]
  rfl

theorem squareZeroOverlapFrame_overlap : ‖⟪xStar, refState squareZeroOverlapFrame⟫_ℂ‖ ^ 2 = 0 := by
  rw [refState_xStar_overlap]
  have h : linkSU squareZeroOverlapFrame 0 = squareTracelessLink := by
    simp [linkSU, squareZeroOverlapFrame]
  rw [h, squareTracelessLink_trace]
  norm_num

/-- The normalized real-diagonal example with unequal absolute diagonal entries cannot
be a scalar multiple of a reference state of the square. -/
theorem diagonalSquareState_not_smul_refState (s t : ℝ) (hne : |s| ≠ |t|) :
    ¬ ∃ (z : ℂ) (g : Frames 4 2),
      QuantumLoops.LinkSign.diagonalSquareState s t = z • refState g := by
  rintro ⟨z, g, h⟩
  let d := 2 * Real.sqrt (s ^ 2 + t ^ 2)
  have hd : d ≠ 0 := by
    have hst : ¬ (s = 0 ∧ t = 0) := by rintro ⟨rfl, rfl⟩; exact hne rfl
    have hp : 0 < s ^ 2 + t ^ 2 := by
      rcases not_and_or.mp hst with hs | ht
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg t)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_ne_zero ht)
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hp).ne'
  let M := block (QuantumLoops.LinkSign.diagonalSquareState s t) 0
  have hM : M = (z * loopScale) • (linkSU g 0 : Mat) := by
    change block (QuantumLoops.LinkSign.diagonalSquareState s t) 0 = _
    rw [h, Core.block_smul, Square.refState_eq, Core.block_ofBlocks, smul_smul]
  have hGram : star M * M = (star (z * loopScale) * (z * loopScale)) • (1 : Mat) := by
    rw [hM, star_smul, smul_mul_smul_comm, su_star_mul_self]
  have hdiag : (star M * M) 0 0 = (star M * M) 1 1 := by
    rw [hGram]
    simp
  have hm : M = Matrix.diagonal ![((s / d : ℝ) : ℂ), ((t / d : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, d, QuantumLoops.LinkSign.diagonalSquareState, QuantumLoops.LinkSign.diagonalTuple,
        Core.block_ofBlocks]
  rw [hm] at hdiag
  have hsquares : (s / d) ^ 2 = (t / d) ^ 2 := by
    have hh : ((s / d : ℝ) : ℂ) * ((s / d : ℝ) : ℂ) =
        ((t / d : ℝ) : ℂ) * ((t / d : ℝ) : ℂ) := by
      simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Complex.star_def, show (1 : Fin 2) ≠ 0 by decide] using hdiag
    have hr : (s / d) * (s / d) = (t / d) * (t / d) := by exact_mod_cast hh
    simpa only [pow_two] using hr
  have habs : |s / d| = |t / d| :=
    (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simpa only [sq_abs] using hsquares)
  rw [abs_div, abs_div] at habs
  field_simp [abs_ne_zero.mpr hd] at habs
  exact hne habs

theorem diagonalSquareState_not_smul_closedLoop (s t : ℝ) (hne : |s| ≠ |t|) :
    ¬ ∃ (z : ℂ) (V : Fin 4 → SU), (List.ofFn fun i => (V i : Mat)).prod = 1 ∧
      QuantumLoops.LinkSign.diagonalSquareState s t = z • loopState V := by
  rintro ⟨z, V, hV, hz⟩
  obtain ⟨g, hg⟩ := (refState_iff_links (loopState V)).mpr ⟨V, hV, rfl⟩
  exact diagonalSquareState_not_smul_refState s t hne ⟨z, g, hg ▸ hz⟩

end QuantumLoops.Spin
