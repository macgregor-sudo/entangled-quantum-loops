/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Loops.Phases
public import QuantumLoops.Triangle.Q

/-!
# The triangle under a determinant tolerance (`note:tolerance`)

Frames `g ∈ U(3)³` are *within the tolerance `φ`*, the half-width of the arc of determinants, if
their determinants are `e^{iθ_ℓ}` with `θ_ℓ ∈ [θ − φ, θ + φ]` for some `θ` (`DetAdmissible`). Their
states `ψ₀(g)` and the reversed states are given by the same formulas as for special unitary frames
(`refStateU`, `revStateU`).

* `arc_annihilates`: for any `φ > 0`, a `k`-copy operator annihilating `ψ₀(g)^{⊗k}` for every `g`
  within the tolerance `φ` annihilates `(revState i g)^{⊗k}` for every `g ∈ SU(3)³` and every link
  `i`. The vector `y(w) = (V₁, V₂, w V₃)/3` (with `w` on link `i`) has `E y(w)^{⊗k}` polynomial in
  `w`; frames `(U₁, zU₂, z²U₃)` within the tolerance give `ψ₀ = z⁻¹ y(z³)`, so the polynomial
  vanishes on an arc of the unit circle, hence identically, and `w = −1` gives the reversed state.
* `robust_extrema`, not stated in the paper: for `0 ≤ φ < π/4` and frames within the tolerance `φ`,
  the largest detection probability `r = rDet` of `Π₂₇` on the states `ψ₀(g)` is `(16/135) sin² φ`
  and the least on reversed states is `(16/135) cos² φ`, both attained by determinants
  `e^{iφ}, e^{iφ}, e^{−iφ}`.

These bounds use the identity `r(x) = (2/5)‖q(x)‖²` of `thm:optimal` (`rDet_eq`),
the value of `‖q‖²` on states with signed link blocks and trigonometric bounds.

## Conventions

Links are indexed by `Fin 3`. Reversal of the first link is `revStateU 0`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops QuantumLoops.Core QuantumLoops.Loops

namespace QuantumLoops.Triangle

/-- Frames `g ∈ U(d)^m` are within the tolerance `φ`, the half-width of the arc of
determinants, if their determinants are `e^{iθ_ℓ}` with every `θ_ℓ ∈ [θ − φ, θ + φ]` for one
common `θ`. -/
def DetAdmissible {m d : ℕ} (φ : ℝ) (g : UFrames m d) : Prop :=
  ∃ θ : ℝ, ∀ l, ∃ θl ∈ Set.Icc (θ - φ) (θ + φ),
    (g l : Matrix (Fin d) (Fin d) ℂ).det = Complex.exp (θl * Complex.I)

/-- Special unitary frames, viewed in `U(d)^m`. -/
def toUFrames {m d : ℕ} (g : Frames m d) : UFrames m d :=
  fun l => ⟨(g l : Matrix (Fin d) (Fin d) ℂ), (Matrix.mem_specialUnitaryGroup_iff.mp (g l).2).1⟩

/-- Special unitary frames are within every tolerance `φ ≥ 0`. -/
theorem detAdmissible_toUFrames {m d : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (g : Frames m d) :
    DetAdmissible φ (toUFrames g) := by
  refine ⟨0, fun l => ⟨0, ⟨by linarith, by linarith⟩, ?_⟩⟩
  simp [toUFrames, (Matrix.mem_specialUnitaryGroup_iff.mp (g l).2).2]

/-- The reference state of special unitary frames is `refStateU` of the same frames in `U(d)^m`. -/
theorem refStateU_toUFrames {m d : ℕ} (g : Frames m d) : refStateU (toUFrames g) = refState g := rfl

/-- The reversed states of special unitary frames are those of the same frames in `U(d)^m`. -/
theorem revStateU_toUFrames {m d : ℕ} (i : Fin m) (g : Frames m d) :
    revStateU i (toUFrames g) = revState i g := rfl

/-! ## Annihilation on an arc of determinants (`note:tolerance`) -/

/-- A polynomial identity: if `E (a + w b)^{⊗k}` vanishes for infinitely many `w`, it vanishes for
every `w` (each coordinate is a polynomial in `w`). -/
private theorem apply_tpow_eq_zero_of_infinite {k : ℕ} (E : Op 3 3 k) (a b : Space 3 3)
    {S : Set ℂ} (hS : S.Infinite) (h : ∀ w ∈ S, E (tpow k (a + w • b)) = 0) (w : ℂ) :
    E (tpow k (a + w • b)) = 0 := by
  ext κ
  -- the coordinate `κ` of `E (a + w b)^{⊗k}` as a polynomial in `w`
  set P : Polynomial ℂ := ∑ ι : Fin k → Idx 3 3,
    Polynomial.C ((E (EuclideanSpace.single ι 1)) κ) *
      ∏ j, (Polynomial.C (a (ι j)) + Polynomial.C (b (ι j)) * Polynomial.X) with hP
  have hev : ∀ w : ℂ, P.eval w = (E (tpow k (a + w • b))) κ := by
    intro w
    have hv := ((EuclideanSpace.basisFun (Fin k → Idx 3 3) ℂ).sum_repr (tpow k (a + w • b))).symm
    have hE' : E (tpow k (a + w • b)) =
        ∑ ι, (tpow k (a + w • b) ι) • E (EuclideanSpace.single ι 1) := by
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    rw [hE', hP, Polynomial.eval_finsetSum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ι _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X, smul_eq_mul, tpow_apply,
      PiLp.add_apply, PiLp.smul_apply]
    ring_nf
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P (hS.mono fun w hw => ?_)
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hev, h w hw, PiLp.zero_apply]
  rw [← hev, hP0, Polynomial.eval_zero]
  rfl

/-- Points `e^{it}`, `0 < t < ε`, form an infinite set for `ε > 0`. -/
private theorem infinite_arc {ε : ℝ} (hε : 0 < ε) :
    ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Ioo 0 (min ε Real.pi)).Infinite := by
  refine (Set.Ioo_infinite (lt_min hε Real.pi_pos)).image fun t ht s hs hts => ?_
  have h := congrArg Complex.re hts
  simp only [Complex.exp_ofReal_mul_I_re] at h
  exact Real.injOn_cos ⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩
    ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩ h

/-- A unit scalar times a unitary matrix is unitary. -/
private theorem smul_mem_unitaryGroup {d : ℕ} {z : ℂ} (hz : ‖z‖ = 1)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    z • U ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm,
    Matrix.mem_unitaryGroup_iff.mp hU]
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

/-- The cyclic successor on three sites. -/
private theorem finRotate_three_zero : finRotate 3 0 = 1 := by decide
private theorem finRotate_three_one : finRotate 3 1 = 2 := by decide
private theorem finRotate_three_two : finRotate 3 2 = 0 := by decide

/-- The phase pattern `c` of the frames `(U_ℓ z^{cℓ})` within the tolerance: `2` on site `i`, `0` on
the next site, `1` on the last; the link blocks then get `z²` on link `i` and `z⁻¹` elsewhere. -/
private def arcExp (i l : Fin 3) : ℕ := if l = i then 2 else if l = finRotate 3 i then 0 else 1

private theorem arcExp_le (i l : Fin 3) : arcExp i l ≤ 2 := by
  unfold arcExp; split_ifs <;> omega

private theorem arc_scalar (i l : Fin 3) {z : ℂ} (hz : z ≠ 0) :
    z ^ arcExp i l * z⁻¹ ^ arcExp i (finRotate 3 l) = if l = i then z⁻¹ * z ^ 3 else z⁻¹ := by
  fin_cases i <;> fin_cases l <;> simp [arcExp] <;> field_simp

/-- `note:tolerance` on the triangle. Fix a tolerance `φ > 0` (no upper bound). A `k`-copy operator
`E` that annihilates `ψ₀(g)^{⊗k}` for every `g ∈ U(3)³` within the tolerance annihilates
`(revState i g)^{⊗k}` for every `g ∈ SU(3)³` and every link `i`. No positivity of `E` and no
condition on `k` is needed. -/
theorem arc_annihilates {k : ℕ} {φ : ℝ} (hφ : 0 < φ) (E : Op 3 3 k)
    (hE : ∀ g : UFrames 3 3, DetAdmissible φ g → E (tpow k (refStateU g)) = 0)
    (i : Fin 3) (g : Frames 3 3) : E (tpow k (revState i g)) = 0 := by
  -- `y(w) = a + w b`: the links of `ψ₀(g)` with `w` on link `i`
  set a : Space 3 3 := ((Real.sqrt (((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) : ℂ)⁻¹) •
    ofBlocks (fun l => if l = i then 0 else link g l) with ha
  set b : Space 3 3 := ((Real.sqrt (((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) : ℂ)⁻¹) •
    ofBlocks (fun l => if l = i then link g l else 0) with hb
  have hrev : revState i g = a + (-1 : ℂ) • b := by
    ext ⟨l, r, s⟩
    simp only [revState, ha, hb, ofBlocks, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  -- on the arc `w = e^{it}`, `0 < t < min φ π`, `y(w)` is a phase times a state `ψ₀(g)` with `g`
  -- within the tolerance
  have key : ∀ w ∈ (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Ioo 0 (min φ Real.pi),
      E (tpow k (a + w • b)) = 0 := by
    rintro _ ⟨t, ht, rfl⟩
    have htφ : t ≤ φ := ht.2.le.trans (min_le_left _ _)
    set z : ℂ := Complex.exp (((t / 3 : ℝ) : ℂ) * Complex.I) with hzdef
    have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have hz3 : z ^ 3 = Complex.exp (t * Complex.I) := by
      rw [hzdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hstar : star z = z⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz1]; simp
    have hzc : ∀ c : ℕ, ‖z ^ c‖ = 1 := fun c => by rw [norm_pow, hz1, one_pow]
    -- the frames `(z^{cℓ} U_ℓ)` within the tolerance
    let gz : UFrames 3 3 := fun l => ⟨z ^ arcExp i l • (g l : Matrix (Fin 3) (Fin 3) ℂ),
      smul_mem_unitaryGroup (hzc _) (Matrix.mem_specialUnitaryGroup_iff.mp (g l).2).1⟩
    have hadm : DetAdmissible φ gz := by
      refine ⟨t, fun l => ⟨arcExp i l * t, ⟨?_, ?_⟩, ?_⟩⟩
      · have : (0 : ℝ) ≤ arcExp i l * t := mul_nonneg (Nat.cast_nonneg _) ht.1.le
        linarith
      · have h2 : (arcExp i l : ℝ) ≤ 2 := by exact_mod_cast arcExp_le i l
        nlinarith [ht.1]
      · simp only [gz, Matrix.det_smul, Fintype.card_fin,
          (Matrix.mem_specialUnitaryGroup_iff.mp (g l).2).2, mul_one]
        rw [← pow_mul, mul_comm, pow_mul, hz3, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
    have hlink : ∀ l, linkU gz l = (if l = i then z⁻¹ * z ^ 3 else z⁻¹) • link g l := by
      intro l
      simp only [linkU, link, gz]
      rw [star_smul, smul_mul_smul_comm, star_pow, hstar, arc_scalar i l hz0]
    have href : refStateU gz = z⁻¹ • (a + z ^ 3 • b) := by
      ext ⟨l, r, s⟩
      simp only [refStateU, hlink, ha, hb, ofBlocks, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.smul_apply]
      split_ifs <;> simp only [Matrix.zero_apply] <;> ring
    have h := hE gz hadm
    rw [href, tpow_smul, map_smul] at h
    show E (tpow k (a + Complex.exp (t * Complex.I) • b)) = 0
    rw [← hz3]
    exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (inv_ne_zero hz0))
  rw [hrev]
  exact apply_tpow_eq_zero_of_infinite E a b (infinite_arc hφ) key (-1)

/-- Conclusion on power: an operator as in `arc_annihilates` has detection probability zero on every
reversed state of special unitary frames, which are within the tolerance
(`detAdmissible_toUFrames`), so its power is zero. -/
theorem arc_power_zero {k : ℕ} {φ : ℝ} (hφ : 0 < φ) (E : Op 3 3 k)
    (hE : ∀ g : UFrames 3 3, DetAdmissible φ g → E (tpow k (refStateU g)) = 0) :
    (∀ (g : Frames 3 3) (i : Fin 3), detectionProbability E (revState i g) = 0) ∧ power E = 0 := by
  have h : ∀ (g : Frames 3 3) (i : Fin 3), detectionProbability E (revState i g) = 0 := by
    intro g i
    simp [detectionProbability, arc_annihilates hφ E hE i g]
  exact ⟨h, by simp only [power, h]; simp⟩

/-! ## Bounds for frames within the tolerance -/

/-! ### The squared norm of `q` on states with signed link blocks -/

/-- A `3 × 3` unitary has Frobenius norm squared `3`, so `∑ |(cW)_{rs}|² = 3|c|²`. -/
private theorem sum_norm_sq_smul_unitary {W : Matrix (Fin 3) (Fin 3) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) (c : ℂ) :
    ∑ r, ∑ s, ‖(c • W) r s‖ ^ 2 = ‖c‖ ^ 2 * 3 := by
  -- the columns of `W` are unit vectors
  have hcol : ∀ s, ∑ r, ‖W r s‖ ^ 2 = 1 := by
    intro s
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hW) s) s
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
    have h' : (∑ r, ((‖W r s‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      rw [← h]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    exact_mod_cast h'
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hcol]
  simp

/-- For a unitary `W`, `adj W = det W · W†`. -/
private theorem adjugate_of_unitary {W : Matrix (Fin 3) (Fin 3) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) : W.adjugate = W.det • star W := by
  calc W.adjugate = (star W * W) * W.adjugate := by
        rw [Matrix.mem_unitaryGroup_iff'.mp hW, one_mul]
    _ = star W * (W * W.adjugate) := by rw [Matrix.mul_assoc]
    _ = W.det • star W := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]

/-- One block of `q` on signed unitary blocks: if `W₁W₂ = W₀†`, then
`adj(p₀W₀) − (p₁W₁)(p₂W₂) = (p₀² det W₀ − p₁p₂) W₀†`. -/
private theorem q_block {W₀ W₁ W₂ : Matrix (Fin 3) (Fin 3) ℂ}
    (hW : W₀ ∈ Matrix.unitaryGroup (Fin 3) ℂ) (h12 : W₁ * W₂ = star W₀) (p₀ p₁ p₂ : ℂ) :
    (p₀ • W₀).adjugate - (p₁ • W₁) * (p₂ • W₂) = (p₀ ^ 2 * W₀.det - p₁ * p₂) • star W₀ := by
  rw [Matrix.adjugate_smul, Fintype.card_fin, adjugate_of_unitary hW, smul_mul_smul_comm, h12,
    smul_smul, ← sub_smul]

/-- `|e^{iα} − σ|² = 2 − 2σ cos α` for `σ = ±1`. -/
private theorem norm_sq_exp_sub (α σ : ℝ) (hσ : σ ^ 2 = 1) :
    ‖Complex.exp (α * Complex.I) - σ‖ ^ 2 = 2 - 2 * σ * Real.cos α := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq α]

/-- The determinant of a link block: `det(U_ℓ U_{ℓ+1}†) = e^{i(θ_ℓ − θ_{ℓ+1})}`. -/
private theorem det_link {A B : Matrix (Fin 3) (Fin 3) ℂ} {θa θb : ℝ}
    (ha : A.det = Complex.exp (θa * Complex.I)) (hb : B.det = Complex.exp (θb * Complex.I)) :
    (A * star B).det = Complex.exp (((θa - θb : ℝ) : ℂ) * Complex.I) := by
  rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, ha, hb,
    Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [Complex.conj_ofReal]
  ring

/-- The squared norm of `q` on the state with signed link blocks `sₗ (U_ℓU_{ℓ+1}†)/3`,
`sₗ = ±1`, for unitary frames with determinants `e^{iθₗ}`:
`‖q‖² = (1/27) ∑_ℓ (2 − 2 s_{ℓ+1}s_{ℓ+2} cos(θ_ℓ − θ_{ℓ+1}))`. -/
private theorem norm_sq_qMap_signed (g : UFrames 3 3) (θ : Fin 3 → ℝ)
    (hθ : ∀ l, (g l : Matrix (Fin 3) (Fin 3) ℂ).det = Complex.exp (θ l * Complex.I))
    (s : Fin 3 → ℝ) (hs : ∀ l, s l ^ 2 = 1) :
    ‖qMap (((Real.sqrt (((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) : ℂ)⁻¹) •
        ofBlocks (fun l => (s l : ℂ) • linkU g l))‖ ^ 2 =
      1 / 27 * ((2 - 2 * (s 1 * s 2) * Real.cos (θ 0 - θ 1)) +
        (2 - 2 * (s 2 * s 0) * Real.cos (θ 1 - θ 2)) +
        (2 - 2 * (s 0 * s 1) * Real.cos (θ 2 - θ 0))) := by
  rw [triangle_norm_const]
  set W := linkU g with hWdef
  have hU : ∀ l, (g l : Matrix (Fin 3) (Fin 3) ℂ) ∈ Matrix.unitaryGroup (Fin 3) ℂ := fun l => (g l).2
  have hWu : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 3) ℂ := fun l =>
    Submonoid.mul_mem _ (hU l) (Unitary.star_mem (hU _))
  have hss : ∀ l, star (g l : Matrix (Fin 3) (Fin 3) ℂ) * (g l : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
    fun l => Matrix.mem_unitaryGroup_iff'.mp (hU l)
  have hW0 : W 0 = (g 0 : Matrix (Fin 3) (Fin 3) ℂ) * star (g 1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    simp [hWdef, linkU]
  have hW1 : W 1 = (g 1 : Matrix (Fin 3) (Fin 3) ℂ) * star (g 2 : Matrix (Fin 3) (Fin 3) ℂ) := by
    simp [hWdef, linkU]
  have hW2 : W 2 = (g 2 : Matrix (Fin 3) (Fin 3) ℂ) * star (g 0 : Matrix (Fin 3) (Fin 3) ℂ) := by
    simp [hWdef, linkU]
  -- the cyclic relations `W_{ℓ+1} W_{ℓ+2} = W_ℓ†`
  have r0 : W 1 * W 2 = star (W 0) := by
    rw [hW0, hW1, hW2, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc (star _),
      hss, Matrix.one_mul]
  have r1 : W 2 * W 0 = star (W 1) := by
    rw [hW0, hW1, hW2, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc (star _),
      hss, Matrix.one_mul]
  have r2 : W 0 * W 1 = star (W 2) := by
    rw [hW0, hW1, hW2, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc (star _),
      hss, Matrix.one_mul]
  have hd0 := det_link (hθ 0) (hθ 1)
  have hd1 := det_link (hθ 1) (hθ 2)
  have hd2 := det_link (hθ 2) (hθ 0)
  rw [← hW0] at hd0; rw [← hW1] at hd1; rw [← hW2] at hd2
  -- blocks of the state and of `q`
  set x := (1 / 3 : ℂ) • ofBlocks (fun l => (s l : ℂ) • W l) with hx
  have hbx : ∀ l, block x l = ((1 / 3 : ℂ) * s l) • W l := by
    intro l; ext r c; simp [hx, block, ofBlocks, mul_assoc]
  have hs' : ∀ l, ((1 / 3 : ℂ) * s l) ^ 2 = 1 / 9 := by
    intro l
    have : ((s l : ℂ)) ^ 2 = 1 := by exact_mod_cast hs l
    rw [mul_pow, this]; norm_num
  have hq : ∀ (a b c : Fin 3), W b * W c = star (W a) →
      (W a).det = Complex.exp ((θ a - θ (finRotate 3 a) : ℝ) * Complex.I) →
      block (qMap x) a = (block x a).adjugate - block x b * block x c →
      ∑ r, ∑ c', ‖block (qMap x) a r c'‖ ^ 2 =
        1 / 27 * (2 - 2 * (s b * s c) * Real.cos (θ a - θ (finRotate 3 a))) := by
    intro a b c hbc hda hblk
    rw [hblk, hbx, hbx, hbx, q_block (hWu a) hbc, hs', hda]
    rw [sum_norm_sq_smul_unitary (Unitary.star_mem (hWu a))]
    have : (1 / 9 : ℂ) * Complex.exp (((θ a - θ (finRotate 3 a) : ℝ) : ℂ) * Complex.I) -
        (1 / 3 * s b) * (1 / 3 * s c) =
        (1 / 9 : ℂ) * (Complex.exp (((θ a - θ (finRotate 3 a) : ℝ) : ℂ) * Complex.I) -
          ((s b * s c : ℝ) : ℂ)) := by push_cast; ring
    rw [this, norm_mul, mul_pow, norm_sq_exp_sub _ _ (by rw [mul_pow, hs, hs]; norm_num)]
    norm_num; ring
  rw [norm_sq_eq_sum_blocks, Fin.sum_univ_three,
    hq 0 1 2 r0 (by rw [finRotate_three_zero]; exact hd0) rfl,
    hq 1 2 0 r1 (by rw [finRotate_three_one]; exact hd1) rfl,
    hq 2 0 1 r2 (by rw [finRotate_three_two]; exact hd2) rfl,
    finRotate_three_zero, finRotate_three_one, finRotate_three_two]
  ring

/-- The state `refStateU g` with signed link blocks, all signs `+1`. -/
private theorem refStateU_eq_signed (g : UFrames 3 3) :
    refStateU g = ((Real.sqrt (((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) : ℂ)⁻¹) •
      ofBlocks (fun l => ((1 : ℝ) : ℂ) • linkU g l) := by
  simp [refStateU]

/-- The reversed state as a state with signed link blocks, sign `−1` on link `i`. -/
private theorem revStateU_eq_signed (i : Fin 3) (g : UFrames 3 3) :
    revStateU i g = ((Real.sqrt (((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) : ℂ)⁻¹) •
      ofBlocks (fun l => (((if l = i then -1 else 1 : ℝ)) : ℂ) • linkU g l) := by
  unfold revStateU
  congr 2
  funext l
  split_ifs <;> simp

/-- Signs `±1` square to one. -/
private theorem sign_sq (i l : Fin 3) : (if l = i then (-1 : ℝ) else 1) ^ 2 = 1 := by
  split_ifs <;> norm_num

/-! ### Trigonometric bounds -/

/-- `1 − cos p ≤ sin p` on `[0, π/2]`. -/
private theorem one_sub_cos_le_sin {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ Real.pi / 2) :
    1 - Real.cos p ≤ Real.sin p := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  nlinarith [Real.sin_sq_add_cos_sq p, mul_nonneg hs hc]

/-- Sorted angles: for `a ≤ b ≤ c` with `c − a ≤ 2φ ≤ π/2`,
`∑ (1 − cos of the three differences) ≤ 4 sin² φ`. -/
private theorem sorted_bound {a b c φ : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hca : c - a ≤ 2 * φ)
    (hφ : φ ≤ Real.pi / 4) :
    (1 - Real.cos (b - a)) + (1 - Real.cos (c - b)) + (1 - Real.cos (c - a)) ≤
      4 * Real.sin φ ^ 2 := by
  set p := b - a with hp
  set q := c - b with hq
  have hpq : c - a = p + q := by ring
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hp1 : p ≤ Real.pi / 2 := by linarith
  have hq1 : q ≤ Real.pi / 2 := by linarith
  have h1 := one_sub_cos_le_sin hp0 hp1
  have h2 := one_sub_cos_le_sin hq0 hq1
  have hprod : (1 - Real.cos p) * (1 - Real.cos q) ≤ Real.sin p * Real.sin q :=
    mul_le_mul h1 h2 (by linarith [Real.cos_le_one q])
      (Real.sin_nonneg_of_nonneg_of_le_pi hp0 (by linarith [Real.pi_pos]))
  have hcos : Real.cos (2 * φ) ≤ Real.cos (c - a) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) hca
  have h2φ : Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 := by
    rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq φ]
  rw [hpq, Real.cos_add] at *
  nlinarith

/-- Three angles in the interval `[θ − φ, θ + φ]`, `φ ≤ π/4`: the cyclic sum of `1 − cos` of their
differences is at most `4 sin² φ`. -/
private theorem cyclic_bound {x y z θ φ : ℝ} (hx : x ∈ Set.Icc (θ - φ) (θ + φ))
    (hy : y ∈ Set.Icc (θ - φ) (θ + φ)) (hz : z ∈ Set.Icc (θ - φ) (θ + φ))
    (hφ : φ ≤ Real.pi / 4) :
    (1 - Real.cos (x - y)) + (1 - Real.cos (y - z)) + (1 - Real.cos (z - x)) ≤
      4 * Real.sin φ ^ 2 := by
  have e : ∀ u v : ℝ, Real.cos (u - v) = Real.cos (v - u) := fun u v => by
    rw [← Real.cos_neg, neg_sub]
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hz1, hz2⟩ := hz
  rcases le_total x y with hxy | hxy <;> rcases le_total y z with hyz | hyz <;>
    rcases le_total x z with hxz | hxz <;>
    first
    | linarith [sorted_bound (a := x) (b := y) (c := z) (by assumption) (by assumption)
        (by linarith) hφ, e x y, e y z, e z x]
    | linarith [sorted_bound (a := x) (b := z) (c := y) (by assumption) (by assumption)
        (by linarith) hφ, e x y, e y z, e z x]
    | linarith [sorted_bound (a := y) (b := x) (c := z) (by assumption) (by assumption)
        (by linarith) hφ, e x y, e y z, e z x]
    | linarith [sorted_bound (a := y) (b := z) (c := x) (by assumption) (by assumption)
        (by linarith) hφ, e x y, e y z, e z x]
    | linarith [sorted_bound (a := z) (b := x) (c := y) (by assumption) (by assumption)
        (by linarith) hφ, e x y, e y z, e z x]
    | linarith [sorted_bound (a := z) (b := y) (c := x) (by assumption) (by assumption)
        (by linarith) hφ, e x y, e y z, e z x]

/-- For `|α| ≤ 2φ ≤ π`, `cos 2φ ≤ cos α`. -/
private theorem cos_two_mul_le {α φ : ℝ} (hα : |α| ≤ 2 * φ) (hφ : φ ≤ Real.pi / 2) :
    Real.cos (2 * φ) ≤ Real.cos α := by
  rw [← Real.cos_abs α]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hα

/-- Two angles in an interval of half-width `φ` differ by at most `2φ`. -/
private theorem abs_sub_le_of_mem {x y θ φ : ℝ} (hx : x ∈ Set.Icc (θ - φ) (θ + φ))
    (hy : y ∈ Set.Icc (θ - φ) (θ + φ)) : |x - y| ≤ 2 * φ := by
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Upper bound: for `φ ≤ π/4` and frames within the tolerance `φ`, the detection probability
of `Π₂₇` on `refStateU g` is at most `(16/135) sin² φ`. -/
theorem robust_upper {φ : ℝ} (hφ : φ ≤ Real.pi / 4)
    (g : UFrames 3 3) (hg : DetAdmissible φ g) :
    rDet (refStateU g) ≤ 16 / 135 * Real.sin φ ^ 2 := by
  obtain ⟨θ, hθ⟩ := hg
  choose θl hθl hdet using hθ
  rw [rDet_eq, refStateU_eq_signed, norm_sq_qMap_signed g θl hdet (fun _ => 1) (fun _ => by norm_num)]
  have := cyclic_bound (hθl 0) (hθl 1) (hθl 2) hφ
  nlinarith

/-- Lower bound: for `φ ≤ π/2` and frames within the tolerance `φ`, the detection probability
of `Π₂₇` on every reversed state is at least `(16/135) cos² φ`. -/
theorem robust_lower {φ : ℝ} (hφ : φ ≤ Real.pi / 2)
    (g : UFrames 3 3) (hg : DetAdmissible φ g) (i : Fin 3) :
    16 / 135 * Real.cos φ ^ 2 ≤ rDet (revStateU i g) := by
  obtain ⟨θ, hθ⟩ := hg
  choose θl hθl hdet using hθ
  rw [rDet_eq, revStateU_eq_signed, norm_sq_qMap_signed g θl hdet _ (fun l => sign_sq i l)]
  have c0 := cos_two_mul_le (abs_sub_le_of_mem (hθl 0) (hθl 1)) hφ
  have c1 := cos_two_mul_le (abs_sub_le_of_mem (hθl 1) (hθl 2)) hφ
  have c2 := cos_two_mul_le (abs_sub_le_of_mem (hθl 2) (hθl 0)) hφ
  have h2φ : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := Real.cos_two_mul φ
  have u0 := Real.cos_le_one (θl 0 - θl 1)
  have u1 := Real.cos_le_one (θl 1 - θl 2)
  have u2 := Real.cos_le_one (θl 2 - θl 0)
  fin_cases i <;> simp <;> nlinarith

/-- Attainment: for `φ ≥ 0`, some frames with determinants `e^{iφ}, e^{iφ}, e^{−iφ}`
are within the tolerance `φ` and attain both values, the second on the first link. -/
theorem robust_attained {φ : ℝ} (hφ : 0 ≤ φ) :
    ∃ g : UFrames 3 3, DetAdmissible φ g ∧
      rDet (refStateU g) = 16 / 135 * Real.sin φ ^ 2 ∧
      rDet (revStateU 0 g) = 16 / 135 * Real.cos φ ^ 2 := by
  -- scalar frames `e^{iφₗ/3} I` with `φₗ = φ, φ, −φ`
  set ph : Fin 3 → ℝ := ![φ, φ, -φ] with hph
  have hmem : ∀ l, Complex.exp (((ph l / 3 : ℝ) : ℂ) * Complex.I) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈
      Matrix.unitaryGroup (Fin 3) ℂ := fun l =>
    smul_mem_unitaryGroup (Complex.norm_exp_ofReal_mul_I _) (Submonoid.one_mem _)
  let g : UFrames 3 3 := fun l => ⟨_, hmem l⟩
  have hdet : ∀ l, (g l : Matrix (Fin 3) (Fin 3) ℂ).det = Complex.exp (ph l * Complex.I) := by
    intro l
    simp only [g, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  refine ⟨g, ⟨0, fun l => ⟨ph l, ?_, hdet l⟩⟩, ?_, ?_⟩
  · fin_cases l <;> simp [hph] <;> linarith
  · rw [rDet_eq, refStateU_eq_signed, norm_sq_qMap_signed g ph hdet (fun _ => 1) (fun _ => by norm_num)]
    have h2φ : Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 := by
      rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq φ]
    simp only [hph, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have e1 : φ - -φ = 2 * φ := by ring
    have e2 : -φ - φ = -(2 * φ) := by ring
    rw [e1, e2, Real.cos_neg, sub_self, Real.cos_zero, h2φ]
    ring
  · rw [rDet_eq, revStateU_eq_signed, norm_sq_qMap_signed g ph hdet _ (fun l => sign_sq 0 l)]
    have h2φ : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := Real.cos_two_mul φ
    simp only [hph, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have e1 : φ - -φ = 2 * φ := by ring
    have e2 : -φ - φ = -(2 * φ) := by ring
    rw [e1, e2, Real.cos_neg, sub_self, Real.cos_zero, h2φ]
    simp
    ring

/-- Detection probability for frames with determinants in an arc. For `0 ≤ φ < π/4`, the largest detection probability of `Π₂₇` on
the states `refStateU g` for frames within the tolerance `φ` is `(16/135) sin² φ` and its least
detection probability on reversed states of such frames is `(16/135) cos² φ`. Not stated in the
paper. -/
theorem robust_extrema {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ : φ < Real.pi / 4) :
    IsGreatest {r | ∃ g : UFrames 3 3, DetAdmissible φ g ∧ r = rDet (refStateU g)}
        (16 / 135 * Real.sin φ ^ 2) ∧
      IsLeast {r | ∃ (g : UFrames 3 3) (i : Fin 3), DetAdmissible φ g ∧ r = rDet (revStateU i g)}
        (16 / 135 * Real.cos φ ^ 2) := by
  have hφ2 : φ ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨g₀, hg₀, h₁, h₂⟩ := robust_attained hφ0
  refine ⟨⟨⟨g₀, hg₀, h₁.symm⟩, ?_⟩, ⟨⟨g₀, 0, hg₀, h₂.symm⟩, ?_⟩⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact robust_upper hφ.le g hg
  · rintro _ ⟨g, i, hg, rfl⟩
    exact robust_lower hφ2 g hg i

end QuantumLoops.Triangle
