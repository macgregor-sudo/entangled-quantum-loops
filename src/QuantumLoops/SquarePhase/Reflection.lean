/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Square.Sphere
public import QuantumLoops.Spin.OctMatrix

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops QuantumLoops.Core QuantumLoops.Square QuantumLoops.Spin

namespace QuantumLoops.SquarePhase

/-- The reflection along the normalized first link `x⋆`, in the hyperplane orthogonal to `x⋆`. -/
def reflectAtXStar (c : Space 4 2) : Space 4 2 := c - (2 * ⟪xStar, c⟫_ℂ) • xStar

/-- Squared overlap `|⟪x⋆, c⟫|²` with the normalized first link `x⋆`. -/
def firstLinkOverlap (c : Space 4 2) : ℝ := ‖⟪xStar, c⟫_ℂ‖ ^ 2

/-- Squared Hilbert norm of the second octonion coordinate. -/
def secondSpinorNormSq (c : Space 4 2) : ℝ := 2 * bryantNormSq (spinorV c)

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private def traceA (c : Space 4 2) : ℂ := block c 0 0 0 + block c 0 1 1

private theorem sqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, sqrt_two_sq, one_div]

private theorem overlap_trace (c : Space 4 2) :
    firstLinkOverlap c = ‖traceA c‖ ^ 2 / 2 := by
  rw [firstLinkOverlap, inner_xStar, ← traceA, norm_mul, mul_pow, ← norm_pow,
    inv_sqrt_two_sq]
  norm_num
  ring

private theorem blocks_reflect (c : Space 4 2) :
    block (reflectAtXStar c) 0 = block c 0 - traceA c • 1 ∧
    block (reflectAtXStar c) 1 = block c 1 ∧
    block (reflectAtXStar c) 2 = block c 2 ∧
    block (reflectAtXStar c) 3 = block c 3 := by
  have htrace : 2 * ⟪xStar, c⟫_ℂ * ((Real.sqrt 2 : ℂ)⁻¹) = traceA c := by
    rw [inner_xStar, ← traceA]
    calc
      _ = 2 * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * traceA c := by ring
      _ = _ := by rw [inv_sqrt_two_sq]; ring
  have h0 : block xStar 0 = ((Real.sqrt 2 : ℂ)⁻¹) • 1 := rfl
  have h1 : block xStar 1 = 0 := rfl
  have h2 : block xStar 2 = 0 := rfl
  have h3 : block xStar 3 = 0 := rfl
  simp [reflectAtXStar, h0, h1, h2, h3, smul_smul, htrace]

private theorem frob_smul (z : ℂ) (A : Mat) : frob (z • A) = ‖z‖ ^ 2 * frob A := by
  simp [frob_fin_two]
  ring

private theorem frob_adjugate (A : Mat) : frob A.adjugate = frob A := by
  simp [frob_fin_two, Matrix.adjugate_fin_two]
  ring

private theorem rho1_reflect (c : Space 4 2) : rho1 (reflectAtXStar c) = rho1 c := by
  rw [rho1, (blocks_reflect c).1, (blocks_reflect c).2.2.1, rho1]
  simp [traceA, Matrix.det_fin_two]
  ring

private theorem pForm_reflect (c : Space 4 2) :
    pForm (reflectAtXStar c) = pForm c - traceA c • block c 1 := by
  simp [pForm, blocks_reflect, sub_mul, sub_right_comm]

private theorem rForm_reflect (c : Space 4 2) :
    rForm (reflectAtXStar c) = rForm c + traceA c • (block c 3).adjugate := by
  rw [rForm, (blocks_reflect c).2.1, (blocks_reflect c).2.2.1, (blocks_reflect c).2.2.2,
    (blocks_reflect c).1, mul_sub, mul_smul_comm, mul_one, rForm]
  have e : ∀ M N : Mat, (M - N).adjugate = M.adjugate - N.adjugate := by
    intro M N
    exact (QuantumLoops.Square.SqSpace.adj2.map_sub M N)
  rw [e, adjugate_smul_two]
  abel

private theorem secondNorm_blocks (c : Space 4 2) :
    secondSpinorNormSq c = frob (block c 1) + frob (block c 3) := by
  rw [secondSpinorNormSq, bryantNormSq]
  change 2 * ((frob (block c 1) + frob (-Complex.I • block c 3)) / 2) = _
  rw [frob_smul, norm_neg, Complex.norm_I]
  ring

theorem reflected_probability (c : Space 4 2) (h0 : Pi10 (tpow 2 c) = 0) :
    detectionProbability Pi10 (reflectAtXStar c) = firstLinkOverlap c * secondSpinorNormSq c := by
  obtain ⟨hP, hR, h₁, h₂⟩ := (pi10_tpow_eq_zero_iff c).mp h0
  have h₂' : rho2 (reflectAtXStar c) = rho2 c := by simp [rho2, blocks_reflect]
  rw [detectionProbability_Pi10, pForm_reflect, rForm_reflect, rho1_reflect, h₂', hP, hR,
    h₁, h₂, overlap_trace, secondNorm_blocks]
  simp [← neg_smul, frob_smul, frob_adjugate]
  ring

private theorem secondNorm_le (c : Space 4 2) (hc : ‖c‖ = 1) (h0 : Pi10 (tpow 2 c) = 0) :
    secondSpinorNormSq c ≤ 1 - 2 * firstLinkOverlap c := by
  have hn := norm_sq_eq_frob_blocks c
  rw [hc, one_pow] at hn
  have hdet := sub_eq_zero.mp ((pi10_tpow_eq_zero_iff c).mp h0).2.2.1
  have he := normSq_trace_le_of_det_eq (block c 0) (block c 2) hdet
  rw [secondNorm_blocks, overlap_trace]
  change ‖traceA c‖ ^ 2 ≤ _ at he
  linarith

/-- The reflected detection probability, successive upper bounds, and the nearest-zero boundary. -/
theorem reflectionAtXStar (c : Space 4 2) (hc : ‖c‖ = 1) (h0 : Pi10 (tpow 2 c) = 0) :
    let t := firstLinkOverlap c
    t ≤ 1 / 2 ∧
      detectionProbability Pi10 (reflectAtXStar c) = t * secondSpinorNormSq c ∧
      t * secondSpinorNormSq c ≤ t * (1 - 2 * t) ∧
      t * (1 - 2 * t) ≤ 1 / 8 ∧
      (t = 1 / 2 → detectionProbability Pi10 (reflectAtXStar c) = 0) := by
  dsimp only
  have ht0 : 0 ≤ firstLinkOverlap c := sq_nonneg _
  have hu := normSq_inner_xStar_le c hc h0
  have h := secondNorm_le c hc h0
  have hf := reflected_probability c h0
  refine ⟨hu, hf, mul_le_mul_of_nonneg_left h ht0, ?_, ?_⟩
  · nlinarith [sq_nonneg (firstLinkOverlap c - 1 / 4)]
  · intro ht
    have hnonneg : 0 ≤ secondSpinorNormSq c := by
      rw [secondNorm_blocks]
      exact add_nonneg (frob_nonneg' _) (frob_nonneg' _)
    have hz : secondSpinorNormSq c = 0 := by rw [ht] at h; linarith
    rw [hf, hz, mul_zero]

private abbrev uVec (c : Space 4 2) : OctVec := octToVec (spinorU c)
private abbrev vVec (c : Space 4 2) : OctVec := octToVec (spinorV c)
private abbrev realCoord (w : OctVec) : Prop := ∀ j, conj (w j) = w j
private abbrev vecNormSq (w : OctVec) : ℝ := ∑ j, ‖w j‖ ^ 2
private abbrev sqrt8C : ℂ := Real.sqrt 8

/-- The phase-parametrized equality family for reflection at the first link, in the
orthonormal octonion basis. The imaginary octonion `w` has zero scalar coordinate. -/
def ReflectionEquality (c : Space 4 2) : Prop :=
  ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ w h : OctVec,
    (∀ j, conj (w j) = w j) ∧ w 0 = 0 ∧ w ⬝ᵥ w = 1 ∧
    (∀ j, conj (h j) = h j) ∧ h ⬝ᵥ h = 1 ∧
    octToVec (spinorU c) = (ζ * (Real.sqrt 8 : ℂ)⁻¹) • (octVecOne + Complex.I • w) ∧
    octToVec (spinorV c) = (ζ * (Real.sqrt 8 : ℂ)⁻¹) • (h - Complex.I • octVecMul w h)

private theorem vecNormSq_smul (a : ℂ) (z : OctVec) :
    vecNormSq (a • z) = ‖a‖ ^ 2 * vecNormSq z := by
  simp [vecNormSq, mul_pow, Finset.mul_sum]

private theorem vecNormSq_bryant (z : OctC) :
    vecNormSq (octToVec z) = bryantNormSq z := by
  unfold vecNormSq
  rw [← bryantNormSq_octFromVec, octFromVec_octToVec]

private theorem vVec_norm (c : Space 4 2) :
    secondSpinorNormSq c = 2 * vecNormSq (vVec c) := by
  rw [vecNormSq_bryant]
  rfl

private theorem norm_uv (c : Space 4 2) :
    2 * (vecNormSq (uVec c) + vecNormSq (vVec c)) = ‖c‖ ^ 2 := by
  rw [vecNormSq_bryant, vecNormSq_bryant]
  simp only [bryantNormSq]
  linarith [frob_spinor c]

private theorem overlap_uVec (c : Space 4 2) :
    firstLinkOverlap c = 2 * ‖uVec c 0‖ ^ 2 := by
  rw [overlap_trace]
  change ‖traceA c‖ ^ 2 / 2 = 2 * ‖traceA c / 2‖ ^ 2
  rw [norm_div, Complex.norm_two, div_pow]
  ring

private theorem uVec_null (c : Space 4 2) (h0 : Pi10 (tpow 2 c) = 0) :
    uVec c ⬝ᵥ uVec c = 0 := by
  rw [← octCNorm_octFromVec, octFromVec_octToVec, octCNorm_spinorU]
  exact ((pi10_tpow_eq_zero_iff c).mp h0).2.2.1

private theorem uv_zero (c : Space 4 2) (h0 : Pi10 (tpow 2 c) = 0) :
    octVecMul (uVec c) (vVec c) = 0 := by
  obtain ⟨hP, hR, -, -⟩ := (pi10_tpow_eq_zero_iff c).mp h0
  change octToVec (octCMul (octFromVec (uVec c)) (octFromVec (vVec c))) = 0
  rw [octFromVec_octToVec, octFromVec_octToVec, octCMul_spinor, hP, hR]
  change octVecLinear ((0 : Mat), Complex.I • ((0 : Mat).adjugate)) = 0
  simp

private theorem realCoord_im {z : OctVec} (hz : realCoord z) (j : Fin 8) : (z j).im = 0 := by
  have e := congrArg Complex.im (hz j)
  simp only [Complex.conj_im] at e
  linarith

private theorem normSq_real_sub_I {x y : OctVec} (hx : realCoord x) (hy : realCoord y) :
    vecNormSq (x - Complex.I • y) = ((x ⬝ᵥ x) + (y ⬝ᵥ y)).re := by
  simp only [vecNormSq, dotProduct, Complex.add_re, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, realCoord_im hx j,
    realCoord_im hy j]

private theorem unit_null_first {u : OctVec} (hu0 : u 0 = 1)
    (hν : u ⬝ᵥ u = 0) (hn : vecNormSq u = 2) :
    ∃ w : OctVec, realCoord w ∧ w 0 = 0 ∧ w ⬝ᵥ w = 1 ∧
      u = octVecOne + Complex.I • w := by
  let w : OctVec := fun j => ((u j).im : ℂ)
  have hν' : (u ⬝ᵥ u).re = 0 := by rw [hν]; rfl
  have hsum : (∑ j, (u j).re ^ 2) = 1 := by
    have e : (∑ j, (u j).re ^ 2) = (vecNormSq u + (u ⬝ᵥ u).re) / 2 := by
      simp only [vecNormSq, dotProduct, Complex.re_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
      ring
    rw [e, hn, hν']
    norm_num
  have hrest : (∑ j ∈ (Finset.univ : Finset (Fin 8)).erase 0, (u j).re ^ 2) = 0 := by
    have e := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 8)))
      (f := fun j => (u j).re ^ 2) (Finset.mem_univ (0 : Fin 8))
    rw [hsum, hu0, Complex.one_re, one_pow] at e
    linarith
  have hre (j : Fin 8) (hj : j ≠ 0) : (u j).re = 0 := by
    have e : (u j).re ^ 2 ≤ 0 := hrest ▸
      Finset.single_le_sum (f := fun k => (u k).re ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    nlinarith
  have hw0 : w 0 = 0 := by simp [w, hu0]
  have hus : u = octVecOne + Complex.I • w := by
    funext j
    by_cases hj : j = 0
    · subst j
      simp [hu0, octVecOne, hw0]
    · have e := Complex.re_add_im (u j)
      simpa [octVecOne, Pi.single_eq_of_ne hj, w, hre j hj, mul_comm] using e.symm
  have hw : w ⬝ᵥ w = 1 := by
    have h1 : octVecOne ⬝ᵥ octVecOne = 1 := by simp [octVecOne]
    have h2 : octVecOne ⬝ᵥ w = 0 := by simp [octVecOne, single_dotProduct, hw0]
    have h3 : w ⬝ᵥ octVecOne = 0 := by rw [dotProduct_comm, h2]
    rw [hus] at hν
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, h1, h2, h3, mul_zero, zero_add, add_zero] at hν
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul] at hν
    linear_combination -hν
  exact ⟨w, fun j => Complex.conj_ofReal _, hw0, hw, hus⟩

private theorem kernel_second {w v : OctVec} (hw : realCoord w)
    (h : octVecMul (octVecOne + Complex.I • w) v = 0) :
    ∃ x : OctVec, realCoord x ∧ v = x - Complex.I • octVecMul w x := by
  let x : OctVec := fun j => ((v j).re : ℂ)
  let y : OctVec := fun j => ((v j).im : ℂ)
  have hx : realCoord x := fun j => Complex.conj_ofReal _
  have hy : realCoord y := fun j => Complex.conj_ofReal _
  have hv : v = x + Complex.I • y := by
    funext j
    simpa [x, y, mul_comm] using (Complex.re_add_im (v j)).symm
  rw [octVecMul_add_left, octVecMul_one_left, octVecMul_smul_left, hv, octVecMul_add_right,
    octVecMul_smul_right] at h
  have he (j : Fin 8) : (y j).re = - (octVecMul w x j).re := by
    have e := congrArg (fun r : OctVec => (r j).im) h
    have hwx := realCoord_im (octVecMul_conj_eq hw hx) j
    have hwy := realCoord_im (octVecMul_conj_eq hw hy) j
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im,
      Complex.mul_re, realCoord_im hx j, realCoord_im hy j, hwx, hwy] at e
    linarith
  have hey : y = -octVecMul w x := by
    funext j
    apply Complex.ext
    · simpa using he j
    · simp [realCoord_im hy j, realCoord_im (octVecMul_conj_eq hw hx) j]
  exact ⟨x, hx, by rw [hv, hey, smul_neg, ← sub_eq_add_neg]⟩


private theorem norm_phase_second {w x : OctVec} (hw : realCoord w) (hx : realCoord x)
    (hν : w ⬝ᵥ w = 1) :
    vecNormSq (x - Complex.I • octVecMul w x) = 2 * (x ⬝ᵥ x).re := by
  rw [normSq_real_sub_I hx (octVecMul_conj_eq hw hx), dotProduct_octVecMul, hν, one_mul,
    Complex.add_re]
  ring

private theorem sqrt8_norm_sq : ‖sqrt8C‖ ^ 2 = 8 := by
  change ‖(Real.sqrt 8 : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]

private theorem sqrt8_ne_zero : sqrt8C ≠ 0 := by
  intro h
  have e := sqrt8_norm_sq
  rw [h, norm_zero] at e
  norm_num at e

/-- The sharp bound is attained exactly at squared overlap `1/4` by the stated octonionic family. -/
theorem reflectionAtXStar_eq_iff (c : Space 4 2) (hc : ‖c‖ = 1) (h0 : Pi10 (tpow 2 c) = 0) :
    detectionProbability Pi10 (reflectAtXStar c) = 1 / 8 ↔
      firstLinkOverlap c = 1 / 4 ∧ ReflectionEquality c := by
  constructor
  · intro he
    have hf := reflected_probability c h0
    have hb := (reflectionAtXStar c hc h0).2.2.1
    have ht : firstLinkOverlap c = 1 / 4 := by
      rw [he] at hf
      have hp : 0 ≤ (firstLinkOverlap c - 1 / 4) ^ 2 := sq_nonneg _
      have hz : (firstLinkOverlap c - 1 / 4) ^ 2 = 0 := by nlinarith
      exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hz)
    have hvn : vecNormSq (vVec c) = 1 / 4 := by
      rw [he, ht, vVec_norm] at hf
      linarith
    have hun : vecNormSq (uVec c) = 1 / 4 := by
      have e := norm_uv c
      rw [hc, hvn, one_pow] at e
      linarith
    let a := uVec c 0
    have ha : ‖a‖ ^ 2 = 1 / 8 := by
      rw [overlap_uVec] at ht
      change 2 * ‖a‖ ^ 2 = 1 / 4 at ht
      linarith
    have ha0 : a ≠ 0 := by
      intro e
      rw [e, norm_zero] at ha
      norm_num at ha
    have hisq : ‖a⁻¹‖ ^ 2 = 8 := by rw [norm_inv, inv_pow, ha]; norm_num
    let u : OctVec := a⁻¹ • uVec c
    let v : OctVec := a⁻¹ • vVec c
    have hu0 : u 0 = 1 := by simp [u, ← show a = uVec c 0 from rfl, ha0]
    have huν : u ⬝ᵥ u = 0 := by simp [u, smul_dotProduct, dotProduct_smul, uVec_null c h0]
    have hu : vecNormSq u = 2 := by
      change vecNormSq (a⁻¹ • uVec c) = 2
      rw [vecNormSq_smul, hisq, hun]
      norm_num
    have hv : vecNormSq v = 2 := by
      change vecNormSq (a⁻¹ • vVec c) = 2
      rw [vecNormSq_smul, hisq, hvn]
      norm_num
    obtain ⟨w, hw, hw0, hwν, hU⟩ := unit_null_first hu0 huν hu
    have huv : octVecMul u v = 0 := by
      simp [u, v, octVecMul_smul_left, octVecMul_smul_right, uv_zero c h0]
    rw [hU] at huv
    obtain ⟨x, hx, hV⟩ := kernel_second hw huv
    have hxν : x ⬝ᵥ x = 1 := by
      have hxr : 2 * (x ⬝ᵥ x).re = 2 := by
        rwa [hV, norm_phase_second hw hx hwν] at hv
      apply Complex.ext
      · simp only [Complex.one_re]
        linarith
      · simp [dotProduct, Complex.im_sum, Complex.mul_im, realCoord_im hx]
    let ζ := sqrt8C * a
    have hζ : ‖ζ‖ = 1 := by
      have e : ‖ζ‖ ^ 2 = 1 := by
        change ‖sqrt8C * a‖ ^ 2 = 1
        rw [norm_mul, mul_pow, sqrt8_norm_sq, ha]
        norm_num
      nlinarith [norm_nonneg ζ]
    have hζa : ζ * sqrt8C⁻¹ = a := by
      change (sqrt8C * a) * sqrt8C⁻¹ = a
      rw [mul_comm sqrt8C a, mul_assoc, mul_inv_cancel₀ sqrt8_ne_zero, mul_one]
    refine ⟨ht, ζ, hζ, w, x, hw, hw0, hwν, hx, hxν, ?_, ?_⟩
    · change uVec c = (ζ * sqrt8C⁻¹) • _
      rw [hζa, ← hU, show u = a⁻¹ • uVec c from rfl, smul_smul, mul_inv_cancel₀ ha0, one_smul]
    · change vVec c = (ζ * sqrt8C⁻¹) • _
      rw [hζa, ← hV, show v = a⁻¹ • vVec c from rfl, smul_smul, mul_inv_cancel₀ ha0, one_smul]
  · rintro ⟨ht, ζ, hζ, w, x, hw, -, hwν, hx, hxν, -, hv⟩
    change vVec c = (ζ * sqrt8C⁻¹) • _ at hv
    have hs : ‖ζ * sqrt8C⁻¹‖ ^ 2 = 1 / 8 := by
      rw [norm_mul, mul_pow, hζ, norm_inv, inv_pow, sqrt8_norm_sq]
      norm_num
    rw [reflected_probability c h0, ht, vVec_norm, hv, vecNormSq_smul,
      hs, norm_phase_second hw hx hwν, hxν]
    norm_num


private theorem octVecOne_real : realCoord octVecOne := by
  intro j
  by_cases hj : j = 0
  · subst j
    simp [octVecOne]
  · simp [octVecOne, Pi.single_eq_of_ne hj]

private theorem octVecOne_norm : octVecOne ⬝ᵥ octVecOne = 1 := by simp [octVecOne]

private theorem octVecOne_dot (w : OctVec) : octVecOne ⬝ᵥ w = w 0 := by
  simp [octVecOne, single_dotProduct]

private theorem imaginary_octVecMul {w x : OctVec} (hw0 : w 0 = 0) (hν : w ⬝ᵥ w = 1) :
    octVecMul w (octVecMul w x) = -x ∧ x ⬝ᵥ octVecMul w x = 0 := by
  have hb : octBar w = (-1 : ℂ) • w := by simp [octBar, hw0]
  have hcancel := octVecMul_bar_cancel_left w x
  rw [hb, octVecMul_smul_left, neg_one_smul, hν, one_smul] at hcancel
  refine ⟨?_, ?_⟩
  · simpa only [neg_neg] using congrArg Neg.neg hcancel
  · have e := octVec_mul_adj_left w x x
    rw [hb, octVecMul_smul_left, dotProduct_smul, smul_eq_mul, dotProduct_comm (octVecMul w x)] at e
    linear_combination e / 2

private theorem firstPhase_norm {w : OctVec} (hw : realCoord w) (hν : w ⬝ᵥ w = 1) :
    vecNormSq (octVecOne + Complex.I • w) = 2 := by
  have hneg : realCoord (-w) := fun j => by simp [hw j]
  have e := normSq_real_sub_I octVecOne_real hneg
  rw [smul_neg, sub_neg_eq_add, neg_dotProduct, dotProduct_neg, neg_neg, octVecOne_norm, hν] at e
  norm_num at e
  exact e

private theorem firstPhase_null {w : OctVec} (hw0 : w 0 = 0) (hν : w ⬝ᵥ w = 1) :
    (octVecOne + Complex.I • w) ⬝ᵥ (octVecOne + Complex.I • w) = 0 := by
  have hwo : w ⬝ᵥ octVecOne = 0 := by rw [dotProduct_comm, octVecOne_dot, hw0]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    octVecOne_dot, hw0, hwo, hν, mul_zero, zero_add, add_zero, mul_one, Complex.I_mul_I]
  simp [octVecOne]

private theorem secondPhase_null {w x : OctVec} (hw0 : w 0 = 0)
    (hwν : w ⬝ᵥ w = 1) (hxν : x ⬝ᵥ x = 1) :
    (x - Complex.I • octVecMul w x) ⬝ᵥ (x - Complex.I • octVecMul w x) = 0 := by
  have hxp := (imaginary_octVecMul (x := x) hw0 hwν).2
  have hpx : octVecMul w x ⬝ᵥ x = 0 := by rw [dotProduct_comm, hxp]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hxp, hpx, dotProduct_octVecMul, hwν, hxν, mul_zero, sub_zero, mul_one,
    zero_sub, mul_neg, Complex.I_mul_I, neg_neg, sub_self]

private theorem phase_pair_product_zero {w x : OctVec} (hw : w 0 = 0)
    (hν : w ⬝ᵥ w = 1) :
    octVecMul (octVecOne + Complex.I • w) (x - Complex.I • octVecMul w x) = 0 := by
  have hcancel := (imaginary_octVecMul (x := x) hw hν).1
  rw [sub_eq_add_neg, ← neg_smul, octVecMul_add_left, octVecMul_one_left, octVecMul_smul_left,
    octVecMul_add_right, octVecMul_smul_right, smul_add, smul_smul, hcancel, mul_neg, Complex.I_mul_I,
    neg_neg, one_smul, neg_smul]
  abel

/-- Every point in the parametrized equality family is a unit zero at overlap `1/4`. -/
theorem reflectionEquality_isValid {c : Space 4 2} (H : ReflectionEquality c) :
    ‖c‖ = 1 ∧ Pi10 (tpow 2 c) = 0 ∧ firstLinkOverlap c = 1 / 4 := by
  obtain ⟨ζ, hζ, w, x, hw, hw0, hwν, hx, hxν, hu, hv⟩ := H
  let a := ζ * sqrt8C⁻¹
  change uVec c = a • _ at hu
  change vVec c = a • _ at hv
  have ha : ‖a‖ ^ 2 = 1 / 8 := by
    change ‖ζ * sqrt8C⁻¹‖ ^ 2 = 1 / 8
    rw [norm_mul, mul_pow, hζ, norm_inv, inv_pow, sqrt8_norm_sq]
    norm_num
  have hc : ‖c‖ = 1 := by
    have e := norm_uv c
    rw [hu, hv, vecNormSq_smul, vecNormSq_smul, ha, firstPhase_norm hw hwν,
      norm_phase_second hw hx hwν, hxν, Complex.one_re] at e
    nlinarith [norm_nonneg c]
  have hU : uVec c ⬝ᵥ uVec c = 0 := by
    rw [hu, smul_dotProduct, dotProduct_smul, firstPhase_null hw0 hwν, smul_zero, smul_zero]
  have hV : vVec c ⬝ᵥ vVec c = 0 := by
    rw [hv, smul_dotProduct, dotProduct_smul, secondPhase_null hw0 hwν hxν, smul_zero, smul_zero]
  have hρ1 : rho1 c = 0 := by
    rw [← octCNorm_spinorU, ← octFromVec_octToVec (spinorU c), octCNorm_octFromVec]
    exact hU
  have hρ2 : rho2 c = 0 := by
    rw [← octCNorm_spinorV, ← octFromVec_octToVec (spinorV c), octCNorm_octFromVec]
    exact hV
  have hUV : octVecMul (uVec c) (vVec c) = 0 := by
    rw [hu, hv, octVecMul_smul_left, octVecMul_smul_right, phase_pair_product_zero hw0 hwν,
      smul_zero, smul_zero]
  have hprod : octCMul (spinorU c) (spinorV c) = 0 := by
    apply octVecLinear.injective
    rw [map_zero]
    rw [octVecMul, octFromVec_octToVec, octFromVec_octToVec] at hUV
    exact hUV
  rw [octCMul_spinor] at hprod
  have hP : pForm c = 0 := congrArg Prod.fst hprod
  have hR' : Complex.I • (rForm c).adjugate = 0 := congrArg Prod.snd hprod
  have hR'' := (smul_eq_zero.mp hR').resolve_left Complex.I_ne_zero
  have hR : rForm c = 0 := by
    have e := congrArg Matrix.adjugate hR''
    simpa [QuantumLoops.Square.SqSpace.adjugate_adjugate_two] using e
  refine ⟨hc, (pi10_tpow_eq_zero_iff c).mpr ⟨hP, hR, hρ1, hρ2⟩, ?_⟩
  rw [overlap_uVec, hu]
  simp [octVecOne, hw0, ha]
  norm_num

/-- The sharp equality family is nonempty. -/
theorem reflectionEquality_nonempty : ∃ c : Space 4 2, ReflectionEquality c := by
  let w : OctVec := Pi.single 1 1
  have hw : realCoord w := by
    intro j
    by_cases hj : j = 1
    · subst j
      simp [w]
    · simp [w, Pi.single_eq_of_ne hj]
  have hw0 : w 0 = 0 := by simp [w]
  have hwν : w ⬝ᵥ w = 1 := by simp [w]
  let u := sqrt8C⁻¹ • (octVecOne + Complex.I • w)
  let v := sqrt8C⁻¹ • (octVecOne - Complex.I • octVecMul w octVecOne)
  obtain ⟨c, hc⟩ := spinor_bijective.surjective (octFromVec u, octFromVec v)
  refine ⟨c, 1, norm_one, w, octVecOne, hw, hw0, hwν, octVecOne_real, octVecOne_norm, ?_, ?_⟩
  · rw [show spinorU c = octFromVec u from congrArg Prod.fst hc, octToVec_octFromVec, one_mul]
  · rw [show spinorV c = octFromVec v from congrArg Prod.snd hc, octToVec_octFromVec, one_mul]


end QuantumLoops.SquarePhase
