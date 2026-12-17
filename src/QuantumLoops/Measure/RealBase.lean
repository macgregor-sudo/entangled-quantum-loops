/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.Reflection
public import QuantumLoops.Measure.NormalForm

/-!
# The real form at the base point `e₀`

The real-algebra comparison at the base point
`e₀ = 𝟏/√3`, where the objects attached to a unit maximizer are those of the base structure
(`QuantumLoops.Measure.Transport`). The file `QuantumLoops.Measure.Real` carries each statement to
an arbitrary unit maximizer `e = ζ g e₀`.

## Main results

* `exists_phase_of_rDet_max`: a unit vector with `r(e) = 2/15` is `ζ g e₀` with `|ζ| = 1` and `g` in
  compact `E₆` (the reduction step of the zero and maximum classification), from the normal form the Albert normal forms
  and `eq:triangle:rdiag`.
* `rDet_tauMap`: `τ` preserves `r`.
* `idempotent_iff_coherent_e0`, `coherent_overlap_iff_e0`, `coherent_overlap_transitive_e0`: the
  primitive idempotents of `(J, ∘)` are the coherent states `c` with `⟪e₀, c⟫ = 1/√3`, equivalently
  the coherent `c ∈ J` with `⟪e₀, c⟫ > 0`; compact `F₄` is transitive on the coherent rays with
  `|⟪e₀, c⟫|² = 1/3` (the real-algebra comparison).
* `FE_e0_eq`: `F_{e₀} = 3√6 N`.
* `FE_angular_e0`, `FE_e0_mem_Icc`, `exists_FE_e0_eq`: the angular formula of the real-algebra comparison and
  the range `[−1, 1]` of `F_{e₀}`.
* `albertCartanForm_e0`: `F_{e₀}` on `J ∩ e₀⊥` is Cartan's isoparametric cubic with scale `√6`,
  through the Albert coordinates of `QuantumLoops.Measure.AlbertCoordinates`.

## Proof

The angular formula and the range of `F_{e₀}` reduce, through the Albert normal forms, to a diagonal
element `(diag ξ, 0, 0)` with `Σ ξ = 0` and `Σ ξ² = 1`, where both become polynomial identities in
`ξ`; the bound `|3√6 ξ₁ξ₂ξ₃| ≤ 1` is the nonnegativity of the discriminant
`∏ (ξᵢ − ξⱼ)² = (Σ ξ²)³/2 − 27 (ξ₁ξ₂ξ₃)²`. The Cartan cubic is `√6 Tr((a ∘ a) ∘ a)`; the identity
`Tr((x ∘ x) ∘ x) = ⟪τ x^#, x⟫` for traceless `x ∈ J` needs only the Jordan square formula and
the sharp map formulas, no Newton identity.

## References

* H. Freudenthal, *Oktaven, Ausnahmegruppen und Oktavengeometrie* (1951 lectures, published in
  1985). See also I. Yokota, *Exceptional Lie Groups*, Proposition 2.8.2.
* É. Cartan, *Sur des familles remarquables d'hypersurfaces isoparamétriques*, 1939 (the cubic).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Measure

open Challenge.EntangledLoops

/-! ## Diagonal elements -/

/-- `r(diag l, 0, 0) = (2/5)(l₀²l₁² + l₁²l₂² + l₂²l₀²)`. -/
theorem rDet_diagState (l : Fin 3 → ℝ) :
    rDet (diagState l) = 2 / 5 * (l 0 ^ 2 * l 1 ^ 2 + l 1 ^ 2 * l 2 ^ 2 + l 2 ^ 2 * l 0 ^ 2) := by
  rw [Triangle.rDet_eq]
  have hqd : ‖qMap (diagState l)‖ ^ 2 =
      l 1 ^ 2 * l 2 ^ 2 + l 0 ^ 2 * l 2 ^ 2 + l 0 ^ 2 * l 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [qMap, diagState, Core.block_ofBlocks]
    simp [ofBlocks, Matrix.adjugate_fin_three, Matrix.diagonal]
    simp only [mul_pow, sq_abs]
  rw [hqd]
  ring

/-- `Tr(diag l, 0, 0) = l₀ + l₁ + l₂`. -/
theorem inner_one_diagState (l : Fin 3 → ℝ) :
    ⟪one, diagState l⟫_ℂ = ((l 0 + l 1 + l 2 : ℝ) : ℂ) := by
  rw [inner_one_eq]
  simp [diagState, ofBlocks]

/-- `⟪e₀, (diag l, 0, 0)⟫ = (l₀ + l₁ + l₂)/√3`. -/
theorem inner_e0_diagState (l : Fin 3 → ℝ) :
    ⟪e0, diagState l⟫_ℂ = (Real.sqrt 3 : ℂ)⁻¹ * ((l 0 + l 1 + l 2 : ℝ) : ℂ) := by
  rw [e0, inner_smul_left, inner_one_diagState]
  simp

/-- `N(diag l, 0, 0) = l₀ l₁ l₂`. -/
theorem Ncubic_diagState (l : Fin 3 → ℝ) : Ncubic (diagState l) = ((l 0 * l 1 * l 2 : ℝ) : ℂ) := by
  simp [Ncubic, diagState, Core.block_ofBlocks, Matrix.det_fin_three, Matrix.diagonal]

/-- A real diagonal element lies in `J`. -/
theorem tauMap_diagState (l : Fin 3 → ℝ) : tauMap (diagState l) = diagState l := by
  ext ⟨k, i, j⟩
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [tauMap, diagState, ofBlocks, block, Matrix.conjTranspose_apply, Matrix.diagonal]

/-- Real combinations of diagonal elements are diagonal. -/
theorem smul_add_smul_diagState (a b : ℝ) (l m : Fin 3 → ℝ) :
    (a : ℂ) • diagState l + (b : ℂ) • diagState m = diagState (fun i => a * l i + b * m i) := by
  ext ⟨k, i, j⟩
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [diagState, ofBlocks, Matrix.diagonal]

/-- `e₀ = (diag(1/√3, 1/√3, 1/√3), 0, 0)`. -/
theorem diagState_const_eq_e0 : diagState (fun _ => (Real.sqrt 3)⁻¹) = e0 := by
  ext ⟨k, i, j⟩
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [diagState, e0, one, ofBlocks, Matrix.diagonal]

/-! ## Unit maximizers are in the orbit of `e₀` -/

/-- The reduction step of the zero and maximum classification: a unit vector `e` with `r(e) = 2/15` is `ζ g e₀` with
`|ζ| = 1` and `g` in compact `E₆`. By the Albert normal forms, `e = ζ g (diag l, 0, 0)` with `l ≥ 0`;
by `eq:triangle:rdiag`, `r(e) = (1/5)(1 − Σ lᵢ⁴)` with `Σ lᵢ² = 1`, so `Σ lᵢ⁴ = 1/3`, which forces
`lᵢ² = 1/3` for every `i`, and `(diag l, 0, 0) = e₀`. -/
theorem exists_phase_of_rDet_max {e : Space 3 3} (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, e = ζ • g e0 := by
  obtain ⟨ζ, hζ, g, hg, l, hl, hx⟩ := quoted_a e
  have hn : ‖e‖ = ‖diagState l‖ := by
    rw [hx, norm_smul, hζ, one_mul, LinearIsometryEquiv.norm_map]
    rfl
  have h1 : l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2 = 1 := by rw [← norm_sq_diagState, ← hn, he, one_pow]
  have h4 := (r_normal he hζ hg l hx).2
  rw [hr] at h4
  -- `Σ (lᵢ² − 1/3)² = Σ lᵢ⁴ − (2/3) Σ lᵢ² + 1/3 = 0`
  have hs : (l 0 ^ 2 - 1 / 3) ^ 2 + (l 1 ^ 2 - 1 / 3) ^ 2 + (l 2 ^ 2 - 1 / 3) ^ 2 = 0 := by
    nlinarith
  have q0 := sq_nonneg (l 0 ^ 2 - 1 / 3)
  have q1 := sq_nonneg (l 1 ^ 2 - 1 / 3)
  have q2 := sq_nonneg (l 2 ^ 2 - 1 / 3)
  have z0 : l 0 ^ 2 - 1 / 3 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
  have z1 : l 1 ^ 2 - 1 / 3 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
  have z2 : l 2 ^ 2 - 1 / 3 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
  have hsq : ∀ i, l i ^ 2 = 1 / 3 := by
    intro i
    fin_cases i
    · exact sub_eq_zero.1 z0
    · exact sub_eq_zero.1 z1
    · exact sub_eq_zero.1 z2
  have hli : ∀ i, l i = (Real.sqrt 3)⁻¹ := by
    intro i
    rw [← Real.sqrt_sq (hl i), hsq i, one_div, Real.sqrt_inv]
  refine ⟨ζ, hζ, g, hg, ?_⟩
  rw [hx, ← diagState_const_eq_e0, ← funext hli]
  rfl

/-! ## The conjugation preserves `r` -/

/-- The real-algebra comparison at `e₀`: `r(τ x) = r(x)`, since `(τ x)^# = τ(x^#)` and `r = (2/5)‖x^#‖²`. -/
theorem rDet_tauMap (x : Space 3 3) : rDet (tauMap x) = rDet x := by
  rw [Triangle.rDet_eq, Triangle.rDet_eq, ← norm_sharpMap, ← norm_sharpMap, (sharp_b 0 x).2.2,
    norm_tauMap]

/-! ## Primitive idempotents and coherent states at `e₀` -/

/-- `⟪e₀, (E₁₁, 0, 0)⟫ = 1/√3`. -/
theorem inner_e0_E11 : ⟪e0, E11⟫_ℂ = (Real.sqrt 3 : ℂ)⁻¹ := by
  rw [e0, inner_smul_left, inner_one_E11]
  simp

/-- `Tr z = √3 ⟪e₀, z⟫`. -/
theorem inner_one_eq_mul_inner_e0 (z : Space 3 3) :
    ⟪one, z⟫_ℂ = (Real.sqrt 3 : ℂ) * ⟪e0, z⟫_ℂ := by
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  rw [e0, inner_smul_left]
  simp [h3]

/-- A phase multiple of a coherent state is coherent. -/
theorem isCoherent_smul {η : ℂ} (hη : ‖η‖ = 1) {c : Space 3 3} (hc : IsCoherent c) :
    IsCoherent (η • c) :=
  (isCoherent_phase_iff compactE6_refl hη c).2 hc

/-- An element of compact `E₆` fixing `e₀` preserves the overlap with `e₀`. -/
theorem inner_e0_map {h : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (h0 : h e0 = e0) (z : Space 3 3) :
    ⟪e0, h z⟫_ℂ = ⟪e0, z⟫_ℂ :=
  calc ⟪e0, h z⟫_ℂ = ⟪h e0, h z⟫_ℂ := by rw [h0]
    _ = ⟪e0, z⟫_ℂ := h.inner_map_map _ _

/-- An element of compact `E₆` preserves `r`. -/
theorem rDet_map {h : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hh : h ∈ compactE6) (z : Space 3 3) :
    rDet (h z) = rDet z := by
  simpa using rDet_phase hh (ζ := 1) (by simp) z

/-- An element of compact `E₆` fixing `e₀` preserves `F_{e₀}`. -/
theorem FE_e0_map {h : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hh : h ∈ compactE6) (h0 : h e0 = e0)
    (z : Space 3 3) : FE e0 (h z) = FE e0 z := by
  simpa [h0] using FE_phase hh (ζ := 1) (by simp) z

/-- The real-algebra comparison at `e₀`: the idempotents of trace one of `(J, ∘)` are exactly the coherent
states `c` with `⟪e₀, c⟫ = 1/√3`. -/
theorem idempotent_iff_coherent_e0 (c : Space 3 3) :
    (tauMap c = c ∧ jmul c c = c ∧ ⟪one, c⟫_ℂ = 1) ↔
      (IsCoherent c ∧ ⟪e0, c⟫_ℂ = (Real.sqrt 3 : ℂ)⁻¹) := by
  constructor
  · rintro ⟨hτ, hjj, htr⟩
    obtain ⟨h, hh, he0, rfl⟩ := (quoted_c c).1 ⟨hτ, hjj, htr⟩
    refine ⟨?_, by rw [inner_e0_map he0, inner_e0_E11]⟩
    simpa using (isCoherent_phase_iff hh (ζ := 1) (by simp) E11).2 Measure.isCoherent_E11
  · rintro ⟨hc, hov⟩
    have hq : qMap c = 0 := (Triangle.Pi27_tpow_eq_zero_iff c).1 hc.2
    have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
    have htr : ⟪one, c⟫_ℂ = 1 := by rw [inner_one_eq_mul_inner_e0, hov, mul_inv_cancel₀ h3]
    -- `⟪τ c, c⟫ = Tr(c)² = 1` with `‖τ c‖ = ‖c‖ = 1` forces `τ c = c`
    have hτc : ⟪tauMap c, c⟫_ℂ = 1 := by
      rw [← (sharp_d hq).1, trUnit, htr, one_pow]
    have hτ : tauMap c = c :=
      (inner_eq_one_iff_of_norm_eq_one (by rw [norm_tauMap, hc.1]) hc.1).1 hτc
    refine ⟨hτ, ?_, htr⟩
    rw [jmul_self, jsq, (sharpMap_eq_zero_iff c).2 hq, htr, inner_zero_right]
    simp

/-- The real-algebra comparison at `e₀`: a coherent state has `⟪e₀, c⟫ = 1/√3` if and only if it lies in `J`
and `⟪e₀, c⟫` is real and positive. -/
theorem coherent_overlap_iff_e0 (c : Space 3 3) :
    (IsCoherent c ∧ ⟪e0, c⟫_ℂ = (Real.sqrt 3 : ℂ)⁻¹) ↔
      (IsCoherent c ∧ tauMap c = c ∧ 0 < (⟪e0, c⟫_ℂ).re ∧ (⟪e0, c⟫_ℂ).im = 0) := by
  constructor
  · rintro ⟨hc, hov⟩
    refine ⟨hc, ((idempotent_iff_coherent_e0 c).2 ⟨hc, hov⟩).1, ?_⟩
    rw [hov, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by positivity, rfl⟩
  · rintro ⟨hc, hτ, hre, him⟩
    refine ⟨hc, ?_⟩
    have hq : qMap c = 0 := (Triangle.Pi27_tpow_eq_zero_iff c).1 hc.2
    -- `Tr(c)² = ⟪τ c, c⟫ = ‖c‖² = 1` and `Tr c = √3 ⟪e₀, c⟫` with `⟪e₀, c⟫ > 0`
    have h1 : ⟪one, c⟫_ℂ ^ 2 = 1 := by
      have := (sharp_d hq).1
      rw [trUnit, tau_pairing_self_of_mem_J hτ, hc.1] at this
      simpa using this
    set a := (⟪e0, c⟫_ℂ).re with ha
    have hα : ⟪e0, c⟫_ℂ = (a : ℂ) := Complex.ext rfl (by simp [him])
    rw [inner_one_eq_mul_inner_e0, hα] at h1
    have h1' : (Real.sqrt 3 * a) ^ 2 = 1 := by exact_mod_cast h1
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hpos : 0 < Real.sqrt 3 * a := mul_pos hs3 hre
    have hone : Real.sqrt 3 * a = 1 := by nlinarith
    have ha' : a = (Real.sqrt 3)⁻¹ := by
      field_simp
      linarith
    rw [hα, ha']
    push_cast
    rfl

/-- The real-algebra comparison at `e₀`: compact `F₄` (the elements of compact `E₆` fixing `e₀`) is
transitive on the rays of the coherent states with `|⟪e₀, c⟫|² = 1/3`. -/
theorem coherent_overlap_transitive_e0 {c c' : Space 3 3} (hc : IsCoherent c) (hc' : IsCoherent c')
    (h : ‖⟪e0, c⟫_ℂ‖ ^ 2 = 1 / 3) (h' : ‖⟪e0, c'⟫_ℂ‖ ^ 2 = 1 / 3) :
    ∃ k ∈ compactE6, k e0 = e0 ∧ ∃ η : ℂ, ‖η‖ = 1 ∧ k c = η • c' := by
  -- a phase `η` with `⟪e₀, η c⟫ = 1/√3`: `η = √3 · conj ⟪e₀, c⟫`
  have key : ∀ {d : Space 3 3}, IsCoherent d → ‖⟪e0, d⟫_ℂ‖ ^ 2 = 1 / 3 →
      ∃ η : ℂ, ‖η‖ = 1 ∧ tauMap (η • d) = η • d ∧ jmul (η • d) (η • d) = η • d ∧
        ⟪one, η • d⟫_ℂ = 1 := by
    intro d hd hn
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine ⟨(Real.sqrt 3 : ℂ) * star ⟪e0, d⟫_ℂ, ?_, ?_⟩
    · have hη : ‖(Real.sqrt 3 : ℂ) * star ⟪e0, d⟫_ℂ‖ ^ 2 = 1 := by
        rw [norm_mul, norm_star, mul_pow, hn, Complex.norm_real, Real.norm_eq_abs, sq_abs, hs]
        norm_num
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
      exact hη
    · have hηn : ‖(Real.sqrt 3 : ℂ) * star ⟪e0, d⟫_ℂ‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_mul, norm_star, mul_pow, hn,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, hs]
        norm_num
      refine (idempotent_iff_coherent_e0 _).2 ⟨isCoherent_smul hηn hd, ?_⟩
      have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
      have hsc : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      rw [inner_smul_right, mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hn]
      field_simp
      push_cast
      linear_combination (1 / 3 : ℂ) * hsc
  obtain ⟨η, hη, hp⟩ := key hc h
  obtain ⟨η', hη', hp'⟩ := key hc' h'
  obtain ⟨k, hk, hke, hkp⟩ := quoted_c_transitive (η • c) (η' • c') hp hp'
  refine ⟨k, hk, hke, star η * η', ?_, ?_⟩
  · rw [norm_mul, norm_star, hη, hη', one_mul]
  · rw [map_smul] at hkp
    calc k c = (star η * η) • k c := by rw [star_mul_self_of_norm_eq_one hη, one_smul]
      _ = (star η * η') • c' := by rw [mul_smul, hkp, smul_smul]

/-! ## The cubic `F_{e₀}` -/

/-- The real-algebra comparison: `F_{e₀} = 3√6 N`, on all of `ℂ²⁷` (Euler: `3 N(y) = ⟪τ y^#, y⟫`). -/
theorem FE_e0_eq (y : Space 3 3) : FE e0 y = 3 * Real.sqrt 6 * Ncubic y := by
  rw [FE_e0, ← (sharp_a y y).2]
  ring

/-- A unit `y ∈ J ∩ e₀⊥` is `h (diag ξ, 0, 0)` with `h` in compact `F₄`, `Σ ξ = 0` and `Σ ξ² = 1`
(the Albert normal forms). -/
theorem exists_diagState_of_unit {y : Space 3 3} (hy : tauMap y = y) (h0 : ⟪e0, y⟫_ℂ = 0)
    (h1 : ‖y‖ = 1) :
    ∃ h : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3, h ∈ compactE6 ∧ h e0 = e0 ∧ ∃ ξ : Fin 3 → ℝ,
      y = h (diagState ξ) ∧ ξ 0 + ξ 1 + ξ 2 = 0 ∧ ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 = 1 := by
  obtain ⟨h, hh, he0, ξ, rfl⟩ := quoted_b y hy
  refine ⟨h, hh, he0, ξ, rfl, ?_, ?_⟩
  · have h3 : (Real.sqrt 3 : ℂ)⁻¹ ≠ 0 := by
      simp
    have := h0
    rw [inner_e0_map he0] at this
    change ⟪e0, diagState ξ⟫_ℂ = 0 at this
    rw [inner_e0_diagState] at this
    exact_mod_cast (mul_eq_zero.1 this).resolve_left h3
  · rw [← norm_sq_diagState]
    have : ‖h (diagState ξ)‖ = 1 := h1
    rw [LinearIsometryEquiv.norm_map] at this
    rw [this, one_pow]

/-- `√2 √6 = 2√3`. -/
theorem sqrt_two_mul_sqrt_six : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- The real-algebra comparison at `e₀`: for a unit `y ∈ J ∩ e₀⊥`, `F_{e₀}(y)` is real and
`r(cos θ e₀ + sin θ y) = (2/5)(cos⁴θ/3 + sin⁴θ/4 − (√2/3) cos θ sin³θ F_{e₀}(y))`. -/
theorem FE_angular_e0 {y : Space 3 3} (hy : tauMap y = y) (h0 : ⟪e0, y⟫_ℂ = 0) (h1 : ‖y‖ = 1) :
    (FE e0 y).im = 0 ∧ ∀ θ : ℝ,
      rDet ((Real.cos θ : ℂ) • e0 + (Real.sin θ : ℂ) • y) =
        2 / 5 * (Real.cos θ ^ 4 / 3 + Real.sin θ ^ 4 / 4
          - Real.sqrt 2 / 3 * Real.cos θ * Real.sin θ ^ 3 * (FE e0 y).re) := by
  obtain ⟨h, hh, he0, ξ, rfl, hsum, hsq⟩ := exists_diagState_of_unit hy h0 h1
  have hF : FE e0 (h (diagState ξ)) = ((3 * Real.sqrt 6 * (ξ 0 * ξ 1 * ξ 2) : ℝ) : ℂ) := by
    rw [FE_e0_map hh he0, FE_e0_eq, Ncubic_diagState]
    push_cast
    ring
  refine ⟨by rw [hF, Complex.ofReal_im], fun θ => ?_⟩
  rw [hF, Complex.ofReal_re]
  -- move `h` out and write `cos θ e₀ + sin θ (diag ξ)` as a diagonal element
  have hlin : (Real.cos θ : ℂ) • e0 + (Real.sin θ : ℂ) • h (diagState ξ) =
      h ((Real.cos θ : ℂ) • e0 + (Real.sin θ : ℂ) • diagState ξ) := by
    rw [map_add, map_smul, map_smul, he0]
  rw [hlin, rDet_map hh, ← diagState_const_eq_e0, smul_add_smul_diagState, rDet_diagState]
  have hu : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinv : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 := by
    field_simp
    rw [hu]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h2 : ξ 2 = -ξ 0 - ξ 1 := by linarith
  have hsq' : ξ 0 ^ 2 + ξ 1 ^ 2 + (ξ 0 + ξ 1) ^ 2 = 1 := by rw [← hsq, h2]; ring
  simp only [hinv, h2]
  set c := Real.cos θ
  set s := Real.sin θ
  set u := Real.sqrt 3
  set a := ξ 0
  set b := ξ 1
  -- coefficients from a Gröbner reduction modulo `u² = 3`, `c² + s² = 1`, `Σ ξ² = 1`, `√2√6 = 2u`
  linear_combination (2 * c ^ 4 * (u ^ 2 + 3) / 135) * hu +
    (s ^ 3 * (2 * a ^ 2 * s + 2 * a * b * s + 2 * b ^ 2 * s + 4 * b * c * u -
      2 * b * c * (Real.sqrt 2 * Real.sqrt 6) + s) / 10) * hsq' +
    (b * c * s ^ 3 * (2 * b ^ 2 - 1) / 5) * sqrt_two_mul_sqrt_six

/-- The real-algebra comparison at `e₀`: on unit `y ∈ J ∩ e₀⊥`, `F_{e₀}(y) ∈ [−1, 1]`. -/
theorem FE_e0_mem_Icc {y : Space 3 3} (hy : tauMap y = y) (h0 : ⟪e0, y⟫_ℂ = 0) (h1 : ‖y‖ = 1) :
    (FE e0 y).re ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨h, hh, he0, ξ, rfl, hsum, hsq⟩ := exists_diagState_of_unit hy h0 h1
  rw [FE_e0_map hh he0, FE_e0_eq, Ncubic_diagState]
  have hre : (3 * (Real.sqrt 6 : ℂ) * ((ξ 0 * ξ 1 * ξ 2 : ℝ) : ℂ)).re =
      3 * Real.sqrt 6 * (ξ 0 * ξ 1 * ξ 2) := by
    rw [show (3 * (Real.sqrt 6 : ℂ) * ((ξ 0 * ξ 1 * ξ 2 : ℝ) : ℂ)) =
      ((3 * Real.sqrt 6 * (ξ 0 * ξ 1 * ξ 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [hre]
  -- the discriminant: `∏ (ξᵢ − ξⱼ)² = (Σ ξ²)³/2 − 27 (ξ₀ξ₁ξ₂)² ≥ 0` when `Σ ξ = 0`
  have h2 : ξ 2 = -ξ 0 - ξ 1 := by linarith
  have hdisc : (ξ 0 - ξ 1) ^ 2 * (ξ 1 - ξ 2) ^ 2 * (ξ 2 - ξ 0) ^ 2 =
      (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) ^ 3 / 2 - 27 * (ξ 0 * ξ 1 * ξ 2) ^ 2 := by
    rw [h2]; ring
  rw [hsq] at hdisc
  have hnn : 0 ≤ (ξ 0 - ξ 1) ^ 2 * (ξ 1 - ξ 2) ^ 2 * (ξ 2 - ξ 0) ^ 2 := by positivity
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have ht : (3 * Real.sqrt 6 * (ξ 0 * ξ 1 * ξ 2)) ^ 2 ≤ 1 := by
    rw [mul_pow, mul_pow, h6]
    nlinarith
  constructor <;> nlinarith [sq_nonneg (3 * Real.sqrt 6 * (ξ 0 * ξ 1 * ξ 2) - 1),
    sq_nonneg (3 * Real.sqrt 6 * (ξ 0 * ξ 1 * ξ 2) + 1)]

/-- The real-algebra comparison at `e₀`: every value in `[−1, 1]` is `F_{e₀}(y)` for a unit diagonal
`y ∈ J ∩ e₀⊥`. -/
theorem exists_FE_e0_eq {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ y : Space 3 3, (tauMap y = y ∧ ⟪e0, y⟫_ℂ = 0 ∧ ‖y‖ = 1) ∧ (FE e0 y).re = t := by
  -- `ξ = ((c + √3 s)/√6, (c − √3 s)/√6, −2c/√6)` with `3 θ = arccos(−t)` has
  -- `3√6 ξ₀ξ₁ξ₂ = −cos 3θ = t`
  set θ := Real.arccos (-t) / 3
  set c := Real.cos θ
  set s := Real.sin θ
  set u := Real.sqrt 3
  set v := Real.sqrt 6
  have hu : u ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hv : v ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hv0 : v ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)).ne'
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h3θ : Real.cos (3 * θ) = -t := by
    rw [show 3 * θ = Real.arccos (-t) by simp only [θ]; ring]
    exact Real.cos_arccos (by linarith [ht.2]) (by linarith [ht.1])
  rw [Real.cos_three_mul] at h3θ
  set ξ : Fin 3 → ℝ := ![(c + u * s) / v, (c - u * s) / v, -2 * c / v] with hξ
  refine ⟨diagState ξ, ⟨tauMap_diagState ξ, ?_, ?_⟩, ?_⟩
  · rw [inner_e0_diagState]
    have : ξ 0 + ξ 1 + ξ 2 = 0 := by
      simp only [hξ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp
      ring
    rw [this]
    simp
  · have : ‖diagState ξ‖ ^ 2 = 1 := by
      rw [norm_sq_diagState]
      simp only [hξ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp
      linear_combination (6 : ℝ) * hcs + 2 * s ^ 2 * hu - hv
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    exact this
  · rw [FE_e0_eq, Ncubic_diagState]
    rw [show (3 * (v : ℂ) * ((ξ 0 * ξ 1 * ξ 2 : ℝ) : ℂ)) =
      ((3 * v * (ξ 0 * ξ 1 * ξ 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    simp only [hξ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    change 4 * c ^ 3 - 3 * c = -t at h3θ
    linear_combination 6 * c * s ^ 2 * hu + 18 * c * hcs - 6 * h3θ - t * hv

/-- The real-algebra comparison at `e₀`: on `J ∩ e₀⊥` (`J0`), `Re F_{e₀}` is Cartan's isoparametric cubic with
scale `√6`: there is a real linear isometry of `J0` onto the traceless octonionic Hermitian matrices
(trace form `Tr(a ∘ b)`) carrying `Re F_{e₀}(y)` to `√6 Tr((a ∘ a) ∘ a)`. -/
theorem albertCartanForm_e0 :
    AlbertCartanForm (fun y : J0 => (FE e0 (y : Space 3 3)).re) (Real.sqrt 6) := by
  have hJ : ∀ y : J0, (y : Space 3 3) ∈ Jset := fun y => y.2.1
  have hy0 : ∀ y : J0, ⟪one, (y : Space 3 3)⟫_ℂ = 0 := fun y => y.2.2
  have htr : ∀ y : J0, jordanTrace (albertCoordInv y) = 0 := by
    intro y
    have h := inner_one_albertCoord (albertCoordInv y)
    rw [albertCoord_albertCoordInv (hJ y), hy0 y] at h
    exact_mod_cast h.symm
  have hinv : ∀ a : TracelessHermitian3, (albertCoord a : Space 3 3) ∈ J0 := by
    intro a
    refine ⟨albertCoord_mem_Jset a, ?_⟩
    rw [inner_one_albertCoord, show jordanTrace (a : Hermitian3) = 0 from LinearMap.mem_ker.1 a.2]
    simp
  let I : J0 ≃ₗ[ℝ] TracelessHermitian3 :=
    { toFun := fun y => ⟨albertCoordInv y, LinearMap.mem_ker.2 (htr y)⟩
      invFun := fun a => ⟨albertCoord a, hinv a⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun r x => Subtype.ext (by simp)
      left_inv := fun y => Subtype.ext (albertCoord_albertCoordInv (hJ y))
      right_inv := fun a => Subtype.ext (albertCoordInv_albertCoord a) }
  have hI : ∀ y : J0, ((I y : TracelessHermitian3) : Hermitian3) = albertCoordInv y := fun _ => rfl
  refine ⟨I, fun x y => ?_, fun x => ?_⟩
  · -- the real inner product of `J0` is `Re ⟪x, y⟫ = Tr(Φx ∘ Φy)`
    rw [hI, hI, Submodule.coe_inner]
    show (⟪(x : Space 3 3), (y : Space 3 3)⟫_ℂ).re = _
    conv_lhs => rw [← albertCoord_albertCoordInv (hJ x), ← albertCoord_albertCoordInv (hJ y)]
    rw [inner_albertCoord, Complex.ofReal_re]
  · -- `Tr((a ∘ a) ∘ a) = ⟪τ x^#, x⟫` for traceless `x = Φ⁻¹ a ∈ J`
    set a := albertCoordInv (x : Space 3 3)
    have hx : (x : Space 3 3) = albertCoord a := (albertCoord_albertCoordInv (hJ x)).symm
    have key : ⟪tauMap (sharpMap x), (x : Space 3 3)⟫_ℂ =
        (jordanTrace (jordanMul (jordanMul a a) a) : ℂ) := by
      have hsq : ⟪tauMap (x : Space 3 3), jsq x⟫_ℂ = ⟪tauMap (x : Space 3 3), sharpMap x⟫_ℂ := by
        rw [jsq, hy0 x, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
          tau_pairing_symm (x : Space 3 3) one, tauMap_one, hy0 x]
        ring
      rw [← inner_one_albertCoord, ← jmul_albertCoord, ← jmul_albertCoord, ← hx, inner_one_jmul,
        tau_pairing_symm (jmul (x : Space 3 3) x), jmul_self, hsq, tau_pairing_symm]
    show (FE e0 (x : Space 3 3)).re = _
    rw [hI, FE_e0, key, ← Complex.ofReal_mul, Complex.ofReal_re]

end QuantumLoops.Measure
