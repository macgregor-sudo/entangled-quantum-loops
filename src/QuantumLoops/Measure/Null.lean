/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.NormalForm
public import QuantumLoops.Triangle.Q

/-!
# The coherent states and the unit maximizers of `r`

The zero and maximum classification from the complex Albert normal form
(Yokota's diagonal form, `QuantumLoops.Measure.quoted_a`) and the formula `eq:triangle:rdiag` (`QuantumLoops.Measure.r_normal`).
Every unit vector is `ζ g (diag(l₁, l₂, l₃), 0, 0)` with `|ζ| = 1`, `g` in compact `E₆` and
`lᵢ ≥ 0`, `l₁² + l₂² + l₃² = 1`; the three statements reduce to elementary facts about the point
`(l₁², l₂², l₃²)` of the simplex.

## Main results

* `Triangle.isCoherent_iff`, `isCoherent_iff_sharpMap`, `Measure.Null.isCoherent_iff_orbit_E11` (the zero and maximum classification):
  a unit vector is coherent iff `q(x) = 0`, iff `x^# = 0`, iff it lies in the orbit of
  `(E₁₁, 0, 0)` under compact `E₆` and the phases.
* `rDet_le` and `rDet_eq_iff_orbit_e0` (the zero and maximum classification): `r ≤ 2/15` on unit vectors, with
  equality exactly on the orbit of `e₀`.
* The coordinate map `albertC` of the statement file is `QuantumLoops.Measure.albertCoord` (an
  abbreviation), so the Albert-coordinate lemmas apply to it directly.
* `stab_e0_jordanAut` (the zero and maximum classification, vector stabilizer): through `albertC`, the stabilizer of
  `e₀` in compact `E₆` is the group of Jordan automorphisms of the Albert algebra (compact `F₄`).
* `ray_stab_e0`, `phase_unique_of_stab_e0` (the zero and maximum classification, ray stabilizer): an element of
  compact `E₆` times a phase that fixes the ray `[e₀]` is a phase times an element fixing `e₀`,
  the phase being unique; so the ray stabilizer is compact `F₄ × U(1)`.
* `exists_overlap_ge` and `overlap_le_iff` (the zero and maximum classification): every unit vector has squared
  overlap at least `1/3` with some coherent state, and all its squared overlaps are at most `1/3`
  exactly when `r(x) = 2/15`.

## References

* H. Freudenthal, *Oktaven, Ausnahmegruppen und Oktavengeometrie*, 1951.
* I. Yokota, *Exceptional Lie groups*, arXiv:0902.0431, 2009, Proposition 3.8.2 (normal form).
* J. M. Landsberg, L. Manivel, *On the projective geometry of rational homogeneous varieties*,
  Comment. Math. Helv. 78 (2003), Sect. 3.3 (the complex Cayley plane as the rank-one elements).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Measure.Null

open Challenge.EntangledLoops
open QuantumLoops.Measure

/-! ## Diagonal elements and the action of the phases and compact `E₆` -/

/-- The element `(Eᵢᵢ, 0, 0)`. -/
def unitEl (i : Fin 3) : Space 3 3 := ofBlocks ![Matrix.single i i 1, 0, 0]

/-- `‖q(diag l, 0, 0)‖² = l₂²l₃² + l₁²l₃² + l₁²l₂²`, from `q(diag l, 0, 0) = (diag(l₂l₃, l₃l₁, l₁l₂), 0, 0)`. -/
theorem norm_sq_qMap_diagState (l : Fin 3 → ℝ) :
    ‖qMap (diagState l)‖ ^ 2 = l 1 ^ 2 * l 2 ^ 2 + l 0 ^ 2 * l 2 ^ 2 + l 0 ^ 2 * l 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [qMap, diagState, Core.block_ofBlocks]
  simp [ofBlocks, Matrix.adjugate_fin_three, Matrix.diagonal]
  simp only [mul_pow, sq_abs]

/-- `⟪(Eᵢᵢ, 0, 0), (diag l, 0, 0)⟫ = lᵢ`. -/
theorem inner_unitEl_diagState (i : Fin 3) (l : Fin 3 → ℝ) : ⟪unitEl i, diagState l⟫_ℂ = (l i : ℂ) := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases i <;> simp [unitEl, diagState, ofBlocks, Matrix.diagonal]

/-- `e₀ = (diag(1/√3, 1/√3, 1/√3), 0, 0)`. -/
theorem e0_eq_diagState : e0 = diagState (fun _ => (Real.sqrt 3)⁻¹) := by
  ext ⟨l, i, j⟩
  fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [e0, one, diagState, ofBlocks, Matrix.diagonal]

/-- If `l` is the indicator of `i`, then `(diag l, 0, 0) = (Eᵢᵢ, 0, 0)`. -/
theorem diagState_eq_unitEl (i : Fin 3) (l : Fin 3 → ℝ) (hl : ∀ j, l j = if j = i then 1 else 0) :
    diagState l = unitEl i := by
  ext ⟨k, a, b⟩
  fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases i <;>
    simp [diagState, unitEl, ofBlocks, Matrix.diagonal, hl]

/-- A phase times an element of compact `E₆` preserves `‖q‖`. -/
theorem norm_qMap_smul_map {ζ : ℂ} (hζ : ‖ζ‖ = 1) {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3}
    (hg : g ∈ compactE6) (y : Space 3 3) : ‖qMap (ζ • g y)‖ = ‖qMap y‖ := by
  -- through `‖x^#‖ = ‖q x‖`, `(c x)^# = c² x^#` and `(g x)^# = τ g τ x^#`
  rw [← norm_sharpMap, ← norm_sharpMap, sharpMap_smul, norm_smul, norm_pow, hζ, one_pow,
    one_mul, (sharp_e hg).1, norm_tauMap, LinearIsometryEquiv.norm_map, norm_tauMap]

/-- A phase times an isometry preserves the norm. -/
theorem norm_smul_map {ζ : ℂ} (hζ : ‖ζ‖ = 1) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (y : Space 3 3) :
    ‖ζ • g y‖ = ‖y‖ := by
  rw [norm_smul, hζ, one_mul, LinearIsometryEquiv.norm_map]

/-- A phase times an isometry preserves the inner product. -/
theorem inner_smul_map {ζ : ℂ} (hζ : ‖ζ‖ = 1) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (u v : Space 3 3) :
    ⟪ζ • g u, ζ • g v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, g.inner_map_map, ← mul_assoc, Complex.conj_mul', hζ]
  simp

/-- A phase times an element of compact `E₆` carries coherent states to coherent states. -/
theorem isCoherent_smul_map {ζ : ℂ} (hζ : ‖ζ‖ = 1) {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3}
    (hg : g ∈ compactE6) {c : Space 3 3} (hc : IsCoherent c) : IsCoherent (ζ • g c) := by
  rw [Triangle.isCoherent_iff] at hc ⊢
  refine ⟨by rw [norm_smul_map hζ, hc.1], ?_⟩
  rw [← norm_eq_zero, norm_qMap_smul_map hζ hg, hc.2, norm_zero]

/-- Each `(Eᵢᵢ, 0, 0)` is a coherent state. -/
theorem isCoherent_unitEl (i : Fin 3) : IsCoherent (unitEl i) := by
  obtain ⟨F, hF, -, hFE⟩ := exists_map_E11 i
  have h := isCoherent_smul_map (ζ := 1) (by simp) hF Measure.isCoherent_E11
  rwa [one_smul, hFE] at h

/-- The normal form the Albert normal forms at a unit vector: `x = ζ g (diag l, 0, 0)` with `|ζ| = 1`,
`g` in compact `E₆`, `lᵢ ≥ 0` and `l₁² + l₂² + l₃² = 1`. -/
theorem exists_normal_unit {x : Space 3 3} (hx : ‖x‖ = 1) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3, g ∈ compactE6 ∧
      ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2 = 1 ∧ x = ζ • g (diagState l) := by
  obtain ⟨ζ, hζ, g, hg, l, hl0, hxl⟩ := quoted_a x
  have hxl' : x = ζ • g (diagState l) := hxl
  refine ⟨ζ, hζ, g, hg, l, hl0, ?_, hxl'⟩
  rw [← norm_sq_diagState, ← norm_smul_map hζ g, ← hxl', hx, one_pow]

/-- An element of compact `E₆` fixing `e₀` commutes with `τ` and preserves the Jordan product
(the sharp map formulas(e), through `g 𝟏 = 𝟏`). -/
theorem stab_e0_commute : ∀ g ∈ compactE6, g e0 = e0 →
    (∀ x, g (tauMap x) = tauMap (g x)) ∧ ∀ x y, g (jmul x y) = jmul (g x) (g y) := by
  intro g hg he
  have h := sharp_e_fix hg (map_one_of_map_e0 he)
  exact ⟨h.1, h.2.2.2⟩

/-! ## Part (a): the coherent states -/

/-- **the zero and maximum classification**, in terms of the sharp map: a vector is coherent iff it is a unit vector
with `x^# = 0` (the rank-one condition of the complexified Albert algebra). -/
theorem isCoherent_iff_sharpMap (x : Space 3 3) : IsCoherent x ↔ ‖x‖ = 1 ∧ sharpMap x = 0 := by
  rw [Triangle.isCoherent_iff, sharpMap_eq_zero_iff]

/-- **the zero and maximum classification**, second equivalence: a vector is coherent iff it lies in the orbit of
`(E₁₁, 0, 0)` under compact `E₆` and the phases. -/
theorem isCoherent_iff_orbit_E11 (x : Space 3 3) :
    IsCoherent x ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, x = ζ • g E11 := by
  constructor
  · intro hc
    obtain ⟨hn, hq⟩ := (Triangle.isCoherent_iff x).1 hc
    obtain ⟨ζ, hζ, g, hg, l, hl0, hl1, hxl⟩ := exists_normal_unit hn
    have hq' : l 1 ^ 2 * l 2 ^ 2 + l 0 ^ 2 * l 2 ^ 2 + l 0 ^ 2 * l 1 ^ 2 = 0 := by
      rw [← norm_sq_qMap_diagState, ← norm_qMap_smul_map hζ hg, ← hxl, hq, norm_zero]
      norm_num
    -- the three products `lᵢlⱼ` vanish, so `l` is the indicator of one index
    have p12 : l 1 * l 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by
      nlinarith [sq_nonneg (l 1 * l 2), sq_nonneg (l 0 * l 2), sq_nonneg (l 0 * l 1)])
    have p02 : l 0 * l 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by
      nlinarith [sq_nonneg (l 1 * l 2), sq_nonneg (l 0 * l 2), sq_nonneg (l 0 * l 1)])
    have p01 : l 0 * l 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by
      nlinarith [sq_nonneg (l 1 * l 2), sq_nonneg (l 0 * l 2), sq_nonneg (l 0 * l 1)])
    have key : ∃ i, ∀ j, l j = if j = i then 1 else 0 := by
      by_cases h0 : l 0 = 0
      · by_cases h1 : l 1 = 0
        · have h2 : l 2 = 1 := by nlinarith [hl0 2]
          exact ⟨2, fun j => by fin_cases j <;> simp [h0, h1, h2]⟩
        · have h2 : l 2 = 0 := (mul_eq_zero.1 p12).resolve_left h1
          have h1' : l 1 = 1 := by nlinarith [hl0 1]
          exact ⟨1, fun j => by fin_cases j <;> simp [h0, h1', h2]⟩
      · have h1 : l 1 = 0 := (mul_eq_zero.1 p01).resolve_left h0
        have h2 : l 2 = 0 := (mul_eq_zero.1 p02).resolve_left h0
        have h0' : l 0 = 1 := by nlinarith [hl0 0]
        exact ⟨0, fun j => by fin_cases j <;> simp [h0', h1, h2]⟩
    obtain ⟨i, hi⟩ := key
    obtain ⟨F, hF, -, hFE⟩ := exists_map_E11 i
    refine ⟨ζ, hζ, F.trans g, compactE6_trans hF hg, ?_⟩
    rw [hxl, diagState_eq_unitEl i l hi, LinearIsometryEquiv.trans_apply, hFE]
    rfl
  · rintro ⟨ζ, hζ, g, hg, rfl⟩
    exact isCoherent_smul_map hζ hg Measure.isCoherent_E11

/-! ## Part (b): the maximum of `r` and the stabilizers -/

/-- **the zero and maximum classification**, bound: `r(x) ≤ 2/15` for every unit vector `x`. -/
theorem rDet_le {x : Space 3 3} (hx : ‖x‖ = 1) : rDet x ≤ 2 / 15 := by
  obtain ⟨ζ, hζ, g, hg, l, -, hl1, hxl⟩ := exists_normal_unit hx
  rw [(r_normal hx hζ hg l hxl).2]
  -- `3 Σ lᵢ⁴ − (Σ lᵢ²)² = Σ_{i<j} (lᵢ² − lⱼ²)² ≥ 0`
  have h1 : (l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2) ^ 2 = 1 := by rw [hl1, one_pow]
  nlinarith [sq_nonneg (l 0 ^ 2 - l 1 ^ 2), sq_nonneg (l 1 ^ 2 - l 2 ^ 2),
    sq_nonneg (l 0 ^ 2 - l 2 ^ 2)]

/-- **the zero and maximum classification**, maximizers: a unit vector attains `r(x) = 2/15` exactly on the orbit
of `e₀` under compact `E₆` and the phases. -/
theorem rDet_eq_iff_orbit_e0 {x : Space 3 3} (hx : ‖x‖ = 1) :
    rDet x = 2 / 15 ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, x = ζ • g e0 := by
  have hs : ((Real.sqrt 3)⁻¹) ^ 2 = 1 / 3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  constructor
  · intro hr
    obtain ⟨ζ, hζ, g, hg, l, hl0, hl1, hxl⟩ := exists_normal_unit hx
    have h4 := (r_normal hx hζ hg l hxl).2
    rw [hr] at h4
    have h1 : (l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2) ^ 2 = 1 := by rw [hl1, one_pow]
    -- equality in `Σ lᵢ⁴ ≥ 1/3` forces `lᵢ² = 1/3` for every `i`
    have hsum : (l 0 ^ 2 - l 1 ^ 2) ^ 2 + (l 1 ^ 2 - l 2 ^ 2) ^ 2 + (l 0 ^ 2 - l 2 ^ 2) ^ 2 = 0 := by
      nlinarith
    have d01 : l 0 ^ 2 - l 1 ^ 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by
      nlinarith [sq_nonneg (l 0 ^ 2 - l 1 ^ 2), sq_nonneg (l 1 ^ 2 - l 2 ^ 2),
        sq_nonneg (l 0 ^ 2 - l 2 ^ 2)])
    have d12 : l 1 ^ 2 - l 2 ^ 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by
      nlinarith [sq_nonneg (l 0 ^ 2 - l 1 ^ 2), sq_nonneg (l 1 ^ 2 - l 2 ^ 2),
        sq_nonneg (l 0 ^ 2 - l 2 ^ 2)])
    have hsq : ∀ i, l i ^ 2 = 1 / 3 := by
      intro i; fin_cases i <;> simp <;> linarith
    have hl : l = fun _ => (Real.sqrt 3)⁻¹ := by
      funext i
      exact (pow_left_inj₀ (hl0 i) (by positivity) two_ne_zero).1 (by rw [hsq i, hs])
    refine ⟨ζ, hζ, g, hg, ?_⟩
    rw [hxl, hl, ← e0_eq_diagState]
  · rintro ⟨ζ, hζ, g, hg, rfl⟩
    have hxl : ζ • g e0 = ζ • g (diagState fun _ => (Real.sqrt 3)⁻¹) := by rw [← e0_eq_diagState]
    rw [(r_normal hx hζ hg _ hxl).2]
    have h4 : ((Real.sqrt 3)⁻¹) ^ 4 = 1 / 9 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs]; norm_num
    rw [h4]
    norm_num

/-- **the zero and maximum classification**, vector stabilizer, first direction (the real Albert coordinate map): an element of
compact `E₆` fixing `e₀` restricts through `albertC` to a Jordan automorphism of the Albert
algebra. -/
theorem stab_e0_jordanAut :
    ∀ g ∈ compactE6, g e0 = e0 → ∃ f : Hermitian3 ≃ₗ[ℝ] Hermitian3,
      (∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) ∧ ∀ y, g (albertC y) = albertC (f y) := by
  exact fun g hg he => (stab_e0_commute g hg he).elim fun hτ hm => exists_jordanAut_of_commute g hτ hm

/-- **the zero and maximum classification**, vector stabilizer, second direction (the real Albert coordinate map): every Jordan
automorphism of the Albert algebra extends through `albertC` to a unique element of compact `E₆`
fixing `e₀`. -/
theorem jordanAut_extends_albertC :
    ∀ f : Hermitian3 ≃ₗ[ℝ] Hermitian3, (∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) →
      ∃! g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3,
        g ∈ compactE6 ∧ g e0 = e0 ∧ ∀ y, g (albertC y) = albertC (f y) := by
  exact jordanAut_extends

/-- **the zero and maximum classification**, ray stabilizer: if a phase times an element of compact `E₆` carries
`e₀` into its ray, it equals another phase times an element of compact `E₆` fixing `e₀`. -/
theorem ray_stab_e0 :
    ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ g ∈ compactE6, (∃ c : ℂ, ζ • g e0 = c • e0) →
      ∃ ζ' : ℂ, ‖ζ'‖ = 1 ∧ ∃ h ∈ compactE6, h e0 = e0 ∧ ∀ x, ζ • g x = ζ' • h x := by
  rintro ζ hζ g hg ⟨c, hc⟩
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  -- `g e₀ = ω e₀` with `ω = c/ζ`; preservation of `N` and `N(e₀) ≠ 0` give `ω³ = 1`
  set ω := ζ⁻¹ * c with hωdef
  have hge : g e0 = ω • e0 := by
    rw [hωdef, mul_smul, ← hc, smul_smul, inv_mul_cancel₀ hζ0, one_smul]
  have hN0 : Ncubic e0 ≠ 0 := by
    rw [e0, Ncubic_smul, Ncubic_one]; simp
  have hω3 : ω ^ 3 = 1 := by
    have h := hg e0
    rw [hge, Ncubic_smul] at h
    exact (mul_eq_right₀ hN0).1 h
  have hω : ‖ω‖ = 1 := by
    have h : ‖ω‖ ^ 3 = 1 := by rw [← norm_pow, hω3]; exact NormOneClass.norm_one
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have hω0 : ω ≠ 0 := by rintro h; rw [h, norm_zero] at hω; exact zero_ne_one hω
  -- `h = ω⁻¹ g` lies in compact `E₆` and fixes `e₀`, and `ζ g = (ζ ω) h`
  let S : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3 :=
    { LinearEquiv.smulOfUnit (Units.mk0 ω⁻¹ (inv_ne_zero hω0)) with
      norm_map' := fun x => by
        change ‖ω⁻¹ • x‖ = ‖x‖
        rw [norm_smul, norm_inv, hω, inv_one, one_mul] }
  have hS : ∀ x, S x = ω⁻¹ • x := fun _ => rfl
  refine ⟨ζ * ω, by rw [norm_mul, hζ, hω, one_mul], g.trans S, ?_, ?_, ?_⟩
  · intro x
    rw [LinearIsometryEquiv.trans_apply, hS, Ncubic_smul, hg, inv_pow, hω3, inv_one, one_mul]
  · rw [LinearIsometryEquiv.trans_apply, hS, hge, smul_smul, inv_mul_cancel₀ hω0, one_smul]
  · intro x
    rw [LinearIsometryEquiv.trans_apply, hS, smul_smul, mul_assoc, mul_inv_cancel₀ hω0, mul_one]

/-- **the zero and maximum classification**, uniqueness of the phase: if `ζ h = ζ' h'` with `h`, `h'` fixing `e₀`,
then `ζ = ζ'`; so the ray stabilizer is a direct product `F₄ × U(1)`. -/
theorem phase_unique_of_stab_e0 :
    ∀ (ζ ζ' : ℂ) (h h' : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3), ‖ζ‖ = 1 → ‖ζ'‖ = 1 → h ∈ compactE6 →
      h' ∈ compactE6 → h e0 = e0 → h' e0 = e0 → (∀ x, ζ • h x = ζ' • h' x) → ζ = ζ' := by
  intro ζ ζ' h h' _ _ _ _ he he' hx
  have hx0 := hx e0
  rw [he, he'] at hx0
  have he0 : e0 ≠ 0 := fun h0 => by simpa [h0] using norm_e0
  exact smul_left_injective ℂ he0 hx0

/-! ## Part (c): overlaps with coherent states -/

/-- **the zero and maximum classification**, lower bound: every unit vector has squared overlap at least `1/3` with
some coherent state. -/
theorem exists_overlap_ge {x : Space 3 3} (hx : ‖x‖ = 1) :
    ∃ c, IsCoherent c ∧ 1 / 3 ≤ ‖⟪c, x⟫_ℂ‖ ^ 2 := by
  obtain ⟨ζ, hζ, g, hg, l, -, hl1, hxl⟩ := exists_normal_unit hx
  -- some `lᵢ²` is at least the mean `1/3`; then take `c = ζ g (Eᵢᵢ, 0, 0)`
  have hi : ∃ i, 1 / 3 ≤ l i ^ 2 := by
    by_contra hcon
    push Not at hcon
    linarith [hcon 0, hcon 1, hcon 2]
  obtain ⟨i, hi⟩ := hi
  refine ⟨ζ • g (unitEl i), isCoherent_smul_map hζ hg (isCoherent_unitEl i), ?_⟩
  rwa [hxl, inner_smul_map hζ, inner_unitEl_diagState, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **the zero and maximum classification**, equality case: all squared overlaps of a unit vector with coherent
states are at most `1/3` exactly when `r(x) = 2/15`. -/
theorem overlap_le_iff {x : Space 3 3} (hx : ‖x‖ = 1) :
    (∀ c, IsCoherent c → ‖⟪c, x⟫_ℂ‖ ^ 2 ≤ 1 / 3) ↔ rDet x = 2 / 15 := by
  constructor
  · intro h
    obtain ⟨ζ, hζ, g, hg, l, -, hl1, hxl⟩ := exists_normal_unit hx
    -- the overlaps with the coherent states `ζ g (Eᵢᵢ, 0, 0)` are the `lᵢ`
    have hi : ∀ i, l i ^ 2 ≤ 1 / 3 := fun i => by
      have h' := h _ (isCoherent_smul_map hζ hg (isCoherent_unitEl i))
      rwa [hxl, inner_smul_map hζ, inner_unitEl_diagState, Complex.norm_real, Real.norm_eq_abs,
        sq_abs] at h'
    have e0' : l 0 ^ 2 = 1 / 3 := by linarith [hi 0, hi 1, hi 2]
    have e1' : l 1 ^ 2 = 1 / 3 := by linarith [hi 0, hi 1, hi 2]
    have e2' : l 2 ^ 2 = 1 / 3 := by linarith [hi 0, hi 1, hi 2]
    rw [(r_normal hx hζ hg l hxl).1, e0', e1', e2']
    norm_num
  · intro hr c hc
    obtain ⟨ζ, hζ, g, hg, rfl⟩ := (rDet_eq_iff_orbit_e0 hx).1 hr
    have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
    -- move `c` back by `(ζ g)⁻¹` and use `eq:prep:overlap` at `e₀`
    have hc' : IsCoherent (ζ⁻¹ • g.symm c) :=
      isCoherent_smul_map (by rw [norm_inv, hζ, inv_one]) (compactE6_symm hg) hc
    have hcc : c = ζ • g (ζ⁻¹ • g.symm c) := by
      rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hζ0,
        one_smul]
    rw [hcc, inner_smul_map hζ, norm_inner_symm, (overlap_e0 hc').1]
    exact (overlap_e0 hc').2

end QuantumLoops.Measure.Null
