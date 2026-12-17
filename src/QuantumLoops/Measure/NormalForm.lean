/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.NormalFormGroup
public import QuantumLoops.Triangle.Q

/-!
# Normal forms on `ℂ²⁷` and on its real form `J`

The Albert normal forms and the detection formula in diagonal coordinates.

## Main results

* `quoted_a` (the Albert normal forms): every `x ∈ ℂ²⁷` is `ζ g (diag(l₁, l₂, l₃), 0, 0)` with `|ζ| = 1`,
  `g` in compact `E₆` and `lᵢ ≥ 0`.
* `quoted_b` (the Albert normal forms): every `y ∈ J` is `h (diag(ξ₁, ξ₂, ξ₃), 0, 0)` with `h` in compact
  `E₆` fixing `e₀` (compact `F₄`, by the real Albert coordinate map) and `ξᵢ` real.
* `quoted_c` (the Albert normal forms): the trace-one idempotents of `J` are exactly the images of
  `(E₁₁, 0, 0)` under compact `F₄`; so `F₄` acts transitively on them (`quoted_c_transitive`).
* `r_normal` (`eq:triangle:rdiag`): at a unit vector in normal form,
  `r(x) = (2/5)(l₁²l₂² + l₂²l₃² + l₃²l₁²) = (1/5)(1 − l₁⁴ − l₂⁴ − l₃⁴)`.

## References

* O. Loos, *Bounded symmetric domains and Jordan pairs*, Univ. of California, Irvine, 1977
  (the spectral theorem behind (a)).
* I. Yokota, *Exceptional Lie groups*, arXiv:0902.0431, 2009, Lemma 3.8.1, Proposition 3.8.2 (a),
  Proposition 2.8.2 (b), Theorem 2.8.3 (c).
* H. Freudenthal, *Oktaven, Ausnahmegruppen und Oktavengeometrie*, 1951 (b).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Measure

open Challenge.EntangledLoops

/-! ## Diagonal elements -/

/-- The Jordan square of a diagonal element: `(diag ξ, 0, 0) ∘ (diag ξ, 0, 0) = (diag ξ², 0, 0)`. -/
lemma jsq_diagonal (ξ : Fin 3 → ℂ) :
    jsq (ofBlocks ![Matrix.diagonal ξ, 0, 0]) =
      ofBlocks ![Matrix.diagonal (fun i => ξ i ^ 2), 0, 0] := by
  ext ⟨l, i, j⟩
  simp only [jsq, inner_one_eq, sharpMap, Core.block_ofBlocks, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [ofBlocks, one, Matrix.adjugate_fin_three, Matrix.diagonal] <;> ring

/-- `(E₁₁, 0, 0)` is an idempotent of `(J, ∘)`. -/
lemma jmul_E11 : jmul E11 E11 = E11 := by
  rw [jmul_self]
  ext ⟨l, i, j⟩
  simp only [jsq, inner_one_eq, sharpMap, E11, Core.block_ofBlocks, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [ofBlocks, one, Matrix.adjugate_fin_three]

/-- `Tr(E₁₁, 0, 0) = 1`. -/
lemma inner_one_E11 : ⟪one, E11⟫_ℂ = 1 := by
  rw [inner_one_eq]
  simp [E11, ofBlocks]

/-- A frame change by one special unitary `U` on all three sites conjugates the first block of
`(M, 0, 0)`. -/
lemma frameAction_const_ofBlocks (U : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Core.frameAction (fun _ => U) (ofBlocks ![M, 0, 0]) =
      ofBlocks ![(U : Matrix (Fin 3) (Fin 3) ℂ) * M * star (U : Matrix (Fin 3) (Fin 3) ℂ), 0, 0] := by
  apply Core.ext_block
  intro l
  fin_cases l <;> simp [Core.block_frameAction]

/-- For each `i` some element of compact `E₆` fixing `e₀` carries `(E₁₁, 0, 0)` to `(Eᵢᵢ, 0, 0)`:
a frame change by a signed permutation matrix. -/
lemma exists_map_E11 (i : Fin 3) :
    ∃ F : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3, F ∈ compactE6 ∧ F e0 = e0 ∧
      F E11 = ofBlocks ![Matrix.single i i 1, 0, 0] := by
  have key : ∀ P : Matrix (Fin 3) (Fin 3) ℂ, P * star P = 1 → P.det = 1 →
      P * Matrix.single 0 0 1 * star P = Matrix.single i i 1 →
      ∃ F : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3, F ∈ compactE6 ∧ F e0 = e0 ∧
        F E11 = ofBlocks ![Matrix.single i i 1, 0, 0] := by
    intro P hPu hPd hPs
    let U : Matrix.specialUnitaryGroup (Fin 3) ℂ :=
      ⟨P, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr hPu, hPd⟩⟩
    refine ⟨Core.frameAction (fun _ => U), frameAction_mem_compactE6 _, ?_, ?_⟩
    · rw [e0, map_smul]
      congr 1
      change Core.frameAction (fun _ => U) (ofBlocks ![1, 0, 0]) = ofBlocks ![1, 0, 0]
      rw [frameAction_const_ofBlocks]
      simp [U, hPu]
    · change Core.frameAction (fun _ => U) (ofBlocks ![Matrix.single 0 0 1, 0, 0]) = _
      rw [frameAction_const_ofBlocks]
      simp [U, hPs]
  fin_cases i
  · refine key 1 (by simp) (by simp) (by simp)
  · refine key !![0, -1, 0; 1, 0, 0; 0, 0, 1] ?_ ?_ ?_
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
    · simp [Matrix.det_fin_three]
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Matrix.single_apply, Matrix.vecMul, dotProduct]
  · refine key !![0, 0, -1; 0, 1, 0; 1, 0, 0] ?_ ?_ ?_
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
    · simp [Matrix.det_fin_three]
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Matrix.single_apply, Matrix.vecMul, dotProduct]

/-! ## The normal forms -/

/-- **the Albert normal forms** (Freudenthal; Yokota, Proposition 2.8.2). Every element `y` of the real
form `J` is `h (diag(ξ₁, ξ₂, ξ₃), 0, 0)` with `ξᵢ` real and `h` in compact `E₆` fixing `e₀`, that is,
in compact `F₄`. -/
theorem quoted_b (y : Space 3 3) (hy : y ∈ Jset) :
    ∃ h : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3, h ∈ compactE6 ∧ h e0 = e0 ∧
      ∃ ξ : Fin 3 → ℝ, y = h (ofBlocks ![Matrix.diagonal (fun i => (ξ i : ℂ)), 0, 0]) := by
  obtain ⟨g, hg, hge, ξ, hgy⟩ := exists_diagonalize y hy
  refine ⟨g.symm, compactE6_symm hg, ?_, ξ, ?_⟩
  · conv_lhs => rw [← hge]
    exact g.symm_apply_apply e0
  · rw [← hgy, LinearIsometryEquiv.symm_apply_apply]

/-- **the Albert normal forms** (Yokota, Theorem 2.8.3). An element `p` of `ℂ²⁷` is an idempotent of
trace one of `(J, ∘)` if and only if `p = h (E₁₁, 0, 0)` for some `h` in compact `E₆` fixing `e₀`
(compact `F₄`). -/
theorem quoted_c (p : Space 3 3) :
    (p ∈ Jset ∧ jmul p p = p ∧ ⟪one, p⟫_ℂ = 1) ↔
      ∃ h : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3, h ∈ compactE6 ∧ h e0 = e0 ∧ p = h E11 := by
  constructor
  · rintro ⟨hpJ, hpp, hpt⟩
    -- diagonalize `p` by `k`; the image `(diag ξ, 0, 0)` is again a trace-one idempotent
    obtain ⟨k, hk, hke, ξ, hkp⟩ := exists_diagonalize p hpJ
    have hk1 := map_one_of_map_e0 hke
    obtain ⟨-, -, -, hkm⟩ := sharp_e_fix hk hk1
    set d := ofBlocks ![Matrix.diagonal (fun i => (ξ i : ℂ)), 0, 0] with hd
    have hdd : jsq d = d := by rw [← jmul_self, ← hkp, ← hkm, hpp]
    have hdt : ⟪one, d⟫_ℂ = 1 := by rw [← hkp, inner_one_map hk1, hpt]
    rw [hd, jsq_diagonal] at hdd
    have hsq : ∀ i, ξ i * (ξ i - 1) = 0 := by
      intro i
      have h := congrArg (fun z : Space 3 3 => z (0, i, i)) hdd
      simp only [ofBlocks] at h
      have h' : ((ξ i ^ 2 : ℝ) : ℂ) = (ξ i : ℂ) := by simpa using h
      have h'' := Complex.ofReal_injective h'
      linear_combination h''
    have hsum : ξ 0 + ξ 1 + ξ 2 = 1 := by
      rw [inner_one_eq] at hdt
      have h' : ((ξ 0 + ξ 1 + ξ 2 : ℝ) : ℂ) = 1 := by simpa [hd, ofBlocks] using hdt
      exact_mod_cast h'
    -- `d` is `(Eᵢᵢ, 0, 0)` for one `i`
    have hdi : ∃ i, d = ofBlocks ![Matrix.single i i 1, 0, 0] := by
      have key : ∀ i, (∀ j, ξ j = if j = i then 1 else 0) →
          ∃ i, d = ofBlocks ![Matrix.single i i 1, 0, 0] := by
        intro i hξ
        refine ⟨i, ?_⟩
        rw [hd]
        congr 2
        ext a b
        rw [Matrix.diagonal_apply, Matrix.single_apply, hξ]
        by_cases hab : a = b
        · subst hab
          by_cases hai : a = i
          · subst hai; simp
          · simp [hai, Ne.symm hai]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hab), eq_comm, ite_eq_right_iff]
          rintro ⟨rfl, rfl⟩
          exact absurd rfl hab
      rcases mul_eq_zero.mp (hsq 0) with a | a <;> rcases mul_eq_zero.mp (hsq 1) with b | b <;>
        rcases mul_eq_zero.mp (hsq 2) with c | c
      all_goals first
        | (exfalso; linarith)
        | (apply key 0; intro j; fin_cases j <;> simp <;> linarith)
        | (apply key 1; intro j; fin_cases j <;> simp <;> linarith)
        | (apply key 2; intro j; fin_cases j <;> simp <;> linarith)
    obtain ⟨i, hdi⟩ := hdi
    obtain ⟨F, hF, hFe, hFE⟩ := exists_map_E11 i
    refine ⟨F.trans k.symm, compactE6_trans hF (compactE6_symm hk), ?_, ?_⟩
    · rw [LinearIsometryEquiv.trans_apply, hFe]
      conv_lhs => rw [← hke]
      exact k.symm_apply_apply e0
    · rw [LinearIsometryEquiv.trans_apply, hFE, ← hdi, hkp.symm, LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨h, hh, he, rfl⟩
    have h1 := map_one_of_map_e0 he
    obtain ⟨-, -, hJ, hm⟩ := sharp_e_fix hh h1
    exact ⟨hJ.mapsTo tauMap_E11, by rw [← hm, jmul_E11], by rw [inner_one_map h1, inner_one_E11]⟩

/-- **the Albert normal forms**, transitivity: compact `F₄` (the elements of compact `E₆` fixing `e₀`)
acts transitively on the idempotents of trace one of `(J, ∘)`. -/
theorem quoted_c_transitive (p p' : Space 3 3) (hp : p ∈ Jset ∧ jmul p p = p ∧ ⟪one, p⟫_ℂ = 1)
    (hp' : p' ∈ Jset ∧ jmul p' p' = p' ∧ ⟪one, p'⟫_ℂ = 1) :
    ∃ h : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3, h ∈ compactE6 ∧ h e0 = e0 ∧ h p = p' := by
  obtain ⟨h, hh, he, rfl⟩ := (quoted_c p).mp hp
  obtain ⟨h', hh', he', rfl⟩ := (quoted_c p').mp hp'
  refine ⟨h.symm.trans h', compactE6_trans (compactE6_symm hh) hh', ?_, ?_⟩
  · rw [LinearIsometryEquiv.trans_apply]
    conv_lhs => rw [← he]
    rw [LinearIsometryEquiv.symm_apply_apply, he']
  · rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]

/-- **the Albert normal forms** (Loos; Yokota, Lemma 3.8.1 and Proposition 3.8.2). Every `x ∈ ℂ²⁷` is
`ζ g (diag(l₁, l₂, l₃), 0, 0)` with `|ζ| = 1`, `g` in compact `E₆` and `l₁, l₂, l₃ ≥ 0`. -/
theorem quoted_a (x : Space 3 3) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3, g ∈ compactE6 ∧
      ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧
        x = ζ • g (ofBlocks ![Matrix.diagonal (fun i => (l i : ℂ)), 0, 0]) := by
  -- `y` maximizes `Re Tr` on the orbit of `x`
  obtain ⟨y, hxy, hmax⟩ := exists_reach_max x
  -- write `y = u + i v` with `u, v ∈ J` and diagonalize `v` by `k` in compact `F₄`
  have hu : jRe y ∈ Jset := jRe_mem y
  obtain ⟨k, hk, hke, ξ, hkv⟩ := exists_diagonalize (jIm y) (jIm_mem y)
  have hk1 := map_one_of_map_e0 hke
  obtain ⟨hkτ, -, -, -⟩ := sharp_e_fix hk hk1
  have hku : k (jRe y) ∈ Jset := map_mem_Jset_of_commute k hkτ hu
  have hy1 : k y = k (jRe y) + Complex.I • ofBlocks ![Matrix.diagonal (fun i => (ξ i : ℂ)), 0, 0] := by
    conv_lhs => rw [← jRe_add_I_jIm y]
    rw [map_add, map_smul, hkv]
  have hxy1 : Reach x (k y) := reach_trans hxy (reach_of_mem hk y)
  -- the diagonal entries of the first block of `k y` are `aᵢ + i ξᵢ` with `aᵢ` real
  set w : Fin 3 → ℂ := fun i => k y (0, i, i) with hw_def
  have hw : ∀ i, w i = ((k (jRe y) (0, i, i)).re : ℂ) + Complex.I * (ξ i : ℂ) := by
    intro i
    simp only [hw_def, hy1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    · exact Complex.ext rfl (by simpa using im_diag_eq_zero_of_mem_Jset hku i)
    · simp [ofBlocks]
  -- turn each diagonal entry into its absolute value by a row phase
  set D : Fin 3 → ℂ := fun i => if w i = 0 then 1 else conj (w i) / (‖w i‖ : ℂ) with hD_def
  have hD : ∀ i, ‖D i‖ = 1 := by
    intro i
    by_cases h0 : w i = 0
    · simp [hD_def, h0]
    · simp [hD_def, h0]
  have hDw : ∀ i, D i * w i = (‖w i‖ : ℂ) := by
    intro i
    by_cases h0 : w i = 0
    · simp [hD_def, h0]
    · have hn : (‖w i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
      simp only [hD_def, h0, ite_false]
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj', div_eq_iff hn]
      ring
  obtain ⟨y2, h12, hb0, -, -⟩ := exists_reach_rowPhase (k y) D hD
  have hle := hmax y2 (reach_trans hxy1 h12)
  have ht1 : ⟪one, k y⟫_ℂ = ⟪one, y⟫_ℂ := inner_one_map hk1 y
  have hdiag : ∀ (z : Space 3 3), ⟪one, z⟫_ℂ = ∑ i, z (0, i, i) := by
    intro z
    rw [inner_one_eq, Fin.sum_univ_three]
  have hy2 : ∀ i, y2 (0, i, i) = D i * w i := by
    intro i
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i i) hb0
    simpa [block, Matrix.diagonal_mul, hw_def] using h
  rw [← ht1, hdiag, hdiag] at hle
  simp only [hy2, hDw, Fin.sum_univ_three, Complex.add_re, Complex.ofReal_re] at hle
  -- maximality forces `|wᵢ| = Re wᵢ`, hence `ξᵢ = 0`
  have hre : ∀ i, (w i).re ≤ ‖w i‖ := fun i => Complex.re_le_norm (w i)
  have hw' : ∀ i, (k y (0, i, i)).re = (w i).re := fun i => rfl
  rw [hw', hw', hw'] at hle
  have heq : ∀ i, ‖w i‖ = (w i).re := by
    intro i
    have := hre 0
    have := hre 1
    have := hre 2
    fin_cases i <;> simp <;> linarith
  have hξ : ∀ i, ξ i = 0 := by
    intro i
    have h2 := Complex.sq_norm (w i)
    rw [heq i, Complex.normSq_apply] at h2
    have him : (w i).im = ξ i := by rw [hw i]; simp
    rw [him] at h2
    nlinarith [h2]
  -- so `y ∈ J`
  have hv0 : jIm y = 0 := by
    apply k.injective
    rw [hkv, map_zero]
    simp [hξ]
    ext ⟨l, i, j⟩
    fin_cases l <;> simp [ofBlocks]
  have hyJ : y ∈ Jset := by
    rw [← jRe_add_I_jIm y, hv0, smul_zero, add_zero]
    exact hu
  -- diagonalize `y` and make the entries nonnegative by signs
  obtain ⟨k', hk', -, μ, hk'y⟩ := exists_diagonalize y hyJ
  set S : Fin 3 → ℂ := fun i => if 0 ≤ μ i then 1 else -1 with hS_def
  have hS : ∀ i, ‖S i‖ = 1 := by
    intro i
    by_cases h : 0 ≤ μ i <;> simp [hS_def, h]
  obtain ⟨y3, h3, hb30, hb31, hb32⟩ := exists_reach_rowPhase (k' y) S hS
  have hy3 : y3 = ofBlocks ![Matrix.diagonal (fun i => ((|μ i| : ℝ) : ℂ)), 0, 0] := by
    have e0' : block y3 0 = Matrix.diagonal (fun i => ((|μ i| : ℝ) : ℂ)) := by
      rw [hb30, hk'y]
      simp only [Core.block_ofBlocks, Matrix.cons_val_zero, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases h : 0 ≤ μ i
      · simp [hS_def, h, abs_of_nonneg h]
      · simp [hS_def, h, abs_of_neg (not_le.mp h)]
    have e1' : block y3 1 = 0 := hb31 (by rw [hk'y]; simp)
    have e2' : block y3 2 = 0 := hb32 (by rw [hk'y]; simp)
    apply Core.ext_block
    intro l
    fin_cases l
    · simpa using e0'
    · simpa using e1'
    · simpa using e2'
  obtain ⟨ζ, hζ, g, hg, hx⟩ := reach_symm (reach_trans hxy (reach_trans (reach_of_mem hk' y) h3))
  exact ⟨ζ, hζ, g, hg, fun i => |μ i|, fun i => abs_nonneg _, hy3 ▸ hx⟩

/-- **`eq:triangle:rdiag`**. At a unit vector `x = ζ g (diag(l₁, l₂, l₃), 0, 0)` with `|ζ| = 1` and
`g` in compact `E₆` (`l` real, of any sign),
`r(x) = (2/5)(l₁²l₂² + l₂²l₃² + l₃²l₁²) = (1/5)(1 − l₁⁴ − l₂⁴ − l₃⁴)`, by `r(x) = (2/5)‖q(x)‖²`
(`Triangle.rDet_eq`). -/
theorem r_normal {x : Space 3 3} (hx1 : ‖x‖ = 1)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6) (l : Fin 3 → ℝ)
    (hx : x = ζ • g (ofBlocks ![Matrix.diagonal (fun i => (l i : ℂ)), 0, 0])) :
    rDet x = 2 / 5 * (l 0 ^ 2 * l 1 ^ 2 + l 1 ^ 2 * l 2 ^ 2 + l 2 ^ 2 * l 0 ^ 2) ∧
      rDet x = 1 / 5 * (1 - l 0 ^ 4 - l 1 ^ 4 - l 2 ^ 4) := by
  set d := ofBlocks ![Matrix.diagonal (fun i => (l i : ℂ)), 0, 0] with hd
  -- the phase and `g` preserve `‖q‖` (through `‖x^#‖ = ‖q x‖` and `(g x)^# = τ g τ x^#`) and `‖·‖`
  have hq : ‖qMap x‖ = ‖qMap d‖ := by
    rw [hx, ← norm_sharpMap, ← norm_sharpMap, sharpMap_smul, norm_smul, norm_pow, hζ, one_pow,
      one_mul, (sharp_e hg).1, norm_tauMap, LinearIsometryEquiv.norm_map, norm_tauMap]
  have hn : ‖x‖ = ‖d‖ := by rw [hx, norm_smul, hζ, one_mul, LinearIsometryEquiv.norm_map]
  -- `q (diag l, 0, 0) = (diag(l₂l₃, l₃l₁, l₁l₂), 0, 0)`
  have hqd : ‖qMap d‖ ^ 2 = l 1 ^ 2 * l 2 ^ 2 + l 0 ^ 2 * l 2 ^ 2 + l 0 ^ 2 * l 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [qMap, hd, Core.block_ofBlocks]
    simp [ofBlocks, Matrix.adjugate_fin_three, Matrix.diagonal]
    simp only [mul_pow, sq_abs]
  have hdn : ‖d‖ ^ 2 = l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp [hd, ofBlocks, Matrix.diagonal]
  have h1 : l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2 = 1 := by rw [← hdn, ← hn, hx1, one_pow]
  have hr' : rDet x = 2 / 5 * (l 0 ^ 2 * l 1 ^ 2 + l 1 ^ 2 * l 2 ^ 2 + l 2 ^ 2 * l 0 ^ 2) := by
    rw [Triangle.rDet_eq, hq, hqd]
    ring
  refine ⟨hr', ?_⟩
  rw [hr']
  have h1' : (l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2) ^ 2 = 1 := by rw [h1, one_pow]
  linear_combination (1 / 5 : ℝ) * h1'

/-! ## Diagonal elements -/

/-- The diagonal element `(diag(l₀, l₁, l₂), 0, 0)` with real `l`. -/
def diagState (l : Fin 3 → ℝ) : Space 3 3 :=
  ofBlocks ![Matrix.diagonal (fun i => (l i : ℂ)), 0, 0]

/-- `‖(diag l, 0, 0)‖² = l₀² + l₁² + l₂²`. -/
theorem norm_sq_diagState (l : Fin 3 → ℝ) : ‖diagState l‖ ^ 2 = l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp [diagState, ofBlocks, Matrix.diagonal]

end QuantumLoops.Measure
