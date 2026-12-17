/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.RealBase

/-!
# A compact real form from a unit maximizer of `r`

The real-algebra comparison collected in separate statements for a unit vector `e`
with `r(e) = 2/15` (a unit maximizer of `r`). Every such `e` is `ζ g e₀` with `|ζ| = 1` and `g` in
compact `E₆` (`exists_phase_of_rDet_max`); the map `V x = ζ g x` carries every object at `e₀` to the
one at `e` (`QuantumLoops.Measure.Transport`), and each clause follows from its form at `e₀`
(`QuantumLoops.Measure.RealBase`).

## Main results

* (b) `tauE_add`, `tauE_smul` (every `e`), `norm_tauE`, `tauE_tauE`, `tauE_self`, `rDet_tauE`,
  `tauE_map_of_stab`: `τ_e` is an antiunitary involution fixing `e`, preserving `r`, whose fixed
  space is invariant under the vector stabilizer of `e`.
* (c) `albert_real_form_e`: the fixed space of `τ_e` with `∘_e`, unit `𝟏_e` and trace `Tr_e` is
  the Albert algebra; `idempotent_iff_coherent_e`, `coherent_overlap_iff_e`: its primitive
  idempotents are the coherent `c` with `⟪e, c⟫ = 1/√3`, equivalently the coherent `c` fixed by
  `τ_e` with `⟪e, c⟫ > 0`.
* (a) `exists_coherent_overlap_e`, `coherent_overlap_transitive_e`: the coherent rays with
  `|⟪e, c⟫|² = 1/3` are nonempty and form one orbit of the vector stabilizer of `e`.
* (d) `FE_angular_e`, `image_FE_e`, `albertCartanForm_e`: the angular formula, the range `[−1, 1]`
  of `F_e`, and `F_e` on `J_e ∩ e⊥` is Cartan's cubic with scale `√6`.
* `reflection_e`: `thm:reflection` at a unit maximizer.
* `norm_rDet_u_pm`: (d), the sentence on `u± = e/√3 ± √(2/3) y`: both are unit vectors and
  `r(u±) = (8/135)(1 ∓ F_e(y))`.
* `tauE_smul_base`, `tauE_smul_base_eq_self_iff`: the phase dependence of the conjugation,
  `τ_{ζe} = ζ² τ_e` and `J_{ζe} = ζ J_e`; `exists_other_conjugation`: preserving `r` and fixing
  `e` do not determine `τ_e`, another antiunitary involution has both properties.
* `reversal_of_refState`: link reversal as a reflection: every reversed loop of the
  triangle is the reversal of a reference state in the direction of the unit maximizer given by
  the reversed link block, with the largest value `16/135` that such reversals attain, and the
  ray of the reference state lies in the compact Cayley plane of that maximizer.

The value `2/15` is the maximum of `r` on unit vectors (`Null.rDet_le`, the zero and maximum classification), which
is why a unit `e` with `r(e) = 2/15` is called a unit maximizer.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Measure

open Challenge.EntangledLoops

/-! ## Additivity and conjugate linearity of `τ_e`, for every `e` -/

/-- `w ⊙ z` is additive in `w`. -/
theorem symTensor_add_left (w w' z : Space 3 3) :
    symTensor (w + w') z = symTensor w z + symTensor w' z := by
  ext ι
  simp only [symTensor, PiLp.add_apply]
  ring

/-- `w ⊙ z` is linear in `w`. -/
theorem symTensor_smul_left (c : ℂ) (w z : Space 3 3) :
    symTensor (c • w) z = c • symTensor w z := by
  ext ι
  simp only [symTensor, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `τ_e` is additive, for every vector `e`. -/
theorem tauE_add (e w z : Space 3 3) : tauE e (w + z) = tauE e w + tauE e z := by
  apply ext_inner_right ℂ
  intro u
  rw [inner_add_left, inner_tauE, inner_tauE, inner_tauE, symTensor_add_left, map_add,
    inner_add_right, trE, trE, inner_add_right]
  simp only [trE]
  ring

/-- `τ_e` is conjugate linear, for every vector `e`. -/
theorem tauE_smul (e : Space 3 3) (c : ℂ) (w : Space 3 3) : tauE e (c • w) = star c • tauE e w := by
  apply ext_inner_right ℂ
  intro u
  rw [inner_smul_left, inner_tauE, inner_tauE, symTensor_smul_left, map_smul, inner_smul_right,
    trE, inner_smul_right, Complex.star_def, Complex.conj_conj]
  simp only [trE]
  ring

/-! ## The maps `V = ζ g` and `V⁻¹`, as real linear maps -/

/-- `V y = ζ g y`, as a real linear map. -/
def phaseMap (ζ : ℂ) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) : Space 3 3 →ₗ[ℝ] Space 3 3 :=
  ((ζ • g.toLinearEquiv.toLinearMap : Space 3 3 →ₗ[ℂ] Space 3 3)).restrictScalars ℝ

/-- `V⁻¹ y = ζ̄ g⁻¹ y`, as a real linear map. -/
def phaseInv (ζ : ℂ) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) : Space 3 3 →ₗ[ℝ] Space 3 3 :=
  ((star ζ • g.symm.toLinearEquiv.toLinearMap : Space 3 3 →ₗ[ℂ] Space 3 3)).restrictScalars ℝ

/-- `V y = ζ g y`. -/
theorem phaseMap_apply (ζ : ℂ) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (y : Space 3 3) :
    phaseMap ζ g y = ζ • g y := rfl

/-- `V⁻¹ y = ζ̄ g⁻¹ y`. -/
theorem phaseInv_apply (ζ : ℂ) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (y : Space 3 3) :
    phaseInv ζ g y = star ζ • g.symm y := rfl

/-- `V⁻¹ V = 1`. -/
theorem phaseInv_phase {ζ : ℂ} (hζ : ‖ζ‖ = 1) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (x : Space 3 3) :
    phaseInv ζ g (ζ • g x) = x := by
  rw [phaseInv_apply, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul,
    star_mul_self_of_norm_eq_one hζ, one_smul]

/-- `V x = V y ↔ x = y`. -/
theorem phase_inj_iff {ζ : ℂ} (hζ : ‖ζ‖ = 1) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (x y : Space 3 3) :
    ζ • g x = ζ • g y ↔ x = y :=
  ⟨phase_injective hζ, fun h => h ▸ rfl⟩

/-- Every vector is `V x` for some `x`. -/
theorem exists_phase_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (w : Space 3 3) :
    ∃ x, w = ζ • g x :=
  ⟨_, (phase_symm hζ w).symm⟩

/-- On `J`, `Tr x = Tr Φ(x)`. -/
theorem inner_one_eq_jordanTrace {x : Space 3 3} (hx : x ∈ Jset) :
    ⟪one, x⟫_ℂ = (jordanTrace (albertCoordInv x) : ℂ) := by
  conv_lhs => rw [← albertCoord_albertCoordInv hx]
  exact inner_one_albertCoord _

/-- On `J`, `Φ(x ∘ y) = Φ x ∘ Φ y`. -/
theorem albertCoordInv_jmul {x y : Space 3 3} (hx : x ∈ Jset) (hy : y ∈ Jset) :
    albertCoordInv (jmul x y) = jordanMul (albertCoordInv x) (albertCoordInv y) := by
  conv_lhs => rw [← albertCoord_albertCoordInv hx, ← albertCoord_albertCoordInv hy]
  rw [jmul_albertCoord, albertCoordInv_albertCoord]

/-! ## Clauses at a unit maximizer -/

section Maximizer

variable {e : Space 3 3}

/-- The real-algebra comparison: `τ_e` is isometric. -/
theorem norm_tauE (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) (w : Space 3 3) : ‖tauE e w‖ = ‖w‖ := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  obtain ⟨w, rfl⟩ := exists_phase_eq hζ g w
  rw [tauE_phase hg hζ, norm_phase hζ, norm_phase hζ, norm_tauMap]

/-- The real-algebra comparison: `τ_e` is an involution. -/
theorem tauE_tauE (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) (w : Space 3 3) :
    tauE e (tauE e w) = w := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  obtain ⟨w, rfl⟩ := exists_phase_eq hζ g w
  rw [tauE_phase hg hζ, tauE_phase hg hζ, tauMap_tauMap]

/-- The real-algebra comparison: `τ_e` fixes `e`. -/
theorem tauE_self (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) : tauE e e = e := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  rw [tauE_phase hg hζ, tauMap_e0]

/-- The real-algebra comparison: `τ_e` preserves `r`. -/
theorem rDet_tauE (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) (x : Space 3 3) :
    rDet (tauE e x) = rDet x := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  obtain ⟨x, rfl⟩ := exists_phase_eq hζ g x
  rw [tauE_phase hg hζ, rDet_phase hg hζ, rDet_phase hg hζ, rDet_tauMap]

/-- The real-algebra comparison: the fixed space `J_e` of `τ_e` is invariant under the vector stabilizer of
`e` in compact `E₆`. -/
theorem tauE_map_of_stab (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) :
    ∀ g ∈ compactE6, g e = e → ∀ x, tauE e x = x → tauE e (g x) = g x := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  intro k hk hke x hx
  obtain ⟨x, rfl⟩ := exists_phase_eq hζ g x
  have hx' : tauMap x = x := (tauE_phase_eq_self_iff hg hζ x).1 hx
  -- `m = g⁻¹ k g` lies in compact `E₆` and fixes `e₀`, so it commutes with `τ`
  set m := g.trans (k.trans g.symm) with hm
  have hmE : m ∈ compactE6 := compactE6_trans hg (compactE6_trans hk (compactE6_symm hg))
  have hkg : ∀ y, k (g y) = g (m y) := by
    intro y
    simp [hm]
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hζ
    exact zero_ne_one hζ
  have hme : m e0 = e0 := by
    rw [map_smul, hkg] at hke
    exact g.injective (smul_right_injective _ hζ0 hke)
  have hτm := (sharp_e_fix hmE (map_one_of_map_e0 hme)).1 x
  rw [map_smul, hkg, tauE_phase hg hζ, ← hτm, hx']

/-- The real-algebra comparison: `J_e` with `∘_e`, unit `𝟏_e` and trace `Tr_e` is the Albert algebra: a real
linear map `Φ` is a bijection from `J_e` onto the octonionic Hermitian matrices carrying `𝟏_e` to the
identity, `Tr_e` to the Jordan trace and `∘_e` to the Jordan product, and `J_e` is closed under
`∘_e`. -/
theorem albert_real_form_e (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) :
    ∃ Φ : Space 3 3 →ₗ[ℝ] Hermitian3, Set.BijOn Φ {x | tauE e x = x} Set.univ ∧
      Φ (oneE e) = hermitianOne ∧
      (∀ x y, tauE e x = x → tauE e y = y → tauE e (jmulE e x y) = jmulE e x y) ∧
      (∀ x, tauE e x = x → trE e x = (jordanTrace (Φ x) : ℂ)) ∧
      ∀ x y, tauE e x = x → tauE e y = y → Φ (jmulE e x y) = jordanMul (Φ x) (Φ y) := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  -- a fixed vector of `τ_e` is `V x` with `x ∈ J`
  have hfix : ∀ x, tauE (ζ • g e0) x = x → ∃ x', x = ζ • g x' ∧ x' ∈ Jset := by
    intro x hx
    obtain ⟨x', rfl⟩ := exists_phase_eq hζ g x
    exact ⟨x', rfl, (tauE_phase_eq_self_iff hg hζ x').1 hx⟩
  have hΦ : ∀ x, (albertCoordInv.comp (phaseInv ζ g)) (ζ • g x) = albertCoordInv x := by
    intro x
    rw [LinearMap.comp_apply, phaseInv_phase hζ]
  refine ⟨albertCoordInv.comp (phaseInv ζ g), ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨x', rfl, hx'⟩ := hfix x hx
    obtain ⟨y', rfl, hy'⟩ := hfix y hy
    rw [hΦ, hΦ] at hxy
    rw [← albertCoord_albertCoordInv hx', ← albertCoord_albertCoordInv hy', hxy]
  · intro a _
    refine ⟨ζ • g (albertCoord a), (tauE_phase_eq_self_iff hg hζ _).2 (albertCoord_mem_Jset a), ?_⟩
    rw [hΦ, albertCoordInv_albertCoord]
  · rw [oneE_phase, hΦ, ← albertCoord_one, albertCoordInv_albertCoord]
  · intro x y hx hy
    obtain ⟨x', rfl, hx'⟩ := hfix x hx
    obtain ⟨y', rfl, hy'⟩ := hfix y hy
    rw [jmulE_phase hg hζ, tauE_phase_eq_self_iff hg hζ]
    exact jmul_mem_Jset hx' hy'
  · intro x hx
    obtain ⟨x', rfl, hx'⟩ := hfix x hx
    rw [trE_phase hζ, hΦ, inner_one_eq_jordanTrace hx']
  · intro x y hx hy
    obtain ⟨x', rfl, hx'⟩ := hfix x hx
    obtain ⟨y', rfl, hy'⟩ := hfix y hy
    rw [jmulE_phase hg hζ, hΦ, hΦ, hΦ, albertCoordInv_jmul hx' hy']

/-- The real-algebra comparison: the idempotents of trace one of `(J_e, ∘_e)` are exactly the coherent states
`c` with `⟪e, c⟫ = 1/√3`. -/
theorem idempotent_iff_coherent_e (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) (c : Space 3 3) :
    (tauE e c = c ∧ jmulE e c c = c ∧ trE e c = 1) ↔
      (IsCoherent c ∧ ⟪e, c⟫_ℂ = (Real.sqrt 3 : ℂ)⁻¹) := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  obtain ⟨c, rfl⟩ := exists_phase_eq hζ g c
  rw [tauE_phase_eq_self_iff hg hζ, jmulE_phase hg hζ, phase_inj_iff hζ, trE_phase hζ,
    isCoherent_phase_iff hg hζ, inner_phase hζ]
  exact idempotent_iff_coherent_e0 c

/-- The real-algebra comparison: a coherent state has `⟪e, c⟫ = 1/√3` if and only if it lies in `J_e` and
`⟪e, c⟫` is real and positive. -/
theorem coherent_overlap_iff_e (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) (c : Space 3 3) :
    (IsCoherent c ∧ ⟪e, c⟫_ℂ = (Real.sqrt 3 : ℂ)⁻¹) ↔
      (IsCoherent c ∧ tauE e c = c ∧ 0 < (⟪e, c⟫_ℂ).re ∧ (⟪e, c⟫_ℂ).im = 0) := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  obtain ⟨c, rfl⟩ := exists_phase_eq hζ g c
  rw [tauE_phase_eq_self_iff hg hζ, isCoherent_phase_iff hg hζ, inner_phase hζ]
  exact coherent_overlap_iff_e0 c

/-- The real-algebra comparison: there are coherent states with `|⟪e, c⟫|² = 1/3`. -/
theorem exists_coherent_overlap_e (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) :
    ∃ c, IsCoherent c ∧ ‖⟪e, c⟫_ℂ‖ ^ 2 = 1 / 3 := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  refine ⟨ζ • g E11, (isCoherent_phase_iff hg hζ E11).2 Measure.isCoherent_E11, ?_⟩
  rw [inner_phase hζ, inner_e0_E11, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- The real-algebra comparison: the coherent rays with `|⟪e, c⟫|² = 1/3` form one orbit of the vector
stabilizer of `e` in compact `E₆`. -/
theorem coherent_overlap_transitive_e (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) :
    ∀ c c', IsCoherent c → IsCoherent c' → ‖⟪e, c⟫_ℂ‖ ^ 2 = 1 / 3 → ‖⟪e, c'⟫_ℂ‖ ^ 2 = 1 / 3 →
      ∃ g ∈ compactE6, g e = e ∧ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ g c = ζ • c' := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  intro c c' hc hc' h h'
  obtain ⟨c, rfl⟩ := exists_phase_eq hζ g c
  obtain ⟨c', rfl⟩ := exists_phase_eq hζ g c'
  rw [isCoherent_phase_iff hg hζ] at hc hc'
  rw [inner_phase hζ] at h h'
  obtain ⟨k, hk, hke, η, hη, hkc⟩ := coherent_overlap_transitive_e0 hc hc' h h'
  -- conjugate `k` back: `g k g⁻¹`
  refine ⟨g.symm.trans (k.trans g), compactE6_trans (compactE6_symm hg) (compactE6_trans hk hg),
    ?_, η, hη, ?_⟩
  · simp [map_smul, hke]
  · simp only [LinearIsometryEquiv.trans_apply, map_smul, LinearIsometryEquiv.symm_apply_apply,
      hkc]
    rw [smul_comm]

/-- The real-algebra comparison: for a unit `y ∈ J_e ∩ e⊥`, `F_e(y)` is real and
`r(cos θ e + sin θ y) = (2/5)(cos⁴θ/3 + sin⁴θ/4 − (√2/3) cos θ sin³θ F_e(y))`. -/
theorem FE_angular_e (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) :
    ∀ y, tauE e y = y → ⟪e, y⟫_ℂ = 0 → ‖y‖ = 1 → (FE e y).im = 0 ∧ ∀ θ : ℝ,
      rDet ((Real.cos θ : ℂ) • e + (Real.sin θ : ℂ) • y) =
        2 / 5 * (Real.cos θ ^ 4 / 3 + Real.sin θ ^ 4 / 4
          - Real.sqrt 2 / 3 * Real.cos θ * Real.sin θ ^ 3 * (FE e y).re) := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  intro y hy h0 h1
  obtain ⟨y, rfl⟩ := exists_phase_eq hζ g y
  rw [tauE_phase_eq_self_iff hg hζ] at hy
  rw [inner_phase hζ] at h0
  rw [norm_phase hζ] at h1
  rw [FE_phase hg hζ]
  refine ⟨(FE_angular_e0 hy h0 h1).1, fun θ => ?_⟩
  have hlin : (Real.cos θ : ℂ) • ζ • g e0 + (Real.sin θ : ℂ) • ζ • g y =
      ζ • g ((Real.cos θ : ℂ) • e0 + (Real.sin θ : ℂ) • y) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_comm (Real.cos θ : ℂ) ζ,
      smul_comm (Real.sin θ : ℂ) ζ]
  rw [hlin, rDet_phase hg hζ]
  exact (FE_angular_e0 hy h0 h1).2 θ

/-- The real-algebra comparison: the range of `F_e` on unit `y ∈ J_e ∩ e⊥` is `[−1, 1]`. -/
theorem image_FE_e (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) :
    (fun y => (FE e y).re) '' {y | tauE e y = y ∧ ⟪e, y⟫_ℂ = 0 ∧ ‖y‖ = 1} = Set.Icc (-1) 1 := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  ext t
  constructor
  · rintro ⟨y, ⟨hy, h0, h1⟩, rfl⟩
    obtain ⟨y, rfl⟩ := exists_phase_eq hζ g y
    rw [tauE_phase_eq_self_iff hg hζ] at hy
    rw [inner_phase hζ] at h0
    rw [norm_phase hζ] at h1
    simp only
    rw [FE_phase hg hζ]
    exact FE_e0_mem_Icc hy h0 h1
  · intro ht
    obtain ⟨y, ⟨hy, h0, h1⟩, hF⟩ := exists_FE_e0_eq ht
    refine ⟨ζ • g y, ⟨(tauE_phase_eq_self_iff hg hζ y).2 hy, by rw [inner_phase hζ, h0],
      by rw [norm_phase hζ, h1]⟩, ?_⟩
    simp only
    rw [FE_phase hg hζ, hF]

/-- The real-algebra comparison: `F_e` on `J_e ∩ e⊥` is Cartan's isoparametric cubic with scale `√6`, read
through a real isometry of `J ∩ e₀⊥` onto `J_e ∩ e⊥`. -/
theorem albertCartanForm_e (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) :
    ∃ I : J0 →ₗᵢ[ℝ] Space 3 3, Set.range I = {x | tauE e x = x ∧ ⟪e, x⟫_ℂ = 0} ∧
      AlbertCartanForm (fun y : J0 => (FE e (I y)).re) (Real.sqrt 6) := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  -- on `J`, `⟪𝟏, x⟫ = 0 ↔ ⟪e₀, x⟫ = 0`
  have hperp : ∀ x : Space 3 3, ⟪one, x⟫_ℂ = 0 ↔ ⟪e0, x⟫_ℂ = 0 := by
    intro x
    rw [inner_one_eq_mul_inner_e0, mul_eq_zero, or_iff_right h3]
  let I : J0 →ₗᵢ[ℝ] Space 3 3 :=
    { toLinearMap := (phaseMap ζ g).comp J0.subtype
      norm_map' := fun y => norm_phase hζ (y : Space 3 3) }
  have hI : ∀ y : J0, I y = ζ • g (y : Space 3 3) := fun _ => rfl
  refine ⟨I, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [hI]
      exact ⟨(tauE_phase_eq_self_iff hg hζ _).2 y.2.1, by rw [inner_phase hζ, ← hperp]; exact y.2.2⟩
    · rintro ⟨hx, h0⟩
      obtain ⟨x, rfl⟩ := exists_phase_eq hζ g x
      rw [tauE_phase_eq_self_iff hg hζ] at hx
      rw [inner_phase hζ, ← hperp] at h0
      exact ⟨⟨x, hx, h0⟩, rfl⟩
  · have hW : (fun y : J0 => (FE (ζ • g e0) (I y)).re) = fun y : J0 => (FE e0 (y : Space 3 3)).re := by
      funext y
      rw [hI, FE_phase hg hζ]
    rw [hW]
    exact albertCartanForm_e0

/-- `thm:reflection` at a unit maximizer `e`: reversing the component of a coherent state
along `e` gives `r(c − 2αe) = (8/15)|α|²(1 − |α|²)`, with largest value `16/135`, attained exactly at
`|α|² = 1/3`. -/
theorem reflection_e (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) :
    (∀ c, IsCoherent c →
      rDet (c - (2 * ⟪e, c⟫_ℂ) • e) = 8 / 15 * ‖⟪e, c⟫_ℂ‖ ^ 2 * (1 - ‖⟪e, c⟫_ℂ‖ ^ 2)) ∧
    IsGreatest ((fun c => rDet (c - (2 * ⟪e, c⟫_ℂ) • e)) '' {c | IsCoherent c}) (16 / 135) ∧
    (∀ c, IsCoherent c →
      (rDet (c - (2 * ⟪e, c⟫_ℂ) • e) = 16 / 135 ↔ ‖⟪e, c⟫_ℂ‖ ^ 2 = 1 / 3)) := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  exact reflection hg hζ _ rfl

end Maximizer

/-! ## the real-algebra comparison: the vectors `u±` -/

/-- **the real-algebra comparison**, the sentence on `u±`. Let `e` be a unit maximizer of `r` and `y` a
unit vector of `J_e ∩ e⊥`. Then `u± = e/√3 ± √(2/3) y` are unit vectors with
`r(u±) = (8/135)(1 ∓ F_e(y))` (`F_e(y)` is real, `FE_angular_e`). -/
theorem norm_rDet_u_pm {e : Space 3 3} (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) {y : Space 3 3}
    (hy : tauE e y = y) (h0 : ⟪e, y⟫_ℂ = 0) (h1 : ‖y‖ = 1) :
    ‖(Real.sqrt 3 : ℂ)⁻¹ • e + (Real.sqrt (2 / 3) : ℂ) • y‖ = 1 ∧
      ‖(Real.sqrt 3 : ℂ)⁻¹ • e - (Real.sqrt (2 / 3) : ℂ) • y‖ = 1 ∧
      rDet ((Real.sqrt 3 : ℂ)⁻¹ • e + (Real.sqrt (2 / 3) : ℂ) • y) = 8 / 135 * (1 - (FE e y).re) ∧
      rDet ((Real.sqrt 3 : ℂ)⁻¹ • e - (Real.sqrt (2 / 3) : ℂ) • y) = 8 / 135 * (1 + (FE e y).re) := by
  obtain ⟨-, hang⟩ := FE_angular_e he hr y hy h0 h1
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := by positivity
  have h23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  -- the angle `θ = arccos(1/√3)`: `cos θ = 1/√3`, `sin θ = √(2/3)`
  set a := Real.arccos (Real.sqrt 3)⁻¹ with ha
  have hinv : (Real.sqrt 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num))
  have hc : Real.cos a = (Real.sqrt 3)⁻¹ :=
    Real.cos_arccos (by linarith [inv_pos.2 h3p]) hinv
  have hs : Real.sin a = Real.sqrt (2 / 3) := by
    rw [Real.sin_arccos, inv_pow, h3]; norm_num
  -- `F(y) √(2/3)³ √2 / √3 = (2/3)²`-type constant
  have hk : Real.sqrt 2 / 3 * (Real.sqrt 3)⁻¹ * Real.sqrt (2 / 3) ^ 3 = 4 / 27 := by
    have : Real.sqrt (2 / 3) = Real.sqrt 2 / Real.sqrt 3 := by
      rw [Real.sqrt_div (by norm_num)]
    rw [this]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith [h2, h3]
  have hplus : (Real.sqrt 3 : ℂ)⁻¹ • e + (Real.sqrt (2 / 3) : ℂ) • y =
      (Real.cos a : ℂ) • e + (Real.sin a : ℂ) • y := by
    rw [hc, hs]; push_cast; rfl
  have hminus : (Real.sqrt 3 : ℂ)⁻¹ • e - (Real.sqrt (2 / 3) : ℂ) • y =
      (Real.cos (-a) : ℂ) • e + (Real.sin (-a) : ℂ) • y := by
    rw [Real.cos_neg, Real.sin_neg, hc, hs]; push_cast
    rw [neg_smul, ← sub_eq_add_neg]
  -- norms: `e ⊥ y`
  have hnorm : ∀ s : ℝ, s ^ 2 = 2 / 3 →
      ‖(Real.sqrt 3 : ℂ)⁻¹ • e + (s : ℂ) • y‖ = 1 := by
    intro s hs2
    have hsq : ‖(Real.sqrt 3 : ℂ)⁻¹ • e + (s : ℂ) • y‖ ^ 2 = 1 := by
      rw [@norm_add_sq ℂ, inner_smul_left, inner_smul_right, h0, norm_smul, norm_smul, he, h1]
      simp only [mul_zero, map_zero, mul_zero, add_zero, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos h3p, mul_one]
      rw [sq_abs, hs2, inv_pow, h3]; norm_num
    have := norm_nonneg ((Real.sqrt 3 : ℂ)⁻¹ • e + (s : ℂ) • y)
    nlinarith
  have h34 : (Real.sqrt 3)⁻¹ ^ 4 = 1 / 9 := by
    rw [inv_pow, show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, h3]; norm_num
  have h4 : Real.sqrt (2 / 3) ^ 4 = 4 / 9 := by
    rw [show Real.sqrt (2 / 3) ^ 4 = (Real.sqrt (2 / 3) ^ 2) ^ 2 by ring, h23]; norm_num
  refine ⟨hnorm _ h23, ?_, ?_, ?_⟩
  · have := hnorm (-Real.sqrt (2 / 3)) (by rw [neg_sq, h23])
    rwa [Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at this
  · rw [hplus, hang a, hc, hs]
    linear_combination (2 / 15 : ℝ) * h34 + (1 / 10 : ℝ) * h4 - (2 / 5 : ℝ) * (FE e y).re * hk
  · rw [hminus, hang (-a), Real.cos_neg, Real.sin_neg, hc, hs]
    linear_combination (2 / 15 : ℝ) * h34 + (1 / 10 : ℝ) * h4 + (2 / 5 : ℝ) * (FE e y).re * hk

/-! ## A nontrivial involutive automorphism of `J` -/

/-- The signs `(−1, −1, 1)`. -/
def flipSigns : Fin 3 → ℂ := ![-1, -1, 1]

/-- `D = diag(−1, −1, 1) ∈ SU(3)`. -/
def flipFrame : Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  ⟨Matrix.diagonal flipSigns, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [flipSigns, Matrix.diagonal]
    · simp [Matrix.det_diagonal, flipSigns, Fin.prod_univ_three]⟩

/-- The frame change `(X, Y, Z) ↦ (DXD, DYD, DZD)` with `D = diag(−1, −1, 1)`, an element of
compact `E₆` fixing `e₀` and commuting with `τ`; it restricts to an involutive automorphism of `J`
other than the identity. -/
def signFlip : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3 := Core.frameAction (fun _ => flipFrame)

/-- `signFlip` multiplies the entry `(l, i, j)` by `sᵢ sⱼ`. -/
theorem signFlip_apply (x : Space 3 3) (l i j : Fin 3) :
    signFlip x (l, i, j) = flipSigns i * flipSigns j * x (l, i, j) := by
  change block (signFlip x) l i j = _
  rw [signFlip, Core.block_frameAction]
  simp only [flipFrame, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, block]
  fin_cases i <;> fin_cases j <;> simp [flipSigns]

theorem signFlip_mem : signFlip ∈ compactE6 := frameAction_mem_compactE6 _

theorem signFlip_signFlip (x : Space 3 3) : signFlip (signFlip x) = x := by
  ext ⟨l, i, j⟩
  rw [signFlip_apply, signFlip_apply]
  fin_cases i <;> fin_cases j <;> simp [flipSigns]

theorem signFlip_e0 : signFlip e0 = e0 := by
  ext ⟨l, i, j⟩
  rw [signFlip_apply]
  fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [flipSigns, e0, one, ofBlocks]

theorem signFlip_tauMap (x : Space 3 3) : signFlip (tauMap x) = tauMap (signFlip x) := by
  ext ⟨l, i, j⟩
  rw [signFlip_apply]
  fin_cases l <;>
    simp only [tauMap, ofBlocks] <;>
    fin_cases i <;> fin_cases j <;> simp [flipSigns, block, signFlip_apply]

/-- A vector reversed by `signFlip`: `(E₁₃, 0, 0)`. -/
def flipWitness : Space 3 3 := ofBlocks ![Matrix.single 0 2 1, 0, 0]

theorem signFlip_flipWitness : signFlip flipWitness = -flipWitness := by
  ext ⟨l, i, j⟩
  rw [signFlip_apply]
  fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [flipSigns, flipWitness, ofBlocks]

theorem flipWitness_ne_zero : flipWitness ≠ 0 := by
  intro h
  have := congrArg (fun x : Space 3 3 => x (0, 0, 2)) h
  simp [flipWitness, ofBlocks] at this

/-! ## The conjugation under changes of phase: phases and non-uniqueness of `τ_e` -/

/-- Phase dependence: `τ_{ζe} = ζ² τ_e`. This holds for every vector `e` and
every complex `ζ`, by the defining pairing. -/
theorem tauE_smul_base (ζ : ℂ) (e w : Space 3 3) : tauE (ζ • e) w = ζ ^ 2 • tauE e w := by
  have h1 : oneE (ζ • e) = ζ • oneE e := by rw [oneE, oneE]; exact smul_comm _ _ _
  have htr : ∀ z, trE (ζ • e) z = conj ζ * trE e z := by
    intro z; rw [trE, trE, h1, inner_smul_left]
  apply ext_inner_right ℂ
  intro z
  rw [inner_smul_left, inner_tauE, inner_tauE, htr, htr, h1, Core.tpow_smul, inner_smul_left]
  simp only [map_pow]
  ring

/-- Phase dependence: `J_{ζe} = ζ J_e` for `|ζ| = 1`, that is, `ζ y` is fixed
by `τ_{ζe}` exactly when `y` is fixed by `τ_e`. -/
theorem tauE_smul_base_eq_self_iff {ζ : ℂ} (hζ : ‖ζ‖ = 1) (e y : Space 3 3) :
    tauE (ζ • e) (ζ • y) = ζ • y ↔ tauE e y = y := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have h : tauE (ζ • e) (ζ • y) = ζ • tauE e y := by
    rw [tauE_smul_base, tauE_smul, smul_smul]
    congr 1
    rw [pow_two, mul_assoc, mul_comm ζ (star ζ), star_mul_self_of_norm_eq_one hζ, mul_one]
  rw [h]
  exact ⟨fun h' => smul_right_injective _ hζ0 h', fun h' => by rw [h']⟩

/-- Phase dependence: preserving `r` and fixing `e` do not determine `τ_e`.
For every unit maximizer `e` there is an antiunitary involution `σ ≠ τ_e` with `σ e = e` and
`r ∘ σ = r` (namely `τ_e` composed with the complex linear extension of a nontrivial involutive
automorphism of `J_e`). -/
theorem exists_other_conjugation {e : Space 3 3} (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) :
    ∃ σ : Space 3 3 → Space 3 3,
      (∀ x y, σ (x + y) = σ x + σ y) ∧ (∀ (c : ℂ) x, σ (c • x) = star c • σ x) ∧
      (∀ x, ‖σ x‖ = ‖x‖) ∧ (∀ x, σ (σ x) = x) ∧ σ e = e ∧ (∀ x, rDet (σ x) = rDet x) ∧
      σ ≠ tauE e := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  -- `h = g ∘ signFlip ∘ g⁻¹` fixes `e`, lies in compact `E₆` and commutes with `τ_e`
  set h : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3 := g.symm.trans (signFlip.trans g) with hh
  have h_apply : ∀ x, h (g x) = g (signFlip x) := by intro x; simp [hh]
  have hmem : h ∈ compactE6 := compactE6_trans (compactE6_symm hg) (compactE6_trans signFlip_mem hg)
  have hcomm : ∀ w, h (tauE (ζ • g e0) w) = tauE (ζ • g e0) (h w) := by
    intro w
    obtain ⟨x, rfl⟩ : ∃ x, w = g x := ⟨g.symm w, by simp⟩
    rw [tauE_phase_apply hg hζ, map_smul, h_apply, h_apply, tauE_phase_apply hg hζ,
      signFlip_tauMap]
  have hinv : ∀ w, h (h w) = w := by
    intro w
    obtain ⟨x, rfl⟩ : ∃ x, w = g x := ⟨g.symm w, by simp⟩
    rw [h_apply, h_apply, signFlip_signFlip]
  refine ⟨fun x => tauE (ζ • g e0) (h x), fun x y => by dsimp only; rw [map_add, tauE_add],
    fun c x => by dsimp only; rw [map_smul, tauE_smul],
    fun x => by dsimp only; rw [norm_tauE he hr, h.norm_map],
    fun x => by dsimp only; rw [hcomm, hinv, tauE_tauE he hr], ?_,
    fun x => by dsimp only; rw [rDet_tauE he hr, rDet_map hmem],
    ?_⟩
  · dsimp only
    rw [map_smul, h_apply, signFlip_e0, tauE_self he hr]
  · intro hσ
    have h1 := congrFun hσ (g flipWitness)
    rw [h_apply, signFlip_flipWitness, map_neg, ← neg_one_smul ℂ (g flipWitness), tauE_smul] at h1
    have h2 : tauE (ζ • g e0) (g flipWitness) = 0 := by
      have : (2 : ℂ) • tauE (ζ • g e0) (g flipWitness) = 0 := by
        rw [two_smul]; nth_rewrite 1 [← h1]; simp
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have h3 := norm_tauE he hr (g flipWitness)
    rw [h2, norm_zero, g.norm_map] at h3
    exact flipWitness_ne_zero (norm_eq_zero.1 h3.symm)

/-! ## Link reversal as a reflection: reversed loops are reversals -/

/-- The block of link `i` of the reference state `ψ₀(g)`, rescaled to unit length:
`(√3)⁻¹ Vᵢ` in block `i` and zero elsewhere. -/
def linkUnit (g : Frames 3 3) (i : Fin 3) : Space 3 3 :=
  ofBlocks fun l => ((Real.sqrt 3 : ℂ)⁻¹ * if l = i then 1 else 0) • link g l

/-- A link block `Uₗ Uₗ₊₁†` is unitary. -/
theorem link_mem_unitaryGroup (g : Frames 3 3) (l : Fin 3) :
    link g l ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  Submonoid.mul_mem _ (Matrix.mem_specialUnitaryGroup_iff.1 (g l).2).1
    (Unitary.star_mem (Matrix.mem_specialUnitaryGroup_iff.1 (g _).2).1)

/-- `Σⱼₖ |k Wⱼₖ|² = 3 |k|²` for a unitary `3 × 3` matrix `W`. -/
theorem sum_norm_sq_smul_unitary (k : ℂ) {W : Matrix (Fin 3) (Fin 3) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) : ∑ i, ∑ j, ‖(k • W) i j‖ ^ 2 = ‖k‖ ^ 2 * 3 := by
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
    Triangle.sum_norm_sq_of_mem_unitaryGroup hW]

/-- `⟪W, W⟫_F = Σⱼₖ conj(Wⱼₖ) Wⱼₖ = 3` for a unitary `3 × 3` matrix `W`. -/
theorem sum_conj_mul_of_unitary {W : Matrix (Fin 3) (Fin 3) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) : ∑ i, ∑ j, conj (W i j) * W i j = 3 := by
  have h := Triangle.sum_norm_sq_of_mem_unitaryGroup hW
  have h' : ((∑ i, ∑ j, ‖W i j‖ ^ 2 : ℝ) : ℂ) = 3 := by rw [h]; norm_num
  rw [← h']
  push_cast
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.conj_mul']

/-- Inner products of vectors with scaled link blocks: `⟪(aₗ Vₗ), (bₗ Vₗ)⟫ = 3 Σₗ conj(aₗ) bₗ`. -/
theorem inner_ofBlocks_link (g : Frames 3 3) (a b : Fin 3 → ℂ) :
    ⟪ofBlocks fun l => a l • link g l, ofBlocks fun l => b l • link g l⟫_ℂ =
      3 * ∑ l, conj (a l) * b l := by
  simp only [ofBlocks, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := sum_conj_mul_of_unitary (link_mem_unitaryGroup g l)
  calc _ = conj (a l) * b l * ∑ j, ∑ k, conj (link g l j k) * link g l j k := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = _ := by rw [h]; ring

theorem sqrt3_inv_sq : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = 1 / 3 := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem norm_sqrt3_inv_sq : ‖((Real.sqrt 3 : ℂ)⁻¹)‖ ^ 2 = 1 / 3 := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), inv_pow,
    Real.sq_sqrt (by norm_num)]; norm_num

/-- Link reversal as a reflection. For frames `g` and a link `i`, let `e` be the
block of link `i` of `ψ₀(g)` rescaled to unit length. Then `e` is a unit maximizer of `r`, the
reference state is coherent with `α = ⟪e, ψ₀(g)⟫ = 1/√3`, reversing its component in the direction
of `e` gives the reversed loop `ψᵢ(g) = ψ₀(g) − 2αe`, whose detection probability `16/135` is the
largest over all such reversals of coherent states, and `|α|² = 1/3`: the ray of `ψ₀(g)` lies in
the compact Cayley plane of `e`. -/
theorem reversal_of_refState (g : Frames 3 3) (i : Fin 3) :
    ‖linkUnit g i‖ = 1 ∧ rDet (linkUnit g i) = 2 / 15 ∧ IsCoherent (refState g) ∧
      ⟪linkUnit g i, refState g⟫_ℂ = (Real.sqrt 3 : ℂ)⁻¹ ∧
      refState g - (2 * ⟪linkUnit g i, refState g⟫_ℂ) • linkUnit g i = revState i g ∧
      rDet (revState i g) = 16 / 135 ∧
      IsGreatest ((fun c => rDet (c - (2 * ⟪linkUnit g i, c⟫_ℂ) • linkUnit g i)) ''
        {c | IsCoherent c}) (16 / 135) ∧
      ‖⟪linkUnit g i, refState g⟫_ℂ‖ ^ 2 = 1 / 3 := by
  set c : ℂ := (Real.sqrt 3 : ℂ)⁻¹ with hc
  have hcc : conj c = c := by rw [hc, map_inv₀, Complex.conj_ofReal]
  set s : Fin 3 → ℂ := fun l => if l = i then 1 else 0 with hs
  have hlu : linkUnit g i = ofBlocks fun l => (c * s l) • link g l := rfl
  -- `‖e‖ = 1`
  have h4 : ‖c‖ ^ 2 = 1 / 3 := norm_sqrt3_inv_sq
  have hnorm : ‖linkUnit g i‖ = 1 := by
    have hsq : ‖linkUnit g i‖ ^ 2 = 1 := by
      have hb : ∀ l, ∑ j, ∑ k, ‖block (linkUnit g i) l j k‖ ^ 2 = ‖c * s l‖ ^ 2 * 3 := by
        intro l
        rw [hlu, Core.block_ofBlocks]
        exact sum_norm_sq_smul_unitary _ (link_mem_unitaryGroup g l)
      rw [Triangle.norm_sq_eq_sum_blocks, Fin.sum_univ_three, hb, hb, hb]
      simp only [norm_mul, mul_pow, hs]
      fin_cases i <;> simp [h4]
    nlinarith [norm_nonneg (linkUnit g i)]
  -- `r(e) = 2/15`
  have hr : rDet (linkUnit g i) = 2 / 15 := by
    have hb : ∀ l, ∑ j, ∑ k, ‖block (qMap (linkUnit g i)) l j k‖ ^ 2 =
        ‖c ^ 2 * (s l ^ 2 - s (l + 1) * s (l + 2))‖ ^ 2 * 3 := by
      intro l
      rw [hlu, Triangle.block_qMap_signed]
      exact sum_norm_sq_smul_unitary _ (Triangle.mem_unitaryGroup_link_star g l)
    rw [Triangle.rDet_eq, Triangle.norm_sq_eq_sum_blocks, Fin.sum_univ_three, hb, hb, hb]
    simp only [norm_mul, norm_pow, hs]
    rw [show ∀ t : ℝ, (‖c‖ ^ 2 * t) ^ 2 = (‖c‖ ^ 2) ^ 2 * t ^ 2 by intro t; ring, h4]
    fin_cases i <;> simp <;> norm_num
  -- `α = ⟪e, ψ₀(g)⟫ = 1/√3`
  have halpha : ⟪linkUnit g i, refState g⟫_ℂ = c := by
    rw [hlu, Triangle.refState_eq_signed, inner_ofBlocks_link]
    simp only [map_mul, hcc, Fin.sum_univ_three, hs]
    fin_cases i <;> simp <;> ring
  refine ⟨hnorm, hr, (Triangle.isCoherent_iff _).2 ⟨Core.norm_refState (by norm_num) (by norm_num) g,
    Triangle.qMap_refState g⟩, halpha, ?_, Triangle.rDet_revState i g,
    (reflection_e hnorm hr).2.1, by rw [halpha]; exact norm_sqrt3_inv_sq⟩
  -- `ψ₀(g) − 2αe = ψᵢ(g)`, block by block
  rw [halpha, Triangle.revState_eq_signed, Triangle.refState_eq_signed, hlu]
  apply Core.ext_block
  intro l
  ext j k
  simp only [ofBlocks, block, PiLp.sub_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul, hs]
  have h2 : c * c = 1 / 3 := by rw [← pow_two]; exact sqrt3_inv_sq
  by_cases hl : l = i
  · simp only [hl, ite_true]
    linear_combination (-2 * link g i j k) * h2
  · simp only [hl, ite_false]
    ring

end QuantumLoops.Measure
