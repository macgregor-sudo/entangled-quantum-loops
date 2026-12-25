/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.Structure
public import QuantumLoops.Measure.AlbertStabilizer
public import QuantumLoops.Core.Frames
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The group of compact `E₆` and the phases, and compactness of its orbits

Tools for the diagonal normal forms (`QuantumLoops.Measure.NormalForm`).

## Main results

* `compactE6` is closed under composition and inverses (`compactE6_trans`, `compactE6_symm`), and
  an element fixing `e₀` fixes `𝟏` and the trace `Tr z = ⟪𝟏, z⟫` (`map_one_of_map_e0`,
  `inner_one_map`).
* `Reach x y`: `y = ζ g x` with `|ζ| = 1` and `g ∈ compactE6`, an equivalence relation.
* `frameAction_mem_compactE6`: the frame change `(X, Y, Z) ↦ (AXB†, BYC†, CZA†)`, `A, B, C ∈ SU(3)`,
  lies in compact `E₆`.
* `exists_reach_rowPhase`: multiplying the first block on the left by a diagonal unitary
  `diag(D₁, D₂, D₃)` is achieved by the group (a frame change with `A = η⁻¹ diag D`, `η³ = det D`,
  followed by the phase `η`).
* `exists_reach_max`: on the orbit of `x` under the group, `Re Tr` attains its maximum. The orbit
  is compact because the set of linear maps preserving the norm and `N` is closed and bounded in
  the finite-dimensional space of operators.
* `exists_diagonalize`: every element of `J` is carried to a real diagonal element by an element of
  compact `E₆` fixing `e₀`, transported from the compact diagonalization of the Albert algebra in
  albert-sequential-measurements (`Glennie.native_diagonalization`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Measure

open Challenge.EntangledLoops

/-! ## Compact `E₆` is a group -/

/-- Compact `E₆` is closed under composition. -/
theorem compactE6_trans {g h : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6)
    (hh : h ∈ compactE6) : g.trans h ∈ compactE6 := fun x => by
  rw [LinearIsometryEquiv.trans_apply, hh, hg]

/-- Compact `E₆` is closed under inverses. -/
theorem compactE6_symm {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6) :
    g.symm ∈ compactE6 := fun x => by
  have h := hg (g.symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

/-- The identity lies in compact `E₆`. -/
theorem compactE6_refl : LinearIsometryEquiv.refl ℂ (Space 3 3) ∈ compactE6 := fun _ => rfl

/-- An isometry fixing `e₀ = 𝟏/√3` fixes `𝟏`. -/
theorem map_one_of_map_e0 {h : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (he : h e0 = e0) : h one = one := by
  have h3 : ((Real.sqrt 3 : ℂ)⁻¹) ≠ 0 := by
    simp
  unfold e0 at he
  rw [map_smul] at he
  exact smul_right_injective _ h3 he

/-- An isometry fixing `𝟏` preserves the trace `Tr z = ⟪𝟏, z⟫`. -/
theorem inner_one_map {h : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (h1 : h one = one) (y : Space 3 3) :
    ⟪one, h y⟫_ℂ = ⟪one, y⟫_ℂ := by
  conv_lhs => rw [← h1]
  exact h.inner_map_map one y

/-! ## The orbit relation -/

/-- `y` lies in the orbit of `x` under the phases and compact `E₆`: `y = ζ g x`. -/
def Reach (x y : Space 3 3) : Prop :=
  ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3, g ∈ compactE6 ∧ y = ζ • g x

theorem reach_refl (x : Space 3 3) : Reach x x :=
  ⟨1, by simp, LinearIsometryEquiv.refl ℂ _, compactE6_refl, by simp⟩

theorem reach_of_mem {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6) (x : Space 3 3) :
    Reach x (g x) :=
  ⟨1, by simp, g, hg, by simp⟩

theorem reach_trans {x y z : Space 3 3} (hxy : Reach x y) (hyz : Reach y z) : Reach x z := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := hxy
  obtain ⟨ζ', hζ', g', hg', rfl⟩ := hyz
  refine ⟨ζ' * ζ, by rw [norm_mul, hζ, hζ', one_mul], g.trans g', compactE6_trans hg hg', ?_⟩
  rw [LinearIsometryEquiv.trans_apply, map_smul, smul_smul]

theorem reach_symm {x y : Space 3 3} (hxy : Reach x y) : Reach y x := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := hxy
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  refine ⟨ζ⁻¹, by rw [norm_inv, hζ, inv_one], g.symm, compactE6_symm hg, ?_⟩
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hζ0, one_smul]

/-! ## Frame changes -/

/-- Facts on a special unitary matrix: `U† U = 1`, `det U = 1`, `det U† = 1`. -/
theorem su_facts (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    star (U : Matrix (Fin 3) (Fin 3) ℂ) * U = 1 ∧ (U : Matrix (Fin 3) (Fin 3) ℂ).det = 1 ∧
      (star (U : Matrix (Fin 3) (Fin 3) ℂ)).det = 1 := by
  have hd : (U : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := U.2.2
  refine ⟨Matrix.mem_unitaryGroup_iff'.mp U.2.1, hd, ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hd, star_one]

/-- The frame change `(X, Y, Z) ↦ (AXB†, BYC†, CZA†)` with `A, B, C ∈ SU(3)` preserves `N`. -/
theorem frameAction_mem_compactE6 (g : Frames 3 3) : Core.frameAction g ∈ compactE6 := by
  intro x
  obtain ⟨h0, d0, s0⟩ := su_facts (g 0)
  obtain ⟨h1, d1, s1⟩ := su_facts (g 1)
  obtain ⟨h2, d2, s2⟩ := su_facts (g 2)
  have r0 : finRotate 3 0 = 1 := rfl
  have r1 : finRotate 3 1 = 2 := rfl
  have r2 : finRotate 3 2 = 0 := rfl
  simp only [Ncubic, Core.block_frameAction, r0, r1, r2, Matrix.det_mul, d0, d1, d2, s0, s1, s2,
    one_mul, mul_one]
  congr 1
  set U0 := (g 0 : Matrix (Fin 3) (Fin 3) ℂ)
  set U1 := (g 1 : Matrix (Fin 3) (Fin 3) ℂ)
  set U2 := (g 2 : Matrix (Fin 3) (Fin 3) ℂ)
  rw [show U0 * block x 0 * star U1 * (U1 * block x 1 * star U2) * (U2 * block x 2 * star U0) =
      U0 * (block x 0 * (star U1 * U1) * block x 1 * (star U2 * U2) * block x 2) * star U0 by
      simp only [Matrix.mul_assoc], h1, h2, Matrix.mul_one, Matrix.mul_one, Matrix.trace_mul_cycle,
    h0, Matrix.one_mul]

/-- Left multiplication of the first block by a diagonal unitary, realized in the group: for
`D` with `|Dᵢ| = 1` there is `y` in the orbit of `x` whose first block is `diag(D) X`, and whose
second and third blocks vanish when those of `x` do. -/
theorem exists_reach_rowPhase (x : Space 3 3) (D : Fin 3 → ℂ) (hD : ∀ i, ‖D i‖ = 1) :
    ∃ y, Reach x y ∧ block y 0 = Matrix.diagonal D * block x 0 ∧
      (block x 1 = 0 → block y 1 = 0) ∧ (block x 2 = 0 → block y 2 = 0) := by
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (D 0 * D 1 * D 2) (by norm_num : 0 < 3)
  have hηn : ‖η‖ = 1 := by
    have h : ‖η‖ ^ 3 = 1 := by rw [← norm_pow, hη, norm_mul, norm_mul, hD, hD, hD]; norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h
  have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hηn]; exact one_ne_zero)
  set A : Matrix (Fin 3) (Fin 3) ℂ := η⁻¹ • Matrix.diagonal D with hA
  have hAu : A ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hDi : D i * star (D i) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hD]; norm_num
      have hηi : η⁻¹ * star η⁻¹ = 1 := by
        rw [Complex.star_def, Complex.mul_conj', norm_inv, hηn]; norm_num
      rw [Complex.star_def, map_inv₀] at hηi
      rw [Complex.star_def] at hDi
      simp [hA, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply]
      linear_combination (D i * conj (D i)) * hηi + hDi
    · simp [hA, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, hij, Ne.symm hij]
  have hAd : A.det = 1 := by
    rw [hA, Matrix.det_smul, Matrix.det_diagonal, Fin.prod_univ_three, Fintype.card_fin, inv_pow,
      hη, inv_mul_cancel₀ (by rw [← hη]; exact pow_ne_zero _ hη0)]
  let U : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨A, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hAu, hAd⟩⟩
  let g : Frames 3 3 := ![U, 1, 1]
  refine ⟨η • Core.frameAction g x, ⟨η, hηn, _, frameAction_mem_compactE6 g, rfl⟩, ?_, ?_, ?_⟩
  · have r0 : finRotate 3 0 = 1 := rfl
    simp only [Core.block_smul, Core.block_frameAction, r0]
    simp [g, U, hA, smul_smul, mul_inv_cancel₀ hη0]
  · intro h1
    have r1 : finRotate 3 1 = 2 := rfl
    simp only [Core.block_smul, Core.block_frameAction, r1, h1]
    simp
  · intro h2
    have r2 : finRotate 3 2 = 0 := rfl
    simp only [Core.block_smul, Core.block_frameAction, r2, h2]
    simp

/-! ## Compactness of the orbit and the maximum of `Re Tr` -/

/-- The operators preserving the norm and the cubic `N`. -/
def normCubicIsometries : Set (Space 3 3 →L[ℂ] Space 3 3) :=
  {L | (∀ v, ‖L v‖ = ‖v‖) ∧ ∀ v, Ncubic (L v) = Ncubic v}

/-- The cubic `N` is continuous. -/
theorem continuous_Ncubic : Continuous Ncubic := by
  unfold Ncubic block
  fun_prop

/-- The operators preserving the norm and `N` form a compact set: closed, and bounded by `1` in
operator norm, in a finite-dimensional space. -/
theorem isCompact_normCubicIsometries : IsCompact normCubicIsometries := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h : normCubicIsometries =
        (⋂ v, {L : Space 3 3 →L[ℂ] Space 3 3 | ‖L v‖ = ‖v‖}) ∩
          ⋂ v, {L : Space 3 3 →L[ℂ] Space 3 3 | Ncubic (L v) = Ncubic v} := by
      ext L
      simp [normCubicIsometries]
    rw [h]
    refine IsClosed.inter (isClosed_iInter fun v => ?_) (isClosed_iInter fun v => ?_)
    · exact isClosed_eq (continuous_norm.comp (continuous_id.clm_apply continuous_const))
        continuous_const
    · exact isClosed_eq (continuous_Ncubic.comp (continuous_id.clm_apply continuous_const))
        continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun L hL => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [hL.1 v, one_mul]

/-- On the orbit of `x` under the phases and compact `E₆`, the real part of the trace
`Re ⟪𝟏, y⟫` attains its maximum. -/
theorem exists_reach_max (x : Space 3 3) :
    ∃ y, Reach x y ∧ ∀ z, Reach x z → (⟪one, z⟫_ℂ).re ≤ (⟪one, y⟫_ℂ).re := by
  set S := (fun p : ℂ × (Space 3 3 →L[ℂ] Space 3 3) => p.1 • p.2 x) ''
    (Metric.sphere (0 : ℂ) 1 ×ˢ normCubicIsometries) with hS_def
  have hS : IsCompact S :=
    ((isCompact_sphere 0 1).prod isCompact_normCubicIsometries).image
      (continuous_fst.smul (continuous_snd.clm_apply continuous_const))
  have hmemS : ∀ z, Reach x z → z ∈ S := by
    rintro z ⟨ζ, hζ, g, hg, rfl⟩
    exact ⟨(ζ, g.toContinuousLinearMap), ⟨by simpa using hζ, fun v => g.norm_map v, hg⟩, rfl⟩
  have hSreach : ∀ z ∈ S, Reach x z := by
    rintro z ⟨⟨ζ, L⟩, ⟨hζ, hL⟩, rfl⟩
    let li : Space 3 3 →ₗᵢ[ℂ] Space 3 3 := ⟨L.toLinearMap, hL.1⟩
    exact ⟨ζ, by simpa using hζ, li.toLinearIsometryEquiv rfl, fun v => hL.2 v, rfl⟩
  have hf : Continuous fun z : Space 3 3 => (⟪one, z⟫_ℂ).re :=
    Complex.continuous_re.comp (continuous_const.inner continuous_id)
  obtain ⟨y, hy, hmax⟩ := hS.exists_isMaxOn ⟨x, hmemS x (reach_refl x)⟩ hf.continuousOn
  exact ⟨y, hSreach y hy, fun z hz => hmax (hmemS z hz)⟩

/-! ## Real diagonalization on `J` -/

/-- A compact automorphism of the Albert algebra `Glennie.Albert`, read on `Hermitian3`. -/
def hermitianAut (G : Glennie.CompactAutomorphism) : Hermitian3 ≃ₗ[ℝ] Hermitian3 :=
  (toGlennieEquiv.trans G.equiv).trans toGlennieEquiv.symm

lemma toGlennieEquiv_symm_jordan (p q : Glennie.Albert) :
    toGlennieEquiv.symm (Glennie.jordan p q) =
      jordanMul (toGlennieEquiv.symm p) (toGlennieEquiv.symm q) := by
  apply toGlennieEquiv.injective
  rw [LinearEquiv.apply_symm_apply, toGlennieEquiv_apply, toGlennie_jordanMul,
    ← toGlennieEquiv_apply, ← toGlennieEquiv_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

lemma hermitianAut_jordanMul (G : Glennie.CompactAutomorphism) (a b : Hermitian3) :
    hermitianAut G (jordanMul a b) = jordanMul (hermitianAut G a) (hermitianAut G b) := by
  simp only [hermitianAut, LinearEquiv.trans_apply, toGlennieEquiv_apply, toGlennie_jordanMul,
    G.map_jordan, toGlennieEquiv_symm_jordan]

/-- A real diagonal Hermitian octonionic matrix has coordinates `(diag ξ, 0, 0)`. -/
lemma albertCoord_diagonal (ξ : Fin 3 → ℝ) :
    albertCoord (ξ, fun _ => 0) = ofBlocks ![Matrix.diagonal (fun i => (ξ i : ℂ)), 0, 0] := by
  ext ⟨l, i, j⟩
  rw [albertCoord_apply]
  fin_cases l <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [ofBlocks, titsBlockA, titsBlockB, titsHead, titsTail, Matrix.diagonal]

/-- Every element of `J` is carried to a real diagonal element `(diag ξ, 0, 0)` by an element of
compact `E₆` fixing `e₀`. The diagonalizing automorphism of the Albert algebra is
`Glennie.native_diagonalization` (albert-sequential-measurements), extended to `ℂ²⁷` by
`jordanAut_extends`. -/
theorem exists_diagonalize (y : Space 3 3) (hy : y ∈ Jset) :
    ∃ g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3, g ∈ compactE6 ∧ g e0 = e0 ∧
      ∃ ξ : Fin 3 → ℝ, g y = ofBlocks ![Matrix.diagonal (fun i => (ξ i : ℂ)), 0, 0] := by
  obtain ⟨G, h01, h02, h12⟩ := Glennie.native_diagonalization (toGlennie (albertCoordInv y))
  obtain ⟨g, ⟨hg, hge, hgc⟩, -⟩ := jordanAut_extends (hermitianAut G) (hermitianAut_jordanMul G)
  refine ⟨g, hg, hge, (hermitianAut G (albertCoordInv y)).1, ?_⟩
  have hd : hermitianAut G (albertCoordInv y) =
      ((hermitianAut G (albertCoordInv y)).1, fun _ => 0) := by
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i
    · exact h01
    · exact h02
    · exact h12
  rw [← albertCoord_diagonal, ← hd, ← hgc, albertCoord_albertCoordInv hy]

end QuantumLoops.Measure
