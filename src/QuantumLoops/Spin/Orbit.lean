/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Spin.Maximum

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
open Challenge.EntangledLoops QuantumLoops.Square QuantumLoops.Core

namespace QuantumLoops.Spin

private abbrev Rows := EuclideanSpace ℂ Var10
private abbrev SquareCopies := Copies 4 2 2

private def rowEval : SquareCopies →ₗ[ℂ] Rows where
  toFun t := WithLp.toLp 2 (fun j => ⟪formVec (Sum.inl j), t⟫_ℂ)
  map_add' t s := by ext j; exact inner_add_right _ _ _
  map_smul' c t := by ext j; exact inner_smul_right _ _ _

private def rowEmbed : Rows →ₗ[ℂ] SquareCopies where
  toFun f := ∑ j, (f j / 2) • formVec (Sum.inl j)
  map_add' f g := by
    simp only [PiLp.add_apply, add_div, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [PiLp.smul_apply, smul_eq_mul, smul_smul, mul_div_assoc]
    rfl

private theorem rowEval_tpow (x : Space 4 2) : rowEval (tpow 2 x) = formsVec10 x := by
  ext j
  exact (represents_formVec10 j).2 x

private theorem rowEval_embed (f : Rows) : rowEval (rowEmbed f) = f := by
  ext j
  change ⟪formVec (Sum.inl j), ∑ i, (f i / 2) • formVec (Sum.inl i)⟫_ℂ = f j
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [inner_smul_right, inner_formVec10]
    norm_num
  · intro i _ hi
    simp [inner_smul_right, inner_formVec10, Ne.symm hi]
  · simp

private theorem rowEmbed_eval (t : SquareCopies) : rowEmbed (rowEval t) = Pi10 t := by
  rw [Pi10, formProj_apply_eq_sum forms10 _ represents_formVec10 (fun _ => 2)
    (fun _ => by norm_num) (fun v w => by rw [inner_formVec10])]
  rfl

private theorem rowEmbed_mem_sym (f : Rows) : rowEmbed f ∈ symSub 4 2 2 := by
  change (∑ j, (f j / 2) • formVec (Sum.inl j)) ∈ symSub 4 2 2
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (represents_formVec10 j).1

private theorem rowEval_proj (t : SquareCopies) : rowEval (Pi10 t) = rowEval t := by
  rw [← rowEmbed_eval, rowEval_embed]

private theorem proj_mem_sym (t : SquareCopies) : Pi10 t ∈ symSub 4 2 2 := by
  rw [← rowEmbed_eval]
  exact rowEmbed_mem_sym (rowEval t)

private theorem tmap_proj_comm {U : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2}
    (hU : ∀ x, detectionProbability Pi10 (U x) = detectionProbability Pi10 x)
    {t : SquareCopies} (ht : t ∈ symSub 4 2 2) :
    tmap 2 U.toLinearMap (Pi10 t) = Pi10 (tmap 2 U.toLinearMap t) := by
  have hζ := Complex.isPrimitiveRoot_exp (2 * 2 + 1) (by decide)
  have hmix (x y : Space 4 2) :
      ⟪tpow 2 (U x), Pi10 (tpow 2 (U y))⟫_ℂ = ⟪tpow 2 x, Pi10 (tpow 2 y)⟫_ℂ := by
    rw [inner_tpow_apply_eq_of_detection Pi10 (IsTest.isSelfAdjoint isTest_Pi10) hζ,
      inner_tpow_apply_eq_of_detection Pi10 (IsTest.isSelfAdjoint isTest_Pi10) hζ]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [← U.map_smul, ← U.map_add, hU]
  have htp (y : Space 4 2) :
      tmap 2 U.toLinearMap (Pi10 (tpow 2 y)) = Pi10 (tmap 2 U.toLinearMap (tpow 2 y)) := by
    have he : tmap 2 U.symm.toLinearMap (Pi10 (tpow 2 (U y))) = Pi10 (tpow 2 y) := by
      apply eq_of_inner_tpow (tmap_mem_symSub 2 _ (proj_mem_sym _)) (proj_mem_sym _)
      intro x
      rw [← adjoint_tmap_two, ContinuousLinearMap.adjoint_inner_left, tmap_tpow]
      change ⟪Pi10 (tpow 2 (U y)), tpow 2 (U x)⟫_ℂ = ⟪Pi10 (tpow 2 y), tpow 2 x⟫_ℂ
      rw [← inner_conj_symm (Pi10 (tpow 2 (U y))) (tpow 2 (U x)),
        ← inner_conj_symm (Pi10 (tpow 2 y)) (tpow 2 x), hmix]
    rw [tmap_tpow, ← he, (tmap_two_symm_apply U _).1]
    rfl
  induction ht using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨y, rfl⟩ := hs
    exact htp y
  | zero => simp
  | add u v _ _ hu hv => simp [map_add, hu, hv]
  | smul c u _ hu => simp [map_smul, hu]

/-- Preserving the detection probability of the square test `Π₁₀` induces an invertible linear
substitution on its ten forms. -/
theorem mem_tenFormSymmetries_of_detection_invariant {U : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2}
    (hU : ∀ x, detectionProbability Pi10 (U x) = detectionProbability Pi10 x) :
    U ∈ tenFormSymmetries := by
  have hUi (x : Space 4 2) : detectionProbability Pi10 (U.symm x) =
      detectionProbability Pi10 x := by
    rw [← hU (U.symm x), U.apply_symm_apply]
  let g (V : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2) : Rows →ₗ[ℂ] Rows :=
    rowEval ∘ₗ (tmap 2 V.toLinearMap).toLinearMap ∘ₗ rowEmbed
  have hg (V : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2)
      (hV : ∀ x, detectionProbability Pi10 (V x) = detectionProbability Pi10 x) (f : Rows) :
      g V.symm (g V f) = f := by
    change rowEval (tmap 2 V.symm.toLinearMap
      (rowEmbed (rowEval (tmap 2 V.toLinearMap (rowEmbed f))))) = f
    rw [rowEmbed_eval, ← tmap_proj_comm hV (rowEmbed_mem_sym f),
      (tmap_two_symm_apply V _).2, rowEval_proj, rowEval_embed]
  let e : Rows ≃ₗ[ℂ] Rows :=
    { g U with
      invFun := g U.symm
      left_inv := hg U hU
      right_inv := hg U.symm hUi }
  refine ⟨e, ?_⟩
  intro x
  change formsVec10 (U x) = rowEval (tmap 2 U.toLinearMap (rowEmbed (formsVec10 x)))
  rw [← rowEval_tpow x, rowEmbed_eval, tmap_proj_comm hU (tpow_mem_symSub 2 x),
    rowEval_proj, tmap_tpow, rowEval_tpow]
  rfl

/-- The unit maximizers of `r₁₀` form one orbit of `tenFormSymmetries`. -/
theorem square_maximum_single_orbit : Quoted_rem_sq_sphere_orbit := by
  intro a ha
  refine ⟨square_detectionProbability_le a ha, ?_, ?_⟩
  · intro h
    obtain ⟨U, hU, hUa⟩ := (square_maximum_transport a ha).2.mp h
    have hi (x : Space 4 2) : detectionProbability Pi10 (U.symm x) =
        detectionProbability Pi10 x := by
      rw [← hU (U.symm x), U.apply_symm_apply]
    refine ⟨U.symm, mem_tenFormSymmetries_of_detection_invariant hi, ?_⟩
    rw [← hUa, U.symm_apply_apply]
  · rintro ⟨V, hV, hVa⟩
    rw [← hVa]
    exact (quoted_rem_sq_sphere_orbit_converse hV).2

end QuantumLoops.Spin
