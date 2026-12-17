/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Square.Restriction
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Compression to the symmetric square

In the coordinates given by a tangent isometry the compressed test acts on
the symmetric square of the square's state space. Working on this subspace
keeps the alternating tensors out of the zero eigenspace.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate
open Challenge.EntangledLoops QuantumLoops.Core

namespace QuantumLoops.Compression

/-- Two copies of the given isometry, before restriction to the symmetric square. -/
def tensorSquare (ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3) :
    Copies 4 2 2 →L[ℂ] Copies 3 3 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i =>
        ∑ κ : Fin 2 → Idx 4 2, (∏ j, ι (EuclideanSpace.single (κ j) 1) (i j)) * v κ
      map_add' := by
        intro v w
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        ext i
        simp [Finset.mul_sum, mul_left_comm] }

/-- Taking two identical copies commutes with the change of one-copy coordinates. -/
theorem tensorSquare_tpow (ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3) (x : Space 4 2) :
    tensorSquare ι (tpow 2 x) = tpow 2 (ι x) := by
  have hi (i : Idx 3 3) : ι x i = ∑ p, ι (EuclideanSpace.single p 1) i * x p := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Idx 4 2) ℂ).sum_repr x]
    simp [map_sum, map_smul, mul_comm]
  ext i
  change (∑ κ : Fin 2 → Idx 4 2, (∏ j, ι (EuclideanSpace.single (κ j) 1) (i j)) *
    (∏ j, x (κ j))) = ∏ j, ι x (i j)
  simp only [hi]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm

/-- Extend the compression by zero on the alternating tensors. -/
def compressed (ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3) : Op 4 2 2 :=
  symProj 4 2 2 ∘L (ContinuousLinearMap.adjoint (tensorSquare ι) ∘L Pi27 ∘L tensorSquare ι) ∘L
    symProj 4 2 2

/-- Matrix elements on pairs determine the full operator, including its normalization. -/
theorem compressed_eq (ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3)
    (h : ∀ u v, ⟪tpow 2 (ι u), Pi27 (tpow 2 (ι v))⟫_ℂ =
        (4 / 5 : ℂ) * ⟪tpow 2 u, Pi10 (tpow 2 v)⟫_ℂ) :
    compressed ι = (4 / 5 : ℂ) • Pi10 := by
  have hp := Square.isTest_Pi10
  unfold compressed
  have he := compress_eq_of_inner_tpow_apply
    (ContinuousLinearMap.adjoint (tensorSquare ι) ∘L Pi27 ∘L tensorSquare ι)
    ((4 / 5 : ℂ) • Pi10) (fun u v => by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        tensorSquare_tpow, _root_.smul_apply, inner_smul_right, h])
  rw [he, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    IsTest.comp_symProj hp, IsTest.symProj_comp hp]

/-- The symmetric square of the sixteen-dimensional state space. -/
abbrev S := ↥(symSub 4 2 2)

/-- The endomorphism on the symmetric square represented by an ambient operator. -/
def onSym (A : Op 4 2 2) : Module.End ℂ S :=
  ((symSub 4 2 2).orthogonalProjectionOnto ∘L A ∘L
    (symSub 4 2 2).subtypeL).toLinearMap

/-- On a symmetric input the square's ten-dimensional projection already has symmetric output. -/
theorem onSym_scaled_apply (x : S) :
    (onSym ((4 / 5 : ℂ) • Pi10) x : Copies 4 2 2) = (4 / 5 : ℂ) • Pi10 x := by
  change symProj 4 2 2 ((4 / 5 : ℂ) • Pi10 x) = _
  rw [map_smul, ← ContinuousLinearMap.comp_apply, IsTest.symProj_comp Square.isTest_Pi10]

/-- The two eigenspace dimensions of the compressed test on the symmetric square. -/
theorem compressed_multiplicities (A : Op 4 2 2) (h : A = (4 / 5 : ℂ) • Pi10) :
    Module.finrank ℂ (Module.End.eigenspace (onSym A) (4 / 5 : ℂ)) = 10 ∧
    Module.finrank ℂ (Module.End.eigenspace (onSym A) 0) = 126 := by
  subst A
  let f := onSym ((4 / 5 : ℂ) • Pi10)
  let K := formSpan forms10
  let j : K →ₗ[ℂ] S := Submodule.inclusion (formSpan_le_symSub forms10)
  have hj : Function.Injective j := Submodule.inclusion_injective _
  have fix (x : S) : f x = (4 / 5 : ℂ) • x ↔ x ∈ LinearMap.range j := by
    have hk : (x : Copies 4 2 2) ∈ K ↔ x ∈ LinearMap.range j := by
      constructor
      · intro h
        exact ⟨⟨x.val, h⟩, rfl⟩
      · rintro ⟨u, rfl⟩
        exact u.property
    rw [← hk, ← Submodule.starProjection_eq_self_iff, ← Subtype.val_inj]
    change (onSym _ _ : Copies 4 2 2) = (4 / 5 : ℂ) • (x : Copies 4 2 2) ↔ _
    rw [onSym_scaled_apply, smul_right_inj (by norm_num : (4 / 5 : ℂ) ≠ 0)]
    rfl
  have hE : Module.End.eigenspace f (4 / 5 : ℂ) = LinearMap.range j := by
    ext1 x
    exact Module.End.mem_eigenspace_iff.trans (fix x)
  have hr : LinearMap.range f = LinearMap.range j := by
    ext1 x
    constructor
    · rintro ⟨u, rfl⟩
      have hx : (f u : Copies 4 2 2) ∈ K := by
        rw [show (f u : Copies 4 2 2) = _ from onSym_scaled_apply u]
        exact K.smul_mem _ (Submodule.starProjection_apply_mem K _)
      exact ⟨⟨(f u).val, hx⟩, rfl⟩
    · intro hx
      exact ⟨(4 / 5 : ℂ)⁻¹ • x, by
        rw [map_smul, (fix x).mpr hx, inv_smul_smul₀ (by norm_num : (4 / 5 : ℂ) ≠ 0)]⟩
  have hdim : Module.finrank ℂ (LinearMap.range j) = 10 :=
    (LinearMap.finrank_range_of_inj hj).trans Square.finrank_formSpan_forms10
  constructor
  · exact (congrArg (fun U : Submodule ℂ S => Module.finrank ℂ U) hE).trans hdim
  · change Module.finrank ℂ (Module.End.eigenspace f 0) = 126
    rw [Module.End.eigenspace_zero]
    have h₀ := LinearMap.finrank_range_add_finrank_ker f
    have h₁ : Module.finrank ℂ S = 136 := finrank_symSub_four_two_two
    rw [hr, hdim, h₁] at h₀
    omega

/-- On the symmetric square the tensor map preserves the inner product.
The pure squares span, and on those vectors the pairing is the square of the
one-copy pairing. -/
theorem tensorSquare_inner (ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3)
    (u v : Copies 4 2 2) (hu : u ∈ symSub 4 2 2) (hv : v ∈ symSub 4 2 2) :
    ⟪tensorSquare ι u, tensorSquare ι v⟫_ℂ = ⟪u, v⟫_ℂ := by
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨x, rfl⟩ := h
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨y, rfl⟩ := h
      rw [tensorSquare_tpow, tensorSquare_tpow, inner_tpow, inner_tpow, ι.inner_map_map]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, inner_add_right, inner_add_right, hx, hy]
    | smul c x _ hx => rw [map_smul, inner_smul_right, inner_smul_right, hx]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, inner_add_left, inner_add_left, hx, hy]
  | smul c x _ hx => rw [map_smul, inner_smul_left, inner_smul_left, hx]

/-- The quartic identity for a given inclusion already determines the compression.
Polarizing the two probabilities recovers the mixed matrix elements. -/
theorem compressed_eq_of_probability (ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3)
    (h : ∀ u, rDet (ι u) = 4 / 5 * detectionProbability Pi10 u) :
    compressed ι = (4 / 5 : ℂ) • Pi10 := by
  have hζ := Complex.isPrimitiveRoot_exp (2 * 2 + 1) (by decide)
  apply compressed_eq
  intro u v
  rw [inner_tpow_apply_eq_of_detection Pi27
        (IsTest.isSelfAdjoint Triangle.isTest_Pi27) hζ,
      inner_tpow_apply_eq_of_detection Pi10 (IsTest.isSelfAdjoint Square.isTest_Pi10) hζ,
      mul_left_comm (4 / 5 : ℂ)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul, ← map_add, ← rDet, h]
  push_cast
  ring

/-- At every unit zero, the compression in tangent coordinates has eigenvalue
`4/5` in ten dimensions and zero in the other 126. -/
theorem compression_everywhere (x : Space 3 3) (hx : IsCoherent x) :
    ∃ ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3,
      (∀ y, y ∈ LinearMap.range ι.toLinearMap ↔
        qMap (x + y) - qMap x - qMap y = 0 ∧ ⟪x, y⟫_ℂ = 0) ∧
      compressed ι = (4 / 5 : ℂ) • Pi10 ∧
      Module.finrank ℂ (Module.End.eigenspace (onSym (compressed ι)) (4 / 5 : ℂ)) = 10 ∧
      Module.finrank ℂ (Module.End.eigenspace (onSym (compressed ι)) 0) = 126 := by
  obtain ⟨ι, -, hi, hc⟩ := Square.restriction x hx
  have he := compressed_eq ι hc
  exact ⟨ι, hi, he, compressed_multiplicities _ he⟩

end QuantumLoops.Compression
