/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Excess.Weighted
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Invertible zeros of the triangle's product differences. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix

namespace QuantumLoops.Density

open Challenge.EntangledLoops

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

/-- A special linear loop on the triangle: links of determinant one with product the identity. -/
def TriangleClosed (X Y Z : Mat3) : Prop :=
  X.det = 1 ∧ Y.det = 1 ∧ Z.det = 1 ∧ X * Y * Z = 1

theorem rotate_scalar_product {X Y Z : Mat3} (hX : X.det ≠ 0) {δ : ℂ}
    (h : X * Y * Z = δ • (1 : Mat3)) : Y * Z * X = δ • (1 : Mat3) := by
  have hn : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
  calc
    Y * Z * X = X⁻¹ * (X * Y * Z) * X := by
      rw [← Matrix.mul_assoc X⁻¹, ← Matrix.mul_assoc X⁻¹, Matrix.nonsing_inv_mul X hn,
        Matrix.one_mul]
    _ = δ • (1 : Mat3) := by
      rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.nonsing_inv_mul X hn]

private theorem adjugate_eq_iff_product {X A : Mat3} (hX : X.det ≠ 0) :
    X.adjugate = A ↔ X * A = X.det • (1 : Mat3) := by
  constructor
  · rintro rfl
    exact Matrix.mul_adjugate _
  · intro h
    have hn : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
    calc
      X.adjugate = X⁻¹ * (X * X.adjugate) := by
        rw [Matrix.nonsing_inv_mul_cancel_left X _ hn]
      _ = X⁻¹ * (X * A) := by rw [Matrix.mul_adjugate, h]
      _ = A := Matrix.nonsing_inv_mul_cancel_left X _ hn

private theorem scalar_one_injective : Function.Injective (fun c : ℂ => c • (1 : Mat3)) := by
  intro a b h
  simpa using congrArg (fun M : Mat3 => M 0 0) h

/-- For invertible links, vanishing of the product differences is the common determinant and
    scalar product condition (prop:A3:invertible, triangle). -/
theorem triangle_omega_eq_zero_iff {X Y Z : Mat3}
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0) (hZ : Z.det ≠ 0) :
    Excess.omegaMap (ofBlocks ![X, Y, Z]) = 0 ↔
      ∃ δ : ℂ, δ ≠ 0 ∧ X * Y * Z = δ • (1 : Mat3) ∧
        X.det = δ ∧ Y.det = δ ∧ Z.det = δ := by
  have hblocks : qMap (ofBlocks ![X, Y, Z]) = 0 ↔
      X.adjugate = Y * Z ∧ Y.adjugate = Z * X ∧ Z.adjugate = X * Y := by
    constructor
    · intro h
      have block_eq (j : Fin 3) := congrArg (fun v => block v j) h
      simp only [Triangle.block_qMap, Core.block_ofBlocks, Core.block_zero, sub_eq_zero] at block_eq
      exact ⟨block_eq 0, block_eq 1, block_eq 2⟩
    · rintro ⟨hx, hy, hz⟩
      apply Core.ext_block
      intro j
      rw [Triangle.block_qMap, Core.block_zero]
      fin_cases j <;> simp [hx, hy, hz]
  rw [Excess.omegaMap, neg_eq_zero, hblocks, adjugate_eq_iff_product hX, adjugate_eq_iff_product hY,
    adjugate_eq_iff_product hZ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  constructor
  · rintro ⟨hx, hy, hz⟩
    have hy' := rotate_scalar_product hX hx
    have hz' := rotate_scalar_product hY hy'
    exact ⟨X.det, hX, hx, rfl, scalar_one_injective (hy.symm.trans hy'),
      scalar_one_injective (hz.symm.trans hz')⟩
  · rintro ⟨δ, -, hx, hdx, hdy, hdz⟩
    have hy := rotate_scalar_product hX hx
    have hz := rotate_scalar_product hY hy
    exact ⟨hdx ▸ hx, hdy ▸ hy, hdz ▸ hz⟩

/-- Scaling all three links by the inverse of any cube root gives a special linear loop. -/
theorem triangle_closed_of_common_det {X Y Z : Mat3} {δ c : ℂ}
    (hδ : δ ≠ 0) (hc : c ^ 3 = δ) (hp : X * Y * Z = δ • (1 : Mat3))
    (hX : X.det = δ) (hY : Y.det = δ) (hZ : Z.det = δ) :
    TriangleClosed (c⁻¹ • X) (c⁻¹ • Y) (c⁻¹ • Z) := by
  have hcu : (c⁻¹) ^ 3 * δ = 1 := by rw [inv_pow, hc, inv_mul_cancel₀ hδ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Matrix.det_smul, hX] using hcu
  · simpa [Matrix.det_smul, hY] using hcu
  · simpa [Matrix.det_smul, hZ] using hcu
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hp, smul_smul]
    have hcoeff : c⁻¹ * (c⁻¹ * c⁻¹) * δ = 1 := by simpa [pow_succ, mul_assoc] using hcu
    rw [hcoeff, one_smul]

theorem triangle_closed_iff {X Y Z : Mat3} :
    TriangleClosed X Y Z ↔ X.det = 1 ∧ Y.det = 1 ∧ Z = (X * Y)⁻¹ := by
  constructor
  · rintro ⟨hX, hY, -, hp⟩
    refine ⟨hX, hY, ?_⟩
    have hu : IsUnit (X * Y).det := by simp [Matrix.det_mul, hX, hY]
    rw [← Matrix.nonsing_inv_mul_cancel_left (X * Y) Z hu, hp, Matrix.mul_one]
  · rintro ⟨hX, hY, rfl⟩
    have hxy : (X * Y).det = 1 := by simp [Matrix.det_mul, hX, hY]
    refine ⟨hX, hY, ?_, Matrix.mul_nonsing_inv _ (by simp [hxy])⟩
    simp [Matrix.det_nonsing_inv, hxy]

/-- Scalar multiples of special linear loops on the triangle. -/
def scaledTriangleLoops : Set (Space 3 3) :=
  {v | ∃ (c : ℂ) (X Y : Mat3), X.det = 1 ∧ Y.det = 1 ∧
    v = c • ofBlocks ![X, Y, (X * Y)⁻¹]}

theorem triangle_qMap_eq_zero_of_closed {X Y Z : Mat3} (h : TriangleClosed X Y Z) :
    qMap (ofBlocks ![X, Y, Z]) = 0 := by
  obtain ⟨hX, hY, hZ, hp⟩ := h
  have hh := (triangle_omega_eq_zero_iff (by simp [hX]) (by simp [hY]) (by simp [hZ])).2
    ⟨1, one_ne_zero, by rwa [one_smul], hX, hY, hZ⟩
  simpa [Excess.omegaMap] using hh

theorem scaledTriangleLoops_zero {v : Space 3 3} (hv : v ∈ scaledTriangleLoops) :
    qMap v = 0 := by
  obtain ⟨c, X, Y, hX, hY, rfl⟩ := hv
  rw [Triangle.qMap_smul,
    triangle_qMap_eq_zero_of_closed (triangle_closed_iff.2 ⟨hX, hY, rfl⟩), smul_zero]

theorem scaledTriangleLoops_of_zero_of_invertible {v : Space 3 3} (hv : qMap v = 0)
    (hi : ∀ j : Fin 3, (block v j).det ≠ 0) : v ∈ scaledTriangleLoops := by
  let X := block v 0
  let Y := block v 1
  let Z := block v 2
  have he : ofBlocks ![X, Y, Z] = v := by
    apply Core.ext_block
    intro j
    fin_cases j <;> rfl
  obtain ⟨δ, hδ, hp, hX, hY, hZ⟩ :=
    (triangle_omega_eq_zero_iff (hi 0) (hi 1) (hi 2)).1 (by rw [he, Excess.omegaMap, hv, neg_zero])
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq δ (by norm_num : 0 < 3)
  have hc₀ : c ≠ 0 := by rintro rfl; norm_num at hc; exact hδ hc.symm
  obtain ⟨hX', hY', hZ'⟩ := triangle_closed_iff.1 (triangle_closed_of_common_det hδ hc hp hX hY hZ)
  refine ⟨c, c⁻¹ • X, c⁻¹ • Y, hX', hY', ?_⟩
  rw [← hZ', ← he]
  apply Core.ext_block
  intro j
  fin_cases j <;> simp [smul_smul, mul_inv_cancel₀ hc₀]

end QuantumLoops.Density
