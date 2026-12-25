/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Core.Copies
public import QuantumLoops.Square.Spinors
public import QuantumLoops.Square.SpaceSL2
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The normalization of a zero of the ten forms with invertible links to a special linear loop. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Challenge.EntangledLoops

namespace QuantumLoops.SquareClosure

open Square.SqSpace (M2 InLoop)

def tenZero : Set (Space 4 2) :=
  {x | pForm x = 0 ∧ rForm x = 0 ∧ rho1 x = 0 ∧ rho2 x = 0}

def rescaledLoopSet : Set (Space 4 2) :=
  {x | ∃ (s t : ℂ) (A B C D : M2), InLoop A B C D ∧
      x = ofBlocks ![s • A, t • B, s • C, t • D]}

theorem mem_rescaledLoopSet_iff (x : Space 4 2) :
    x ∈ rescaledLoopSet ↔ ∃ (s t : ℂ) (A B C : M2),
      A.det = 1 ∧ B.det = 1 ∧ C.det = 1 ∧
      x = ofBlocks ![s • A, t • B, s • C, t • (A * B * C)⁻¹] := by
  constructor
  · rintro ⟨s, t, A, B, C, D, ⟨ha, hb, hc, _, hprod⟩, rfl⟩
    exact ⟨s, t, A, B, C, ha, hb, hc, by rw [Matrix.inv_eq_right_inv hprod]⟩
  · rintro ⟨s, t, A, B, C, ha, hb, hc, rfl⟩
    have hdet : (A * B * C).det = 1 := by simp [Matrix.det_mul, ha, hb, hc]
    have hprod := Matrix.mul_nonsing_inv (A := A * B * C) (hdet ▸ isUnit_one)
    have hd := congrArg Matrix.det hprod
    rw [Matrix.det_mul, hdet, one_mul, Matrix.det_one] at hd
    exact ⟨s, t, A, B, C, _, ⟨ha, hb, hc, hd, hprod⟩, rfl⟩

private theorem cancel_right_det (A B C : M2) (hC : C.det ≠ 0) (h : A * C = B * C) :
    A = B := Matrix.mul_left_injective_of_inv C C⁻¹ (Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC)) h

theorem tenZero_iff_of_det_ne_zero (A B C D : M2)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hC : C.det ≠ 0) (hD : D.det ≠ 0) :
    ofBlocks ![A, B, C, D] ∈ tenZero ↔
      ∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ A.det = α ∧ C.det = α ∧ B.det = β ∧ D.det = β ∧
        A * B * C * D = (α * β) • (1 : M2) := by
  change pForm (ofBlocks ![A, B, C, D]) = 0 ∧ rForm (ofBlocks ![A, B, C, D]) = 0 ∧
    rho1 (ofBlocks ![A, B, C, D]) = 0 ∧ rho2 (ofBlocks ![A, B, C, D]) = 0 ↔ _
  change A * B - (C * D).adjugate = 0 ∧ B * C - (D * A).adjugate = 0 ∧
    A.det - C.det = 0 ∧ B.det - D.det = 0 ↔ _
  simp only [sub_eq_zero]
  constructor
  · rintro ⟨hp, _, hac, hbd⟩
    refine ⟨A.det, B.det, hA, hB, rfl, hac.symm, rfl, hbd.symm, ?_⟩
    rw [Matrix.mul_assoc (A * B), hp, Matrix.adjugate_mul, Matrix.det_mul, hac, hbd]
  · rintro ⟨a, b, _, _, ha, hc, hb, hd, h⟩
    have hcd : (C * D).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hC hD
    have hda : (D * A).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hD hA
    have hrot : B * C * D * A = (a * b) • (1 : M2) := by
      apply Matrix.mul_right_injective_of_inv A⁻¹ A (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA))
      change A * (B * C * D * A) = A * ((a * b) • (1 : M2))
      calc
        _ = (A * B * C * D) * A := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
    refine ⟨cancel_right_det _ _ (C * D) hcd ?_, cancel_right_det _ _ (D * A) hda ?_,
      ha.trans hc.symm, hb.trans hd.symm⟩
    · rw [Matrix.adjugate_mul, Matrix.det_mul, hc, hd, ← Matrix.mul_assoc, h]
    · rw [Matrix.adjugate_mul, Matrix.det_mul, ha, hd, ← Matrix.mul_assoc, hrot, mul_comm a b]

theorem normalized_inLoop (A B C D : M2) {a b s t : ℂ}
    (ha : A.det = a) (hc : C.det = a) (hb : B.det = b) (hd : D.det = b)
    (h : A * B * C * D = (a * b) • (1 : M2)) (hs : s ^ 2 = a) (ht : t ^ 2 = b)
    (hs0 : s ≠ 0) (ht0 : t ≠ 0) :
    InLoop (s⁻¹ • A) (t⁻¹ • B) (s⁻¹ • C) (t⁻¹ • D) := by
  have hdet (X : M2) (c : ℂ) (hc : c ≠ 0) (hx : X.det = c ^ 2) :
      (c⁻¹ • X).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hx, ← mul_pow, inv_mul_cancel₀ hc, one_pow]
  refine ⟨hdet A s hs0 (ha.trans hs.symm), hdet B t ht0 (hb.trans ht.symm),
    hdet C s hs0 (hc.trans hs.symm), hdet D t ht0 (hd.trans ht.symm), ?_⟩
  simp only [smul_mul_smul_comm, h, smul_smul]
  rw [← hs, ← ht, show s⁻¹ * t⁻¹ * s⁻¹ * t⁻¹ * (s ^ 2 * t ^ 2) = 1 by
    field_simp [hs0, ht0], one_smul]

theorem mem_rescaledLoopSet_of_tenZero_of_det_ne_zero (x : Space 4 2)
    (hx : x ∈ tenZero) (h : ∀ j : Fin 4, (block x j).det ≠ 0) :
    x ∈ rescaledLoopSet := by
  let A := block x 0
  let B := block x 1
  let C := block x 2
  let D := block x 3
  have hblocks : ofBlocks ![A, B, C, D] = x := by
    apply Core.ext_block
    intro j
    fin_cases j <;> rfl
  obtain ⟨a, b, ha0, hb0, ha, hc, hb, hd, hp⟩ :=
    (tenZero_iff_of_det_ne_zero A B C D (h 0) (h 1) (h 2) (h 3)).mp (hblocks.symm ▸ hx)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 2)
  have hs0 : s ≠ 0 := by intro hz; exact ha0 (by simpa [hz] using hs.symm)
  have ht0 : t ≠ 0 := by intro hz; exact hb0 (by simpa [hz] using ht.symm)
  exact ⟨s, t, s⁻¹ • A, t⁻¹ • B, s⁻¹ • C, t⁻¹ • D,
    normalized_inLoop A B C D ha hc hb hd hp hs ht hs0 ht0,
    by simpa [smul_smul, hs0, ht0] using hblocks.symm⟩

theorem rescaledLoopSet_subset_tenZero : rescaledLoopSet ⊆ tenZero := by
  rintro x ⟨s, t, A, B, C, D, ⟨ha, hb, hc, hd, hprod⟩, rfl⟩
  have hzero : ofBlocks ![A, B, C, D] ∈ tenZero :=
    (tenZero_iff_of_det_ne_zero A B C D (by simp [ha]) (by simp [hb]) (by simp [hc])
      (by simp [hd])).mpr ⟨1, 1, one_ne_zero, one_ne_zero, ha, hc, hb, hd, by simpa using hprod⟩
  obtain ⟨hp, hr, _, _⟩ := hzero
  change A * B - (C * D).adjugate = 0 at hp
  change B * C - (D * A).adjugate = 0 at hr
  change (s • A) * (t • B) - ((s • C) * (t • D)).adjugate = 0 ∧
    (t • B) * (s • C) - ((t • D) * (s • A)).adjugate = 0 ∧
    (s • A).det - (s • C).det = 0 ∧ (t • B).det - (t • D).det = 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, Matrix.adjugate_smul, Fintype.card_fin]
    simp [← smul_sub, hp]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, Matrix.adjugate_smul, Fintype.card_fin]
    simp [← smul_sub, hr]
  · simp [ha, hc]
  · simp [hb, hd]

end QuantumLoops.SquareClosure
