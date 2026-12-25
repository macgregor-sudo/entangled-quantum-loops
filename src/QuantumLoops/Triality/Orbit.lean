/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Triality.Algebra
public import QuantumLoops.Variable.Triple

/-! Constructive double-unit transitivity of the isometric triples of the octonions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Challenge.EntangledLoops QuantumLoops.Measure QuantumLoops.Variable

namespace QuantumLoops.Triality

private def normEquiv (f : Octonion →ₗ[ℝ] Octonion)
    (h : ∀ x, octNormSq (f x) = octNormSq x) : Octonion ≃ₗ[ℝ] Octonion := by
  have hi : Function.Injective f := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply (normSq_eq_zero_iff _).mp
    rw [← h, map_sub, hxy, sub_self]
    exact (normSq_eq_zero_iff _).mpr rfl
  exact LinearEquiv.ofBijective f ⟨hi, LinearMap.surjective_of_injective hi⟩

private def middleTriple (a : Octonion) (ha : octNormSq a = 1) : IsometricTriple := by
  have hL (x : Octonion) : octNormSq (mulLeft a x) = octNormSq x := by
    change octNormSq (octMul a x) = _
    rw [normSq_mul, ha, _root_.one_mul]
  have hR (x : Octonion) : octNormSq (mulRight a x) = octNormSq x := by
    change octNormSq (octMul x a) = _
    rw [normSq_mul, ha, _root_.mul_one]
  have hC (x : Octonion) : octNormSq (((mulRight a).comp (mulLeft a)) x) = octNormSq x := by
    change octNormSq (mulRight a (mulLeft a x)) = _
    rw [hR, hL]
  exact ⟨normEquiv _ hL, normEquiv _ hR, normEquiv _ hC, hL, hR, hC, moufang_middle a⟩

/-- For purely imaginary `q` this isometric triple fixes the identity element in the first
slot. It multiplies the second slot by q̄. -/
private def pureTriple (q : Octonion) (hq : octNormSq q = 1) : IsometricTriple := by
  let A := -((mulRight q).comp (mulLeft q))
  let B := mulLeft (octConj q)
  let C := -(mulLeft q)
  have hA (x : Octonion) : octNormSq (A x) = octNormSq x := by
    change octNormSq (-octMul (octMul q x) q) = _
    rw [normSq_neg, normSq_mul, normSq_mul, hq, _root_.one_mul, _root_.mul_one]
  have hB (x : Octonion) : octNormSq (B x) = octNormSq x := by
    change octNormSq (octMul (octConj q) x) = _
    rw [normSq_mul, normSq_conj, hq, _root_.one_mul]
  have hC (x : Octonion) : octNormSq (C x) = octNormSq x := by
    change octNormSq (-octMul q x) = _
    rw [normSq_neg, normSq_mul, hq, _root_.one_mul]
  refine ⟨normEquiv A hA, normEquiv B hB, normEquiv C hC, hA, hB, hC, ?_⟩
  intro x y
  change octMul (-octMul (octMul q x) q) (octMul (octConj q) y) = -octMul q (octMul x y)
  rw [mul_neg_left, moufang_left, mul_conj_cancel_left, hq, one_smul]

private theorem pureTriple_A_one (q : Octonion) (hn : octNormSq q = 1) (hq : q.1.re = 0) :
    (pureTriple q hn).A (octScalar 1) = octScalar 1 := by
  change -octMul (octMul q (octScalar 1)) q = _
  rw [mul_one]
  have h := mul_conj q
  rwa [conj_eq_neg_of_pure hq, mul_neg_right, hn] at h

private theorem pureTriple_B_apply (q : Octonion) (hn : octNormSq q = 1) (x : Octonion) :
    (pureTriple q hn).B x = octMul (octConj q) x := rfl

private def composeTriple (first second : IsometricTriple) : IsometricTriple where
  A := first.A.trans second.A
  B := first.B.trans second.B
  C := first.C.trans second.C
  norm_A x := by simp only [LinearEquiv.trans_apply, second.norm_A, first.norm_A]
  norm_B x := by simp only [LinearEquiv.trans_apply, second.norm_B, first.norm_B]
  norm_C x := by simp only [LinearEquiv.trans_apply, second.norm_C, first.norm_C]
  mul x y := by simp only [LinearEquiv.trans_apply, second.mul, first.mul]

private theorem compose_A (first second : IsometricTriple) (x : Octonion) :
    (composeTriple first second).A x = second.A (first.A x) := rfl

private theorem compose_B (first second : IsometricTriple) (x : Octonion) :
    (composeTriple first second).B x = second.B (first.B x) := rfl

private theorem conj_smul (c : ℝ) (x : Octonion) : octConj (c • x) = c • octConj x := by
  apply Prod.ext <;> ext <;> simp [octConj]

private theorem exists_pure_factor (z : Octonion) :
    ∃ q : Octonion, octNormSq q = 1 ∧ q.1.re = 0 ∧ (octMul (octConj q) z).1.re = 0 := by
  obtain ⟨q, hq₀, hq, hqz⟩ : ∃ q : Octonion, q ≠ 0 ∧ q.1.re = 0 ∧
      (octMul (octConj q) z).1.re = 0 := by
    by_cases hz : z.1.imI = 0 ∧ z.1.imJ = 0
    · let u : Octonion := (⟨0, 1, 0, 0⟩, 0)
      refine ⟨u, ?_, rfl, ?_⟩
      · intro h
        have hh := congrArg (fun a : Octonion => a.1.imI) h
        simp [u] at hh
      · simp [u, octMul, octConj, hz.1]
    · let u : Octonion := (⟨0, z.1.imJ, -z.1.imI, 0⟩, 0)
      refine ⟨u, ?_, rfl, ?_⟩
      · intro h
        have hi := congrArg (fun a : Octonion => a.1.imI) h
        have hj := congrArg (fun a : Octonion => a.1.imJ) h
        exact hz ⟨by simpa [u] using hj, by simpa [u] using hi⟩
      · simp [u, octMul, octConj]
        ring
  let a := octNormSq q
  have ha : 0 < a := by
    have hn : 0 ≤ a := add_nonneg Quaternion.normSq_nonneg Quaternion.normSq_nonneg
    exact lt_of_le_of_ne hn (Ne.symm ((normSq_eq_zero_iff q).not.mpr hq₀))
  let c := (Real.sqrt a)⁻¹
  refine ⟨c • q, ?_, ?_, ?_⟩
  · rw [normSq_smul, show octNormSq q = a by rfl]
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']
  · simp [hq]
  · rw [conj_smul]
    have he : octMul (c • octConj q) z = c • octMul (octConj q) z :=
      (mulRight z).map_smul c (octConj q)
    rw [he]
    simp [hqz]

/-- Isometric triples of the real octonions send any pair of unit octonions to the pair of
identities. -/
theorem exists_isometricTriple_sends_units (a b : Octonion)
    (ha : octNormSq a = 1) (hb : octNormSq b = 1) :
    ∃ T : IsometricTriple, T.A a = octScalar 1 ∧ T.B b = octScalar 1 := by
  let T₁ := middleTriple (octConj a) (by rwa [normSq_conj])
  have hA : T₁.A a = octScalar 1 := by
    change octMul (octConj a) a = _
    rw [conj_mul, ha]
  let z := T₁.B b
  have hz : octNormSq z = 1 := (T₁.norm_B b).trans hb
  obtain ⟨q, hnq, hq, hqz⟩ := exists_pure_factor z
  let T₂ := pureTriple q hnq
  let w := T₂.B z
  have hnw : octNormSq w = 1 := (T₂.norm_B z).trans hz
  have hw : w.1.re = 0 := hqz
  let T₃ := pureTriple w hnw
  refine ⟨composeTriple (composeTriple T₁ T₂) T₃, ?_, ?_⟩
  · have h₂ : T₂.A (octScalar 1) = octScalar 1 := pureTriple_A_one q hnq hq
    have h₃ : T₃.A (octScalar 1) = octScalar 1 := pureTriple_A_one w hnw hw
    simp only [compose_A, hA, h₂, h₃]
  · rw [compose_B, compose_B]
    have h₃ : T₃.B w = octMul (octConj w) w := pureTriple_B_apply w hnw w
    exact h₃.trans (by rw [conj_mul, hnw])

end QuantumLoops.Triality
