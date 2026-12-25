/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Uniqueness.Support

/-! A symmetric contraction of the product differences has scalar coefficients in trace pairing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Challenge.EntangledLoops
open scoped BigOperators

namespace QuantumLoops.Uniqueness

/-- The second directional derivative of a combination of the product differences in coordinate
directions. -/
def contraction (C : Index → Index → ℂ) (i j k : Index) : ℂ :=
  ∑ p, C i p * twoPolar (e j) (e k) p

theorem contraction_swap (C : Index → Index → ℂ) (i j k : Index) :
    contraction C i j k = contraction C i k j := by
  simp only [contraction, twoPolar_comm (e j) (e k)]

private theorem contraction_zero (C : Index → Index → ℂ) {i j k : Index}
    (h : twoPolar (e j) (e k) = 0) : contraction C i j k = 0 := by
  simp [contraction, h]

private theorem contraction_neg (C : Index → Index → ℂ) {i j k p : Index}
    (h : twoPolar (e j) (e k) = -e p) : contraction C i j k = -C i p := by
  simp [contraction, h, e_apply, mul_ite, neg_ite]

private theorem link_cases (l m : Fin 3) : m = l ∨ m = l + 1 ∨ m = l + 2 := by
  fin_cases l <;> fin_cases m <;> decide

private theorem add_cycle (l : Fin 3) : l + 1 + 1 = l + 2 ∧ l + 1 + 2 = l ∧
    l + 2 + 1 = l ∧ l + 2 + 2 = l + 1 := by
  fin_cases l <;> decide

private theorem coefficient_off_link (C : Index → Index → ℂ)
    (hs : ∀ i j k, contraction C i j k = contraction C j i k)
    (l m r t u v : Fin 3) (hlm : m ≠ l) : C (m,u,v) (l,r,t) = 0 := by
  rcases link_cases l m with he | he | he
  · exact (hlm he).elim
  · subst m
    let p : Index := (l,r,t)
    let i : Index := (l + 1,u,v)
    let j : Index := (l + 1,r,v)
    let k : Index := (l + 2,v,t)
    have hp : contraction C i j k = -C i p :=
      contraction_neg C (by simp [j, k, p, twoPolar_forward])
    have hz : contraction C k i j = 0 :=
      contraction_zero C (twoPolar_same_col (l + 1) v u r)
    have heq := (contraction_swap C i j k).trans (hs i k j)
    rw [hp, hz, neg_eq_zero] at heq
    exact heq
  · subst m
    let p : Index := (l,r,t)
    let i : Index := (l + 2,u,v)
    let j : Index := (l + 1,r,u)
    let k : Index := (l + 2,u,t)
    have hp : contraction C i j k = -C i p :=
      contraction_neg C (by simp [j, k, p, twoPolar_forward])
    have hz : contraction C j i k = 0 :=
      contraction_zero C (twoPolar_same_row (l + 2) u v t)
    have heq := hs i j k
    rw [hp, hz, neg_eq_zero] at heq
    exact heq

private theorem coefficient_off_transpose (C : Index → Index → ℂ)
    (hs : ∀ i j k, contraction C i j k = contraction C j i k)
    (l r t u v : Fin 3) (hne : (u,v) ≠ (t,r)) : C (l,u,v) (l,r,t) = 0 := by
  obtain ⟨h11,h12,h21,h22⟩ := add_cycle l
  let p : Index := (l,r,t)
  let i : Index := (l,u,v)
  let j : Index := (l + 1,r,0)
  let k : Index := (l + 2,0,t)
  have hp : contraction C i j k = -C i p :=
    contraction_neg C (by simp [j, k, p, twoPolar_forward])
  by_cases hvr : v = r
  · have htu : t ≠ u := by
      intro h
      exact hne (Prod.ext h.symm hvr)
    have hz : contraction C j i k = 0 := by
      apply contraction_zero C
      rw [twoPolar_comm]
      simpa [i, k, h11, h12, htu] using twoPolar_forward (l + 1) 0 t u v
    have heq := hs i j k
    rw [hp, hz, neg_eq_zero] at heq
    exact heq
  · have hz : contraction C k i j = 0 := by
      apply contraction_zero C
      simpa [i, j, h21, h22, hvr] using twoPolar_forward (l + 2) u v r 0
    have heq := (contraction_swap C i j k).trans (hs i k j)
    rw [hp, hz, neg_eq_zero] at heq
    exact heq

private def diagon (C : Index → Index → ℂ) (l r c : Fin 3) : ℂ :=
  C (l,r,c) (l,c,r)

private theorem cyclic_coefficients (C : Index → Index → ℂ)
    (hs : ∀ i j k, contraction C i j k = contraction C j i k)
    (r c d : Fin 3) :
    diagon C 0 r c = diagon C 1 c d ∧ diagon C 0 r c = diagon C 2 d r := by
  let i : Index := (0,r,c)
  let j : Index := (1,c,d)
  let k : Index := (2,d,r)
  have hi : contraction C i j k = -diagon C 0 r c :=
    contraction_neg C (by simpa [j, k] using twoPolar_forward 0 c d d r)
  have hj : contraction C j k i = -diagon C 1 c d :=
    contraction_neg C (by simpa [k, i] using twoPolar_forward 1 d r r c)
  have hk : contraction C k i j = -diagon C 2 d r :=
    contraction_neg C (by simpa [i, j] using twoPolar_forward 2 r c c d)
  constructor
  · have h := (hs i j k).trans (contraction_swap C j i k)
    rw [hi, hj, neg_inj] at h
    exact h
  · have h := (contraction_swap C i j k).trans (hs i k j)
    rw [hi, hk, neg_inj] at h
    exact h

private theorem diagonal_scalar (C : Index → Index → ℂ)
    (hs : ∀ i j k, contraction C i j k = contraction C j i k)
    (l r c : Fin 3) : diagon C l r c = diagon C 0 0 0 := by
  have h0 (r c : Fin 3) : diagon C 0 r c = diagon C 0 0 0 := by
    calc
      diagon C 0 r c = diagon C 1 c 0 := (cyclic_coefficients C hs r c 0).1
      _ = diagon C 0 0 c := (cyclic_coefficients C hs 0 c 0).1.symm
      _ = diagon C 2 0 0 := (cyclic_coefficients C hs 0 c 0).2
      _ = diagon C 0 0 0 := (cyclic_coefficients C hs 0 0 0).2.symm
  fin_cases l
  · exact h0 r c
  · exact (cyclic_coefficients C hs 0 r c).1.symm.trans (h0 0 r)
  · exact (cyclic_coefficients C hs c 0 r).2.symm.trans (h0 c 0)

def transposeIndex (i : Index) : Index := (i.1,i.2.2,i.2.1)

/-- Symmetry under commuting mixed partials forces one shared scalar across the three links. -/
theorem coefficients_scalar (C : Index → Index → ℂ)
    (hs : ∀ i j k, contraction C i j k = contraction C j i k) (i p : Index) :
    C i p = if p = transposeIndex i then C (0,0,0) (0,0,0) else 0 := by
  obtain ⟨m,u,v⟩ := i
  obtain ⟨l,r,t⟩ := p
  by_cases he : (l,r,t) = transposeIndex (m,u,v)
  · simp only [he, ↓reduceIte]
    exact diagonal_scalar C hs m u v
  · simp only [he, ↓reduceIte]
    by_cases hm : m = l
    · subst m
      apply coefficient_off_transpose C hs
      intro h
      exact he (Prod.ext rfl (Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm))
    · exact coefficient_off_link C hs l m r t u v hm

end QuantumLoops.Uniqueness
