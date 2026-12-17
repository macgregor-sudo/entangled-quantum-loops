/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Loops.Criterion
public import QuantumLoops.Count.Centre
public import QuantumLoops.Count.TriangleKValues

/-!
# Copies needed on the triangle

On the triangle (`m = 3`) with `d ≥ 2`: if `d` is even, no number of copies gives an unambiguous
test of positive power; if `d` is odd, the least number of copies with positive power is `d` when
`3 ∤ d` and `2d/3` when `3 ∣ d`.

Zero power below the bound, and for even `d`, comes from counting links
(`QuantumLoops.Count.count_centre`, The central character degree count) and the arithmetic of
`QuantumLoops.Count.TriangleK.triangle_count_even` and `triangle_count_bound`. Positive power at
the bound comes from the form criterion `QuantumLoops.Loops.pStar_pos_iff_form` (from `lem:tests` (b))
applied to `det x₁ − det x₂` (degree `d`) or, for `d = 3j`, to the column-determinant form
`det[x₁x₂A | B] − det[A | x₃B]` (degree `2j`).

The triangle also follows from the general threshold theorem in `QuantumLoops.Count.Threshold`.
For even `d`, a change of frames realizes the reversal up to phase (the all-copy parity criterion).

## Main results

* `QuantumLoops.Count.pStar_triangle_eq_zero_of_even`: `p*⁽ᵏ⁾(3,d) = 0` for even `d` and every `k`.
* `QuantumLoops.Count.isLeast_pStar_triangle`: for odd `d ≥ 3`, the least `k` with
  `p*⁽ᵏ⁾(3,d) > 0` is `2d/3` if `3 ∣ d` and `d` otherwise.
* `QuantumLoops.Count.pStar_triangle_pos`, `QuantumLoops.Count.pStar_triangle_eq_zero_of_lt`: the
  two halves of the least-`k` statement.
* `QuantumLoops.Count.pStar_three_three_two_pos`: `p*⁽²⁾(3,3) > 0`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops QuantumLoops.Count.TriangleK

namespace QuantumLoops.Count

/-- Positive power from a form: a form of degree `k` on the triangle that vanishes on every
reference state and not at `ψ₁(1)` gives `p*⁽ᵏ⁾(3,d) > 0` (`lem:tests` (b)). -/
theorem pStar_triangle_pos_of_isForm {d k : ℕ} {f : Space 3 d → ℂ} (hf : IsForm k f)
    (h0 : ∀ g, f (refState g) = 0) (h1 : f (revState 0 (1 : Frames 3 d)) ≠ 0) :
    0 < pStar 3 d k := by
  obtain ⟨v, hv, hvf⟩ := hf.exists_symSub
  exact (Loops.pStar_pos_iff_form (by norm_num)).mpr
    ⟨v, hv, fun g => by rw [hvf, h0], by rw [hvf]; exact h1⟩

/-- Positive power on the triangle gives two link-count vectors of `k` copies whose differences
are all congruent modulo `d`, one of them odd (the central character degree count). -/
theorem exists_count_of_pStar_triangle_pos {d k : ℕ} (hd : 0 < d) (h : 0 < pStar 3 d k) :
    ∃ (n n' : Fin 3 → ℕ) (i : Fin 3), ∑ l, n l = k ∧ ∑ l, n' l = k ∧
      (∀ l l' : Fin 3, ((n l : ℤ) - n' l) ≡ ((n l' : ℤ) - n' l') [ZMOD d]) ∧
      Odd ((n i : ℤ) - n' i) := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨v, hv, g, i, hvi⟩ := Loops.pStar_pos_iff_exists.mp h
  obtain ⟨ι, ι', -, -, hs, hs', -, hcong, hodd⟩ := count_centre hv hvi
  exact ⟨_, _, i, hs, hs', hcong, hodd⟩

/-- `note:threshold`, even dimension: on the triangle with `d` even, `p*⁽ᵏ⁾(3,d) = 0` for
every number of copies `k`. -/
theorem pStar_triangle_eq_zero_of_even :
    ∀ d : ℕ, 2 ≤ d → Even d → ∀ k, pStar 3 d k = 0 := by
  intro d hd he k
  by_contra hne
  obtain ⟨n, n', i, hs, hs', hcong, hodd⟩ := exists_count_of_pStar_triangle_pos (by omega)
    (lt_of_le_of_ne Core.pStar_nonneg (Ne.symm hne))
  exact triangle_count_even n n' hs hs' he hcong i hodd

/-- `note:threshold`, zero power below the bound: for odd `d`, fewer than `d` copies
(`3 ∤ d`) or `2d/3` copies (`3 ∣ d`) give `p*⁽ᵏ⁾(3,d) = 0`. -/
theorem pStar_triangle_eq_zero_of_lt {d k : ℕ} (hd : 0 < d)
    (hk : k < if 3 ∣ d then 2 * d / 3 else d) : pStar 3 d k = 0 := by
  by_contra hne
  obtain ⟨n, n', i, hs, hs', hcong, hodd⟩ := exists_count_of_pStar_triangle_pos hd
    (lt_of_le_of_ne Core.pStar_nonneg (Ne.symm hne))
  exact absurd (triangle_count_bound n n' hs hs' hcong i hodd) (not_le.mpr hk)

/-- `note:threshold`, positive power at the bound: for odd `d ≥ 3`,
`p*⁽ᵏ⁾(3,d) > 0` at `k = 2d/3` if `3 ∣ d` (form `det[x₁x₂A | B] − det[A | x₃B]`) and at `k = d`
otherwise (form `det x₁ − det x₂`). -/
theorem pStar_triangle_pos {d : ℕ} (hd : 3 ≤ d) (ho : Odd d) :
    0 < pStar 3 d (if 3 ∣ d then 2 * d / 3 else d) := by
  have hc : triScale d ≠ 0 := triScale_ne_zero (by omega)
  split_ifs with h3
  · obtain ⟨j, hj⟩ := h3
    have hjodd : Odd j := by
      rcases Nat.even_or_odd j with ⟨t, ht⟩ | h
      · exact absurd ho (Nat.not_odd_iff_even.mpr ⟨3 * t, by omega⟩)
      · exact h
    rw [show 2 * d / 3 = 2 * j by omega]
    refine pStar_triangle_pos_of_isForm (isForm_colForm hj) (colForm_refState hj) ?_
    rw [colForm_revState hj hjodd]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hc)
  · refine pStar_triangle_pos_of_isForm isForm_detForm detForm_refState ?_
    rw [detForm_revState ho]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hc)

/-- `note:threshold`, odd dimension: on the triangle with `d ≥ 3` odd, the least number of
copies `k` with `p*⁽ᵏ⁾(3,d) > 0` is `2d/3` if `3 ∣ d` and `d` otherwise. -/
theorem isLeast_pStar_triangle :
    ∀ d : ℕ, 3 ≤ d → Odd d → IsLeast {k | 0 < pStar 3 d k} (if 3 ∣ d then 2 * d / 3 else d) := by
  intro d hd ho
  refine ⟨pStar_triangle_pos hd ho, fun k hk => ?_⟩
  by_contra hlt
  exact (ne_of_gt hk) (pStar_triangle_eq_zero_of_lt (by omega) (not_le.mp hlt))

/-- The two-copy case of `note:threshold` at `d = 3`: `p*⁽²⁾(3,3) > 0`. -/
theorem pStar_three_three_two_pos : 0 < pStar 3 3 2 := by
  simpa using pStar_triangle_pos (d := 3) le_rfl (by decide)

end QuantumLoops.Count
