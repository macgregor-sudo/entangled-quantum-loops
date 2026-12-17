/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Count.ThresholdCount
public import QuantumLoops.Count.ThresholdForms

/-!
# Copies needed on an oriented loop

On the loop with `m` links and `d`-level systems, with the same `SU(d)` frames on all copies, put
`g = gcd(m, d)` and `j = d/g`. An unambiguous test of `k` copies has positive worst-case power
`p*⁽ᵏ⁾(m,d) > 0` exactly when `k` is at least one of the available values

* `d`, available when `d` is odd;
* `(m − m/g) j`, available when `g > 1` and `j` is odd.

So the least number of copies with positive power is the smaller available value, and no number
of copies works when neither is available, which happens exactly when `j` is even. The triangle case and
the two-copy theorem `thm:two` are recovered below as corollaries.

The lower bound follows from the central character degree count and integer arithmetic
(`QuantumLoops.Count.threshold_of_pStar_pos`). Positive power at or above the thresholds follows from `QuantumLoops.Count.pStar_pos_of_odd`, `QuantumLoops.Count.pStar_pos_of_gcd` and
`QuantumLoops.Count.pStar_pos_of_le` (the form criterion following from `lem:tests` (b) with explicit
determinant forms).

## Main results

* `QuantumLoops.Count.pStar_pos_iff_threshold`: the characterization of positive power.
* `QuantumLoops.Count.isLeast_pStar_of_odd`, `QuantumLoops.Count.isLeast_pStar_of_even`: the least
  number of copies.
* `QuantumLoops.Count.pStar_eq_zero_iff_even`: no number of copies works iff `j` is even.
* `QuantumLoops.Count.isLeast_pStar_triangle_of_threshold`,
  `QuantumLoops.Count.pStar_triangle_eq_zero_of_threshold`,
  `QuantumLoops.Count.pStar_two_pos_iff_of_threshold`: the triangle and two copies.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Count

/-- Copies needed on an oriented loop (`note:threshold`): for `m ≥ 2`
links and `d ≥ 1`, with `g = gcd(m, d)` and `j = d/g`, `p*⁽ᵏ⁾(m,d) > 0` iff `d` is odd and
`k ≥ d`, or `g > 1`, `j` is odd and `k ≥ (m − m/g) j`. -/
theorem pStar_pos_iff_threshold {m d k : ℕ} (hm : 2 ≤ m) (hd : 0 < d) :
    0 < pStar m d k ↔
      (Odd d ∧ d ≤ k) ∨
        (1 < Nat.gcd m d ∧ Odd (d / Nat.gcd m d) ∧
          (m - m / Nat.gcd m d) * (d / Nat.gcd m d) ≤ k) := by
  constructor
  · exact threshold_of_pStar_pos hd
  · rintro (⟨ho, hk⟩ | ⟨hg, hj, hk⟩)
    · exact pStar_pos_of_le (by omega) hd (pStar_pos_of_odd hm ho) hk
    · exact pStar_pos_of_le (by omega) hd (pStar_pos_of_gcd (by omega) hg hj) hk

/-- Least number of copies, odd dimension: for `m ≥ 2` and `d` odd, the least `k` with
`p*⁽ᵏ⁾(m,d) > 0` is `min(d, (m − m/g) j)` if `g = gcd(m, d) > 1` and `d` otherwise. -/
theorem isLeast_pStar_of_odd {m d : ℕ} (hm : 2 ≤ m) (hd : Odd d) :
    IsLeast {k | 0 < pStar m d k}
      (if 1 < Nat.gcd m d then min d ((m - m / Nat.gcd m d) * (d / Nat.gcd m d)) else d) := by
  have hd0 : 0 < d := hd.pos
  have hj : Odd (d / Nat.gcd m d) :=
    Odd.of_dvd_nat hd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m d))
  split_ifs with hg
  · refine ⟨?_, fun k hk => ?_⟩
    · show 0 < pStar m d _
      rcases min_choice d ((m - m / Nat.gcd m d) * (d / Nat.gcd m d)) with h | h
      · rw [h]; exact (pStar_pos_iff_threshold hm hd0).mpr (Or.inl ⟨hd, le_rfl⟩)
      · rw [h]; exact (pStar_pos_iff_threshold hm hd0).mpr (Or.inr ⟨hg, hj, le_rfl⟩)
    · rcases (pStar_pos_iff_threshold hm hd0).mp hk with ⟨-, h⟩ | ⟨-, -, h⟩
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans h
  · refine ⟨(pStar_pos_iff_threshold hm hd0).mpr (Or.inl ⟨hd, le_rfl⟩), fun k hk => ?_⟩
    rcases (pStar_pos_iff_threshold hm hd0).mp hk with ⟨-, h⟩ | ⟨h, -, -⟩
    · exact h
    · exact absurd h hg

/-- Least number of copies, even dimension: for `m ≥ 2`, `d` even and `j = d/g` odd, the least
`k` with `p*⁽ᵏ⁾(m,d) > 0` is `(m − m/g) j`. -/
theorem isLeast_pStar_of_even {m d : ℕ} (hm : 2 ≤ m) (hd : Even d)
    (hj : Odd (d / Nat.gcd m d)) :
    IsLeast {k | 0 < pStar m d k} ((m - m / Nat.gcd m d) * (d / Nat.gcd m d)) := by
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hj
    · exact h
  have hg : 1 < Nat.gcd m d := by
    have h0 : Nat.gcd m d ≠ 0 := (Nat.gcd_pos_of_pos_right _ hd0).ne'
    by_contra h1
    have h1 : Nat.gcd m d = 1 := by omega
    rw [h1, Nat.div_one] at hj
    exact (Nat.not_odd_iff_even.mpr hd) hj
  refine ⟨(pStar_pos_iff_threshold hm hd0).mpr (Or.inr ⟨hg, hj, le_rfl⟩), fun k hk => ?_⟩
  rcases (pStar_pos_iff_threshold hm hd0).mp hk with ⟨h, -⟩ | ⟨-, -, h⟩
  · exact absurd h (Nat.not_odd_iff_even.mpr hd)
  · exact h

/-- No number of copies works exactly when `j = d/g` is even (then `d` is even too): for `m ≥ 2`
and `d ≥ 1`, `p*⁽ᵏ⁾(m,d) = 0` for every `k` iff `d/gcd(m, d)` is even. -/
theorem pStar_eq_zero_iff_even {m d : ℕ} (hm : 2 ≤ m) (hd : 0 < d) :
    (∀ k, pStar m d k = 0) ↔ Even (d / Nat.gcd m d) := by
  constructor
  · intro h
    by_contra hj
    rw [Nat.not_even_iff_odd] at hj
    rcases Nat.even_or_odd d with he | ho
    · exact (isLeast_pStar_of_even hm he hj).1.ne' (h _)
    · exact (pStar_pos_of_odd hm ho).ne' (h _)
  · intro hj k
    by_contra hne
    have hpos := lt_of_le_of_ne Core.pStar_nonneg (Ne.symm hne)
    rcases (pStar_pos_iff_threshold hm hd).mp hpos with ⟨ho, -⟩ | ⟨-, ho, -⟩
    · exact (Nat.not_even_iff_odd.mpr
        (Odd.of_dvd_nat ho (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m d)))) hj
    · exact (Nat.not_even_iff_odd.mpr ho) hj

/-- The triangle in odd dimensions, from `note:threshold`.
For `d ≥ 3` odd the least `k` with `p*⁽ᵏ⁾(3,d) > 0` is `2d/3` if `3 ∣ d` and `d` otherwise. -/
theorem isLeast_pStar_triangle_of_threshold {d : ℕ} (hd : 3 ≤ d) (ho : Odd d) :
    IsLeast {k | 0 < pStar 3 d k} (if 3 ∣ d then 2 * d / 3 else d) := by
  have h := isLeast_pStar_of_odd (m := 3) (by norm_num) ho
  by_cases h3 : 3 ∣ d
  · rw [Nat.gcd_eq_left h3] at h
    simp only [show (1 : ℕ) < 3 by norm_num, ↓reduceIte] at h
    simp only [h3, ↓reduceIte]
    convert h using 1
    obtain ⟨t, rfl⟩ := h3
    rw [Nat.mul_div_cancel_left t (by norm_num)]
    omega
  · have hc : Nat.gcd 3 d = 1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3
    rw [hc] at h
    simp only [lt_self_iff_false, ↓reduceIte] at h
    simpa only [h3, ↓reduceIte] using h

/-- The triangle in even dimensions, from `note:threshold`.
`p*⁽ᵏ⁾(3,d) = 0` for `d ≥ 2` even and every `k`. -/
theorem pStar_triangle_eq_zero_of_threshold {d : ℕ} (hd : 2 ≤ d) (he : Even d) (k : ℕ) :
    pStar 3 d k = 0 := by
  refine (pStar_eq_zero_iff_even (m := 3) (by norm_num) (by omega)).mpr ?_ k
  by_cases h3 : 3 ∣ d
  · rw [Nat.gcd_eq_left h3]
    obtain ⟨t, rfl⟩ := h3
    rw [Nat.mul_div_cancel_left t (by norm_num)]
    exact (Nat.even_mul.mp he).resolve_left (by decide)
  · rw [(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3, Nat.div_one]
    exact he

/-- Two copies (`thm:two`), from the loop statement: for `m ≥ 3` and `d ≥ 2`,
`p*⁽²⁾(m,d) > 0` iff `(m, d)` is `(3, 3)` or `(4, 2)`. -/
theorem pStar_two_pos_iff_of_threshold {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) :
    0 < pStar m d 2 ↔ (m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2) := by
  rw [pStar_pos_iff_threshold (by omega) (by omega)]
  constructor
  · rintro (⟨ho, hk⟩ | ⟨hg, hj, hk⟩)
    · exact absurd (show d = 2 by omega ▸ ho) (by decide)
    · obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd m d := ⟨_, rfl⟩
      rw [← hgdef] at hg hj hk
      have hg0 : 0 < g := by omega
      obtain ⟨r, hr⟩ : g ∣ m := hgdef ▸ Nat.gcd_dvd_left m d
      obtain ⟨j, hjd⟩ : g ∣ d := hgdef ▸ Nat.gcd_dvd_right m d
      rw [hr, hjd, Nat.mul_div_cancel_left r hg0, Nat.mul_div_cancel_left j hg0] at hk
      rw [hjd, Nat.mul_div_cancel_left j hg0] at hj
      have hj0 : 0 < j := hj.pos
      have hr0 : 0 < r := by
        rcases Nat.eq_zero_or_pos r with h | h
        · subst h; omega
        · exact h
      have e : (g * r - r) * j = r * (g - 1) * j := by
        rw [Nat.mul_sub_one, mul_comm g r]
      rw [e] at hk
      have hg1 : 0 < g - 1 := by omega
      have hrb : r ≤ 2 := le_trans (Nat.le_mul_of_pos_right r (Nat.mul_pos hg1 hj0))
        (by rw [← mul_assoc]; exact hk)
      have hgb : g - 1 ≤ 2 := le_trans (Nat.le_mul_of_pos_left (g - 1) (Nat.mul_pos hr0 hj0))
        (by rw [mul_assoc, mul_comm j, ← mul_assoc]; exact hk)
      have hjb : j ≤ 2 := le_trans (Nat.le_mul_of_pos_left j (Nat.mul_pos hr0 hg1)) hk
      have hgb' : g ≤ 3 := by omega
      clear hgdef
      subst hr hjd
      interval_cases r <;> interval_cases g <;> interval_cases j <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · right; norm_num
    · right; norm_num

end QuantumLoops.Count
