/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Loops.Criterion
public import QuantumLoops.Count.Centre

/-!
# Copies needed on an oriented loop: the counting bound

On the loop with `m` links and `d`-level systems, put `g = gcd(m, d)` and `j = d/g`. Positive
power of an unambiguous test of `k` copies forces one of

* `d` odd and `k ≥ d`;
* `g > 1`, `j` odd and `k ≥ (m − m/g) j`.

The proof is the integer arithmetic of the counting lemma (`QuantumLoops.Count.count_centre`,
The central character degree count): two link-count vectors `n, n'` of `k` copies whose differences
`w = n − n'` are all congruent modulo `d`, with `w_i` odd. Write `c ∈ [0, d)` for the common
residue. The sum of `w` vanishes, so `d ∣ m c`, hence `j ∣ c`, and `j` is odd since `w_i` is.
If `c = 0`, then `w_i` is a nonzero multiple of `d`, `d` is odd and `k ≥ |w_i| ≥ d`. If `c > 0`,
every entry is either `≥ c` or `≤ c − d`, so `(d − c) w_ℓ⁺ + c w_ℓ⁻ ≥ c (d − c)` for each `ℓ`;
summing with `∑ w⁺ = ∑ w⁻ ≤ k` gives `d k ≥ m c (d − c)`, and with `c = j t`, `1 ≤ t ≤ g − 1`,
this is `k ≥ (m/g) j t (g − t) ≥ (m/g) j (g − 1) = (m − m/g) j`.

## Main results

* `QuantumLoops.Count.Threshold.count_threshold_bound`: the integer bound.
* `QuantumLoops.Count.exists_count_of_pStar_pos`: the two link-count vectors of a positive power.
* `QuantumLoops.Count.threshold_of_pStar_pos`: the lower bound on the number of copies.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Count

namespace Threshold

/-- The counting bound for an oriented loop. Integers `w_ℓ` (`ℓ < m`) of zero sum, all congruent
modulo `d > 0`, with `w_i` odd and positive parts summing to at most `k`, force `d` odd and
`k ≥ d`, or `g = gcd(m, d) > 1`, `j = d/g` odd and `k ≥ (m − m/g) j`. -/
theorem count_threshold_bound {m d k : ℕ} (hd : 0 < d) (w : Fin m → ℤ) (hsum : ∑ l, w l = 0)
    (hk : ∑ l, max (w l) 0 ≤ k) (hcong : ∀ l l', w l ≡ w l' [ZMOD d]) (i : Fin m)
    (hodd : Odd (w i)) :
    (Odd d ∧ d ≤ k) ∨
      (1 < Nat.gcd m d ∧ Odd (d / Nat.gcd m d) ∧
        (m - m / Nat.gcd m d) * (d / Nat.gcd m d) ≤ k) := by
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd m d := ⟨_, rfl⟩
  rw [← hgdef]
  have hg0 : 0 < g := hgdef ▸ Nat.gcd_pos_of_pos_right _ hd
  obtain ⟨r, hr⟩ : g ∣ m := hgdef ▸ Nat.gcd_dvd_left m d
  obtain ⟨j, hj⟩ : g ∣ d := hgdef ▸ Nat.gcd_dvd_right m d
  have hmr : m / g = r := by rw [hr]; exact Nat.mul_div_cancel_left r hg0
  have hdj : d / g = j := by rw [hj]; exact Nat.mul_div_cancel_left j hg0
  have hcop : Nat.Coprime r j := by
    have := Nat.coprime_div_gcd_div_gcd (m := m) (n := d) (hgdef ▸ hg0)
    rwa [← hgdef, hmr, hdj] at this
  rw [hmr, hdj]
  have hjpos : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; omega
    · exact h
  have hdZ : (d : ℤ) = g * j := by rw [hj]; push_cast; ring
  have hmZ : (m : ℤ) = g * r := by rw [hr]; push_cast; ring
  have hdZpos : (0 : ℤ) < d := by exact_mod_cast hd
  -- the common residue `c` and the quotients `a_ℓ`, `w_ℓ = c + d a_ℓ`
  obtain ⟨c, hc⟩ : ∃ c, c = w i % d := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ Int.emod_nonneg _ hdZpos.ne'
  have hcd : c < d := hc ▸ Int.emod_lt_of_pos _ hdZpos
  have hw : ∀ l, w l = c + d * (w l / d) := fun l => by
    have h1 := Int.emod_add_mul_ediv (w l) d
    have h2 : w l % d = w i % d := hcong l i
    rw [hc, ← h2]
    linarith
  -- `d ∣ m c`, hence `j ∣ c`
  have hmc : (d : ℤ) ∣ m * c := by
    refine ⟨-(∑ l, w l / d), ?_⟩
    have h1 : ∑ l, w l = ∑ l, (c + d * (w l / d)) := Finset.sum_congr rfl fun l _ => hw l
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, nsmul_eq_mul] at h1
    linear_combination hsum - h1
  have hjc : (j : ℤ) ∣ c := by
    rw [hdZ, hmZ, mul_assoc] at hmc
    have h2 : (j : ℤ) ∣ r * c := (mul_dvd_mul_iff_left (by exact_mod_cast hg0.ne')).mp hmc
    exact (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_left h2
  obtain ⟨t, ht⟩ := hjc
  have hjZ : (0 : ℤ) < j := by exact_mod_cast hjpos
  -- `j` is odd
  have hjodd : Odd j := by
    rcases Nat.even_or_odd j with he | ho
    · exfalso
      have hje : Even (j : ℤ) := (Int.even_natCast j).mpr he
      have : Even (w i) := by
        rw [hw i, ht, hdZ]
        exact (hje.mul_right t).add ((hje.mul_left (g : ℤ)).mul_right _)
      exact (Int.not_even_iff_odd.mpr hodd) this
    · exact ho
  have ht0 : 0 ≤ t := by
    by_contra h
    push Not at h
    have : (j : ℤ) * t < 0 := mul_neg_of_pos_of_neg hjZ h
    linarith
  have htg : t < g := by
    by_contra h
    push Not at h
    have : (j : ℤ) * g ≤ j * t := mul_le_mul_of_nonneg_left h hjZ.le
    linarith
  -- positive and negative parts have equal sums, at most `k`
  have hPN : ∑ l, max (w l) 0 = ∑ l, max (-w l) 0 := by
    have h1 : ∑ l, (max (w l) 0 - max (-w l) 0) = ∑ l, w l :=
      Finset.sum_congr rfl fun l _ => max_zero_sub_max_neg_zero_eq_self (w l)
    rw [Finset.sum_sub_distrib, hsum] at h1
    linarith
  rcases ht0.eq_or_lt with h0 | hpos
  · -- `c = 0`: `w_i` is an odd nonzero multiple of `d`
    left
    have hc0' : c = 0 := by rw [ht, ← h0, mul_zero]
    have hwi : w i = d * (w i / d) := by have := hw i; rwa [hc0', zero_add] at this
    have hodd_d : Odd d := by
      have : Odd ((d : ℤ) * (w i / d)) := hwi ▸ hodd
      exact (Int.odd_natCast d).mp (Int.odd_mul.mp this).1
    refine ⟨hodd_d, ?_⟩
    have ha : w i / d ≠ 0 := by
      intro h
      rw [h, mul_zero] at hwi
      rw [hwi] at hodd
      exact absurd hodd (by decide)
    have hPi : max (w i) 0 ≤ ∑ l, max (w l) 0 :=
      Finset.single_le_sum (f := fun l => max (w l) 0) (fun l _ => le_max_right _ _)
        (Finset.mem_univ i)
    have hNi : max (-w i) 0 ≤ ∑ l, max (-w l) 0 :=
      Finset.single_le_sum (f := fun l => max (-w l) 0) (fun l _ => le_max_right _ _)
        (Finset.mem_univ i)
    have hdk : (d : ℤ) ≤ k := by
      rcases lt_or_gt_of_ne ha with hn | hp
      · have h1 : (d : ℤ) ≤ -w i := by
          rw [hwi]
          have : w i / d ≤ -1 := by omega
          nlinarith
        have := le_max_left (-w i) 0
        linarith
      · have h1 : (d : ℤ) ≤ w i := by
          rw [hwi]
          have : 1 ≤ w i / d := by omega
          nlinarith
        have := le_max_left (w i) 0
        linarith
    exact_mod_cast hdk
  · -- `c > 0`: balance the positive and negative entries
    right
    have hg1 : 1 < g := by
      have : (1 : ℤ) < g := by omega
      exact_mod_cast this
    refine ⟨hg1, hjodd, ?_⟩
    have hdc : 0 < (d : ℤ) - c := by linarith
    have hcpos : 0 < c := by rw [ht]; positivity
    have hcoord : ∀ l, c * (d - c) ≤ (d - c) * max (w l) 0 + c * max (-w l) 0 := by
      intro l
      have hl := hw l
      have h1 := le_max_left (w l) 0
      have h2 := le_max_right (w l) 0
      have h3 := le_max_left (-w l) 0
      have h4 := le_max_right (-w l) 0
      rcases le_or_gt 0 (w l / d) with ha | ha
      · have : c ≤ w l := by rw [hl]; nlinarith
        have e1 : (d - c) * c ≤ (d - c) * max (w l) 0 :=
          mul_le_mul_of_nonneg_left (this.trans h1) hdc.le
        have e2 : 0 ≤ c * max (-w l) 0 := mul_nonneg hc0 h4
        linarith
      · have : w l ≤ c - d := by
          rw [hl]
          have : w l / d ≤ -1 := by omega
          nlinarith
        have e1 : c * (d - c) ≤ c * max (-w l) 0 :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
        have e2 : 0 ≤ (d - c) * max (w l) 0 := mul_nonneg hdc.le h2
        linarith
    have hsumc := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hcoord l
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hPN] at hsumc
    set P := ∑ l, max (w l) 0 with hP
    -- `d P ≥ m c (d − c)`, i.e. `g j P ≥ g j · r j t (g − t)`
    have hkey : (g : ℤ) * j * (r * j * t * (g - t)) ≤ g * j * P := by
      rw [hmZ, hdZ, ht] at hsumc
      nlinarith
    have hgj : (0 : ℤ) < g * j := by positivity
    have hP1 : (r : ℤ) * j * t * (g - t) ≤ P := le_of_mul_le_mul_left hkey hgj
    have hrj : (0 : ℤ) ≤ r * j := by positivity
    have htt : (g : ℤ) - 1 ≤ t * (g - t) := by
      have h1 : (0 : ℤ) ≤ (t - 1) * (g - 1 - t) := mul_nonneg (by linarith) (by linarith)
      linear_combination h1
    have hP2 : (r : ℤ) * j * (g - 1) ≤ P := by
      have := mul_le_mul_of_nonneg_left htt hrj
      calc (r : ℤ) * j * (g - 1) ≤ r * j * (t * (g - t)) := this
        _ = r * j * t * (g - t) := by ring
        _ ≤ P := hP1
    have hrm : r ≤ m := by rw [hr]; exact Nat.le_mul_of_pos_left r hg0
    have : (((m - r) * j : ℕ) : ℤ) ≤ k := by
      push_cast [Nat.cast_sub hrm]
      rw [hmZ]
      have e : ((g : ℤ) * r - r) * j = r * j * (g - 1) := by ring
      rw [e]
      exact hP2.trans hk
    exact_mod_cast this

end Threshold

/-- Positive power on the loop gives two link-count vectors of `k` copies whose differences are
all congruent modulo `d`, one of them odd (the central character degree count). -/
theorem exists_count_of_pStar_pos {m d k : ℕ} (hd : 0 < d) (h : 0 < pStar m d k) :
    ∃ (n n' : Fin m → ℕ) (i : Fin m), ∑ l, n l = k ∧ ∑ l, n' l = k ∧
      (∀ l l' : Fin m, ((n l : ℤ) - n' l) ≡ ((n l' : ℤ) - n' l') [ZMOD d]) ∧
      Odd ((n i : ℤ) - n' i) := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨v, hv, g, i, hvi⟩ := Loops.pStar_pos_iff_exists.mp h
  obtain ⟨ι, ι', -, -, hs, hs', -, hcong, hodd⟩ := count_centre hv hvi
  exact ⟨_, _, i, hs, hs', hcong, hodd⟩

/-- Lower bound on the number of copies (`note:threshold`): positive power
`p*⁽ᵏ⁾(m,d) > 0` forces `d` odd and `k ≥ d`, or `g = gcd(m, d) > 1`, `j = d/g` odd and
`k ≥ (m − m/g) j`. -/
theorem threshold_of_pStar_pos {m d k : ℕ} (hd : 0 < d) (h : 0 < pStar m d k) :
    (Odd d ∧ d ≤ k) ∨
      (1 < Nat.gcd m d ∧ Odd (d / Nat.gcd m d) ∧
        (m - m / Nat.gcd m d) * (d / Nat.gcd m d) ≤ k) := by
  obtain ⟨n, n', i, hs, hs', hcong, hodd⟩ := exists_count_of_pStar_pos hd h
  refine Threshold.count_threshold_bound hd (fun l => (n l : ℤ) - n' l) ?_ ?_ hcong i hodd
  · have e1 : ∑ l, (n l : ℤ) = k := by exact_mod_cast hs
    have e2 : ∑ l, (n' l : ℤ) = k := by exact_mod_cast hs'
    rw [Finset.sum_sub_distrib, e1, e2, sub_self]
  · have hle : ∀ l, max ((n l : ℤ) - n' l) 0 ≤ n l := fun l => max_le (by omega) (by omega)
    calc ∑ l, max ((n l : ℤ) - n' l) 0 ≤ ∑ l, (n l : ℤ) := Finset.sum_le_sum fun l _ => hle l
      _ = k := by rw [← hs]; push_cast; rfl

end QuantumLoops.Count
