/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Count.Threshold

/-!
# Qubits and qutrits: instances of the copy threshold

The qubit and qutrit consequences of `note:threshold`, and the condition for zero power on any
number of copies.

* `d = 2`: with `γ = gcd(m, 2)`, `j = 2/γ`. For `m` even `γ = 2`, `j = 1` and the least number of
  copies is `(m − m/2)·1 = m/2`; for `m` odd `γ = 1`, `j = 2` is even and no number of copies works.
* `d = 3`: for `m = 3` the least number is `min(3, 2) = 2`; for `m ≥ 4` it is `3`, since either
  `3 ∤ m` and only the value `d = 3` is available, or `3 ∣ m`, `m ≥ 6` and
  `min(3, m − m/3) = 3`.
* zero power on any number of copies: for `m, d ≥ 1`, `j = d/gcd(m, d)` is even exactly when the
  exponent of `2` in `m` is smaller than in `d`. The exponent of `2` in `n` is `n.factorization 2`.

## Main results

* `QuantumLoops.Count.isLeast_pStar_qubit_of_even`, `QuantumLoops.Count.pStar_qubit_eq_zero_of_odd`
  (`note:threshold` applied to qubits).
* `QuantumLoops.Count.isLeast_pStar_qutrit_triangle`, `QuantumLoops.Count.isLeast_pStar_qutrit`
  (`note:threshold` applied to qutrits).
* `QuantumLoops.Count.even_div_gcd_iff_factorization_lt` (parity of the quotient by the greatest common divisor) and
  `QuantumLoops.Count.pStar_eq_zero_iff_factorization_lt` (with `note:threshold`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Challenge.EntangledLoops

namespace QuantumLoops.Count

/-! ## Qubits -/

/-- `note:threshold` applied to qubits, even loops: for `d = 2` and `m ≥ 2` even, the least `k` with
`p*⁽ᵏ⁾(m,2) > 0` is `m/2`. -/
theorem isLeast_pStar_qubit_of_even {m : ℕ} (hm : 2 ≤ m) (he : Even m) :
    IsLeast {k | 0 < pStar m 2 k} (m / 2) := by
  have hg : Nat.gcd m 2 = 2 := Nat.gcd_eq_right (even_iff_two_dvd.mp he)
  have h := isLeast_pStar_of_even hm even_two (by rw [hg]; decide)
  rw [hg] at h
  convert h using 1
  obtain ⟨t, rfl⟩ := he
  omega

/-- `note:threshold` applied to qubits, odd loops: for `d = 2` and `m ≥ 2` odd, `p*⁽ᵏ⁾(m,2) = 0` for every
`k`. -/
theorem pStar_qubit_eq_zero_of_odd {m : ℕ} (hm : 2 ≤ m) (ho : Odd m) (k : ℕ) :
    pStar m 2 k = 0 := by
  have hg : Nat.gcd m 2 = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right m 2) with h | h
    · exact h
    · exfalso
      have h2 := Nat.gcd_dvd_left m 2
      rw [h] at h2
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h2)
  refine (pStar_eq_zero_iff_even hm two_pos).mpr ?_ k
  rw [hg]
  decide

/-! ## Qutrits -/

/-- `note:threshold` applied to qutrits, the triangle: for `d = 3` the least `k` with `p*⁽ᵏ⁾(3,3) > 0` is
`2`. -/
theorem isLeast_pStar_qutrit_triangle : IsLeast {k | 0 < pStar 3 3 k} 2 := by
  have h := isLeast_pStar_triangle_of_threshold (d := 3) le_rfl (by decide)
  simpa using h

/-- `note:threshold` applied to qutrits, longer loops: for `d = 3` and every `m ≥ 4`, the least `k` with
`p*⁽ᵏ⁾(m,3) > 0` is `3`. -/
theorem isLeast_pStar_qutrit {m : ℕ} (hm : 4 ≤ m) : IsLeast {k | 0 < pStar m 3 k} 3 := by
  have h := isLeast_pStar_of_odd (d := 3) (by omega : 2 ≤ m) (by decide)
  convert h using 1
  by_cases h3 : 3 ∣ m
  · -- `γ = 3`, `j = 1`, and `m − m/3 ≥ 4` as `m ≥ 6`
    rw [Nat.gcd_eq_right h3]
    obtain ⟨t, rfl⟩ := h3
    rw [Nat.mul_div_cancel_left t (by norm_num)]
    simp only [show (1 : ℕ) < 3 by norm_num, ↓reduceIte, Nat.div_self (by norm_num : 0 < 3),
      mul_one]
    omega
  · -- `γ = 1`: only the value `d = 3` is available
    have hc : Nat.gcd m 3 = 1 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3)
    simp [hc]

/-! ## The parity of `j` and the exponent of `2` -/

/-- Parity of the quotient by the greatest common divisor. For `m, d ≥ 1`, with `γ = gcd(m, d)` and `j = d/γ`, `j` is
even exactly when `v₂(m) < v₂(d)`, where `v₂(n) = n.factorization 2` is the exponent of `2` in
`n`. -/
theorem even_div_gcd_iff_factorization_lt {m d : ℕ} (hm : m ≠ 0) (hd : d ≠ 0) :
    Even (d / Nat.gcd m d) ↔ m.factorization 2 < d.factorization 2 := by
  have hg0 : 0 < Nat.gcd m d := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hm)
  set g := Nat.gcd m d with hgdef
  set a := m / g with ha
  set j := d / g with hj
  have hma : m = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m d)).symm
  have hdj : d = g * j := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m d)).symm
  have hcop : Nat.Coprime a j := Nat.coprime_div_gcd_div_gcd hg0
  have ha0 : a ≠ 0 := by rintro h; rw [h, mul_zero] at hma; exact hm hma
  have hj0 : j ≠ 0 := by rintro h; rw [h, mul_zero] at hdj; exact hd hdj
  have hfm : m.factorization 2 = g.factorization 2 + a.factorization 2 := by
    rw [hma, Nat.factorization_mul hg0.ne' ha0, Finsupp.add_apply]
  have hfd : d.factorization 2 = g.factorization 2 + j.factorization 2 := by
    rw [hdj, Nat.factorization_mul hg0.ne' hj0, Finsupp.add_apply]
  rw [hfm, hfd, Nat.add_lt_add_iff_left, even_iff_two_dvd]
  constructor
  · intro h2j
    -- `a` and `j` are coprime, so `2 ∤ a`
    have h2a : ¬ 2 ∣ a := by
      intro h2a
      have h21 : 2 ∣ Nat.gcd a j := Nat.dvd_gcd h2a h2j
      rw [hcop.gcd_eq_one] at h21
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd h2a]
    exact (Nat.prime_two.dvd_iff_one_le_factorization hj0).mp h2j
  · intro hlt
    exact (Nat.prime_two.dvd_iff_one_le_factorization hj0).mpr (by omega)

/-- Zero power on any number of copies, from `note:threshold`: for `m ≥ 2` and `d ≥ 1`,
`p*⁽ᵏ⁾(m,d) = 0` for every `k` exactly when `v₂(m) < v₂(d)`. -/
theorem pStar_eq_zero_iff_factorization_lt {m d : ℕ} (hm : 2 ≤ m) (hd : 0 < d) :
    (∀ k, pStar m d k = 0) ↔ m.factorization 2 < d.factorization 2 := by
  rw [pStar_eq_zero_iff_even hm hd, even_div_gcd_iff_factorization_lt (by omega) hd.ne']

end QuantumLoops.Count
