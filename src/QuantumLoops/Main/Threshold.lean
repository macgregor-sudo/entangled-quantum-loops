/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Count.Threshold

/-!
# The compared theorem on the least number of copies

Assembles the compared theorem `threshold` of the statement file (`note:threshold`) from
`QuantumLoops.Count.Threshold`. The statement is on the domain `m ≥ 2`, `d ≥ 1`, every `k`, which
contains the printed domain `m ≥ 3`, `d ≥ 2`, `k ≥ 1`.

## Main results

* `QuantumLoops.Main.threshold`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Challenge.EntangledLoops

namespace QuantumLoops.Main

/-- The least number of copies on every loop (`note:threshold`). Let `g = gcd(m, d)` and
`j = d/g`. For `m ≥ 2` and `d ≥ 1`, `p*⁽ᵏ⁾(m, d) > 0` exactly when `d` is odd and `k ≥ d`, or
`g > 1`, `j` is odd and `k ≥ (m − m/g) j`; and `p*⁽ᵏ⁾(m, d) = 0` for every `k` exactly when `j` is
even. -/
theorem threshold (m d : ℕ) (hm : 2 ≤ m) (hd : 0 < d) :
    (∀ k, 0 < pStar m d k ↔ (Odd d ∧ d ≤ k) ∨ (1 < Nat.gcd m d ∧ Odd (d / Nat.gcd m d) ∧
      (m - m / Nat.gcd m d) * (d / Nat.gcd m d) ≤ k)) ∧
    ((∀ k, pStar m d k = 0) ↔ Even (d / Nat.gcd m d)) :=
  ⟨fun _ => Count.pStar_pos_iff_threshold hm hd, Count.pStar_eq_zero_iff_even hm hd⟩

end QuantumLoops.Main
