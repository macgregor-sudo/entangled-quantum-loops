/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Count.NetworkCentre

/-!
# No unambiguous two-copy test has positive power on the mixed qutrit four-cycle

Consider the links `0 → 1`, `1 → 2`, `2 → 3` and `0 → 3` in dimension `d = 3`.
No quadratic form vanishing on the reference states
detects the reversal of any link, so every unambiguous two-copy test has power `0`.

By the counting lemma for networks (`Network.count_centre`), a form that
detects the reversal of link `i` has two monomials whose link-count vectors `c, c'` have entries
summing to `2`, with `w = c − c'` of zero net flow modulo `3` at every site and `w_i` odd. The four
site conditions read `w₀ + w₃ ≡ 0`, `w₁ − w₀ ≡ 0`, `w₂ − w₁ ≡ 0`, `−w₂ − w₃ ≡ 0`, that is
`w₀ ≡ w₁ ≡ w₂ ≡ −w₃ (mod 3)`. As `w_i = ±1` and `|w_ℓ| ≤ 2`, every entry is nonzero, and
`∑ |w_ℓ| ≤ ∑ (c_ℓ + c'_ℓ) = 4` forces `w = ±(1, 1, 1, −1)`, of nonzero sum, while `∑ w_ℓ = 0`.

## Main results

* `QuantumLoops.Count.mixedFourCycle`: the network.
* `QuantumLoops.Count.mixedFourCycle_residue`: the residue argument on link-count vectors.
* `QuantumLoops.Count.mixedFourCycle_inner_revState_eq_zero`: no form of `W⁽²⁾` detects a reversal.
* `QuantumLoops.Count.mixedFourCycle_detectionProbability_eq_zero`,
  `QuantumLoops.Count.mixedFourCycle_pStar_two`: every unambiguous two-copy test has detection
  probability `0` on every reversed state, and `p*⁽²⁾ = 0`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops QuantumLoops.Core QuantumLoops.Loops QuantumLoops.Tools

namespace QuantumLoops.Count

/-- The four-cycle with links `0 → 1`, `1 → 2`, `2 → 3`, `0 → 3`. -/
def mixedFourCycle : Network 4 4 where
  src := ![0, 1, 2, 0]
  tgt := ![1, 2, 3, 3]
  src_ne_tgt := by decide
  link_unique := by decide

/-- The residue argument for nonnegative integer link-count vectors `c, c'` on the four links with entries summing
to `2` each, whose difference `w = c − c'` has zero net flow modulo `3` at every site of
`mixedFourCycle`, have `w_i` even for every link `i`. -/
theorem mixedFourCycle_residue (c c' : Fin 4 → ℕ) (hc : ∑ l, c l = 2) (hc' : ∑ l, c' l = 2)
    (hflow : ∀ s : Fin 4,
      mixedFourCycle.siteFlow (fun l => (c l : ℤ) - c' l) s ≡ 0 [ZMOD ((3 : ℕ) : ℤ)])
    (i : Fin 4) : ¬ Odd ((c i : ℤ) - c' i) := by
  rw [Fin.sum_univ_four] at hc hc'
  have h0 := hflow 0
  have h1 := hflow 1
  have h2 := hflow 2
  have h3 := hflow 3
  simp only [Network.siteFlow, mixedFourCycle, Fin.sum_univ_four, Int.ModEq] at h0 h1 h2 h3
  simp at h0 h1 h2 h3
  rintro ⟨t, ht⟩
  fin_cases i <;> simp at ht <;> omega

/-- The orientation example: on `mixedFourCycle` with `d = 3`, no quadratic form vanishing on the
reference states detects the reversal of any link: `⟪v, ψᵢ(g)^{⊗2}⟫ = 0` for every `v ∈ W⁽²⁾`,
every link `i` and every frame `g`. -/
theorem mixedFourCycle_inner_revState_eq_zero {v : Copies 4 3 2}
    (hv : v ∈ mixedFourCycle.unambSpace 3 2) (i : Fin 4) (g : Frames 4 3) :
    ⟪v, tpow 2 (mixedFourCycle.revState i g)⟫_ℂ = 0 := by
  by_contra h
  obtain ⟨ι, ι', -, -, hs, hs', -, hflow, hodd⟩ := mixedFourCycle.count_centre hv h
  exact mixedFourCycle_residue (linkCount ι) (linkCount ι') hs hs' hflow i hodd

/-- The orientation example: on `mixedFourCycle` with `d = 3`, every unambiguous two-copy test has
detection probability `0` on every reversed state `ψᵢ(g)`. -/
theorem mixedFourCycle_detectionProbability_eq_zero {E : Op 4 3 2}
    (hE : mixedFourCycle.IsUnambiguous E) (i : Fin 4) (g : Frames 4 3) :
    detectionProbability E (mixedFourCycle.revState i g) = 0 := by
  set t := tpow 2 (mixedFourCycle.revState i g)
  have h0 : ⟪E t, t⟫_ℂ = 0 :=
    mixedFourCycle_inner_revState_eq_zero (mixedFourCycle.apply_mem_unambSpace_of_isUnambiguous hE t)
      i g
  unfold detectionProbability
  rw [← inner_conj_symm, h0]
  simp

/-- The orientation example: on `mixedFourCycle` with `d = 3`, every unambiguous two-copy test has
power `0`, so `p*⁽²⁾ = 0`. -/
theorem mixedFourCycle_pStar_two : mixedFourCycle.pStar 3 2 = 0 := by
  rw [← mixedFourCycle.power_unambProj, Network.power]
  simp [mixedFourCycle_detectionProbability_eq_zero mixedFourCycle.isUnambiguous_unambProj]

/-- The orientation example, on tests: every unambiguous two-copy test on `mixedFourCycle` with
`d = 3` has power `0`. -/
theorem mixedFourCycle_power_eq_zero {E : Op 4 3 2} (hE : mixedFourCycle.IsUnambiguous E) :
    mixedFourCycle.power E = 0 := by
  rw [Network.power]
  simp [mixedFourCycle_detectionProbability_eq_zero hE]

end QuantumLoops.Count
