/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Count.Centre
public import QuantumLoops.Loops.Criterion
public import QuantumLoops.Tools.Extend
public import QuantumLoops.Count.TriangleK
public import QuantumLoops.Square.Forms

/-!
# Two copies: only the triangle and the square (Theorem `thm:two`)

For `m ≥ 3` and `d ≥ 2` an unambiguous two-copy test has positive power only for
`(m, d) = (3, 3)` and `(4, 2)`. This file proves the exclusion direction and its strengthening used
by the holonomy proposition (`prop:wilson`): away from the two loops every unambiguous
two-copy test annihilates every state `(V₁, …, V_m)/√(md)` with `V_ℓ ∈ SU(d)`, whatever the
holonomy `V₁ ⋯ V_m`. It also records `p*⁽¹⁾ = 0` (`thm:two`) and the equivalence of
`thm:two`.

## Mathematics

A coordinate `ι` of `H ⊗ H` lies in blocks `a = (ι 0).1` and `b = (ι 1).1`; its link-count vector is
`δ_a + δ_b`. If two such coordinates `(a, b)` and `(a', b')` of a vector of `W⁽²⁾` have the same
central character (all entries of `w = δ_a + δ_b - δ_{a'} - δ_{b'}` congruent modulo `d`) and
different link counts, then away from the two loops both are single-block, `a = b` and `a' = b'`
(`eq_of_two_congr`): if every entry of `w` is nonzero then `m ≤ 4` and a finite check leaves only
`(3, 3)` and `(4, 2)`; otherwise all entries are multiples of `d`, so `d = 2` and `w = 2δ_a - 2δ_{a'}`.

Hence, within one central character, either every monomial misses some link `ℓ`, and the form does
not see block `ℓ`, which can be replaced to close the loop
(`inner_tpow_loopState_eq_zero_of_avoid`); or every monomial is quadratic in a single block, and
then each single-block part is constant on `SU(d)` because its variation is a bounded additive
function on `SU(d)` (`inner_tpow_loopState_eq_zero_of_diag`).

## Main results

* `QuantumLoops.Count.eq_of_two_congr`: the counting step of `thm:two`.
* `QuantumLoops.Count.inner_tpow_loopState_eq_zero`: every vector of `W⁽²⁾` is orthogonal to every
  `x ⊗ x` with `x` a state with special unitary links, away from the two loops.
* `QuantumLoops.Count.detectionProbability_revState_eq_zero`, `pStar_two_eq_zero`: the exclusion
  direction of `thm:two`.
* `QuantumLoops.Count.apply_tpow_loopState_eq_zero`: `prop:wilson`.
* `QuantumLoops.Count.pStar_one_eq_zero`: `thm:two`.
* `QuantumLoops.Count.pStar_two_pos_iff`: `thm:two`.

## References

For a single block the proof of `thm:forms` uses Haar averaging. Here the variations define
a bounded homomorphism from a group to `(ℂ, +)`, which must be zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Count

open Challenge.EntangledLoops QuantumLoops.Tools QuantumLoops.Core QuantumLoops.Loops

variable {m d : ℕ}

/-! ## The counting step -/

/-- The difference `w = δ_a + δ_b - δ_{a'} - δ_{b'}` of the link-count vectors of two coordinates of
`H ⊗ H` lying in blocks `a, b` and `a', b'`, at link `l`. -/
def pairDiff (a b a' b' l : Fin m) : ℤ :=
  (if a = l then 1 else 0) + (if b = l then 1 else 0) - (if a' = l then 1 else 0) -
    (if b' = l then 1 else 0)

/-- On two copies the link count at `l` counts the blocks among `(ι 0).1`, `(ι 1).1` equal to `l`. -/
theorem linkCount_two (ι : Fin 2 → Idx m d) (l : Fin m) :
    (linkCount ι l : ℤ) = (if (ι 0).1 = l then 1 else 0) + (if (ι 1).1 = l then 1 else 0) := by
  unfold linkCount
  rw [Finset.card_filter, Fin.sum_univ_two]
  push_cast
  rfl

/-- The difference of two link-count vectors on two copies is `pairDiff`. -/
theorem linkCount_sub_linkCount (ι ι' : Fin 2 → Idx m d) (l : Fin m) :
    (linkCount ι l : ℤ) - linkCount ι' l = pairDiff (ι 0).1 (ι 1).1 (ι' 0).1 (ι' 1).1 l := by
  rw [linkCount_two, linkCount_two, pairDiff]
  ring

/-- Exchanging the two monomials negates the link-count difference. -/
theorem pairDiff_swap (a b a' b' l : Fin m) : pairDiff a' b' a b l = - pairDiff a b a' b' l := by
  unfold pairDiff; ring

/-- Each entry of the link-count difference lies in `[-2, 2]`. -/
theorem pairDiff_bound (a b a' b' l : Fin m) : -2 ≤ pairDiff a b a' b' l ∧ pairDiff a b a' b' l ≤ 2 := by
  unfold pairDiff; split_ifs <;> omega

/-- An entry `2` forces both indices of the first monomial onto that link and neither of the
second. -/
theorem pairDiff_eq_two {a b a' b' l : Fin m} (h : pairDiff a b a' b' l = 2) :
    a = l ∧ b = l ∧ a' ≠ l ∧ b' ≠ l := by
  unfold pairDiff at h; split_ifs at h <;> omega

/-- If every entry of `w` is even and one entry is `2`, both coordinates are single-block. -/
theorem eq_of_pairDiff_even {a b a' b' : Fin m} (hev : ∀ l, (2 : ℤ) ∣ pairDiff a b a' b' l)
    {l₁ : Fin m} (h₁ : pairDiff a b a' b' l₁ = 2) : a = b ∧ a' = b' := by
  obtain ⟨ha, hb, ha', -⟩ := pairDiff_eq_two h₁
  refine ⟨ha.trans hb.symm, ?_⟩
  have := hev a'
  unfold pairDiff at this
  split_ifs at this <;> omega

/-- The counting step of `thm:two`. Let `m ≥ 3`, `d ≥ 2` and `(m, d) ≠ (3, 3), (4, 2)`. If two
coordinates of `H ⊗ H`, in blocks `a, b` and `a', b'`, have different link-count vectors whose
difference `w` has all entries congruent modulo `d` (the same central character), then both are
single-block: `a = b` and `a' = b'`. -/
theorem eq_of_two_congr (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hmd : ¬((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2))) {a b a' b' : Fin m}
    (hcong : ∀ l l', pairDiff a b a' b' l ≡ pairDiff a b a' b' l' [ZMOD d])
    (hne : ∃ l, pairDiff a b a' b' l ≠ 0) : a = b ∧ a' = b' := by
  by_cases hall : ∀ l, pairDiff a b a' b' l ≠ 0
  · -- Every entry of `w` is nonzero: every link is among `a, b, a', b'`, so `m ≤ 4`.
    exfalso
    have hsub : (Finset.univ : Finset (Fin m)) ⊆ {a, b, a', b'} := by
      intro l _
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      apply hall l
      unfold pairDiff
      simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2]
    have hm4 : m ≤ 4 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact h1.trans Finset.card_le_four
    have hdvd : ∀ (c : ℕ) (l l' : Fin m), pairDiff a b a' b' l - pairDiff a b a' b' l' = (c : ℤ) →
        d ∣ c := by
      intro c l l' h
      have := (hcong l' l).dvd
      rw [h] at this
      exact_mod_cast this
    interval_cases m
    · -- `m = 3`: `w` is `(1, 1, -2)` up to sign and order, so `d ∣ 3`.
      have key : ∀ a b a' b' : Fin 3, (∀ l, pairDiff a b a' b' l ≠ 0) →
          ∃ l l', pairDiff a b a' b' l - pairDiff a b a' b' l' = ((3 : ℕ) : ℤ) := by decide
      obtain ⟨l, l', h⟩ := key a b a' b' hall
      have h3 := hdvd 3 l l' h
      have := Nat.le_of_dvd (by norm_num) h3
      interval_cases d <;> simp_all
    · -- `m = 4`: `w` is `(1, 1, -1, -1)` up to order, so `d ∣ 2`.
      have key : ∀ a b a' b' : Fin 4, (∀ l, pairDiff a b a' b' l ≠ 0) →
          ∃ l l', pairDiff a b a' b' l - pairDiff a b a' b' l' = ((2 : ℕ) : ℤ) := by decide
      obtain ⟨l, l', h⟩ := key a b a' b' hall
      have h2 := hdvd 2 l l' h
      have := Nat.le_of_dvd (by norm_num) h2
      interval_cases d
      simp_all
  · -- Some entry of `w` vanishes: all entries are multiples of `d`, so `d = 2` and `w = ±2(δ_a - δ_{a'})`.
    push Not at hall
    obtain ⟨l₀, hl₀⟩ := hall
    have hdv : ∀ l, (d : ℤ) ∣ pairDiff a b a' b' l := by
      intro l
      have := (hcong l₀ l).dvd
      rwa [hl₀, sub_zero] at this
    obtain ⟨l₁, hl₁⟩ := hne
    have hd2 : d = 2 := by
      by_contra hd2
      apply hl₁
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hdv l₁)
      have := pairDiff_bound a b a' b' l₁
      simp only [Int.natAbs_natCast]
      omega
    subst hd2
    have hb := pairDiff_bound a b a' b' l₁
    have h2 := hdv l₁
    have : pairDiff a b a' b' l₁ = 2 ∨ pairDiff a b a' b' l₁ = -2 := by push_cast at h2; omega
    rcases this with h | h
    · exact eq_of_pairDiff_even (fun l => by exact_mod_cast hdv l) h
    · have hev' : ∀ l, (2 : ℤ) ∣ pairDiff a' b' a b l := fun l => by
        rw [pairDiff_swap]; exact (dvd_neg).2 (by exact_mod_cast hdv l)
      have := eq_of_pairDiff_even hev' (l₁ := l₁) (by rw [pairDiff_swap, h]; norm_num)
      exact ⟨this.2, this.1⟩

/-- Two coordinates of `H ⊗ H` with the same link-count vector are single-block together. -/
theorem eq_of_linkCount_eq {ι ι' : Fin 2 → Idx m d} (h : linkCount ι = linkCount ι')
    (h' : (ι' 0).1 = (ι' 1).1) : (ι 0).1 = (ι 1).1 := by
  have e := congrArg (fun n : Fin m → ℕ => (n (ι 0).1 : ℤ)) h
  simp only [linkCount_two, h'] at e
  split_ifs at e <;> simp_all

/-! ## Forms in coordinates -/

/-- `⟪u, y⟫ = ∑_ι conj(u_ι) y_ι`. -/
theorem inner_eq_sum {ι : Type*} [Fintype ι] (u y : EuclideanSpace ℂ ι) :
    ⟪u, y⟫_ℂ = ∑ i, star (u i) * y i := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

/-- A form `x ↦ ⟪u, x^{⊗k}⟫` sees only the coordinates of `x` used by the support of `u`. -/
theorem inner_tpow_congr {k : ℕ} {u : Copies m d k} {x y : Space m d}
    (h : ∀ ι, u ι ≠ 0 → ∀ j, x (ι j) = y (ι j)) : ⟪u, tpow k x⟫_ℂ = ⟪u, tpow k y⟫_ℂ := by
  rw [inner_eq_sum, inner_eq_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  by_cases hu : u ι = 0
  · simp [hu]
  · simp only [tpow, PiLp.toLp_apply]
    rw [Finset.prod_congr rfl fun j _ => h ι hu j]

/-- In a group, any loop can be closed by replacing one entry: for `X : Fin m → G` and a link `ℓ`
some `a` makes `X` with `a` at `ℓ` multiply to `1` (in the order `0, 1, …, m-1`). -/
theorem exists_update_prod_eq_one {G : Type*} [Group G] (X : Fin m → G) (ℓ : Fin m) :
    ∃ a : G, (List.ofFn (Function.update X ℓ a)).prod = 1 := by
  have hset : ∀ a : G, List.ofFn (Function.update X ℓ a) = (List.ofFn X).set ℓ a := by
    intro a
    apply List.ext_getElem <;> simp [Function.update_apply, List.getElem_set, eq_comm, Fin.ext_iff]
  refine ⟨((List.ofFn X).take ℓ).prod⁻¹ * ((List.ofFn X).drop (ℓ + 1)).prod⁻¹, ?_⟩
  rw [hset, List.prod_set]
  simp only [List.length_ofFn, Fin.is_lt, ↓reduceIte]
  group

/-- Case of a form missing a link: if `u` is orthogonal to every `ψ₀(g)^{⊗k}` and no coordinate in
the support of `u` uses block `ℓ`, then `u` is orthogonal to `x^{⊗k}` for every state `x` with
special unitary links. The block `ℓ` is replaced so that the links multiply to `I`. -/
theorem inner_tpow_loopState_eq_zero_of_avoid {k : ℕ} {u : Copies m d k}
    (hu : ∀ g : Frames m d, ⟪u, tpow k (refState g)⟫_ℂ = 0) (ℓ : Fin m)
    (havoid : ∀ ι, u ι ≠ 0 → ∀ j, (ι j).1 ≠ ℓ)
    (V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ) :
    ⟪u, tpow k (loopState V)⟫_ℂ = 0 := by
  let X : Fin m → Matrix.SpecialLinearGroup (Fin d) ℂ := fun l =>
    ⟨V l, (Matrix.mem_specialUnitaryGroup_iff.mp (V l).2).2⟩
  obtain ⟨a, ha⟩ := exists_update_prod_eq_one X ℓ
  have h0 := Extend.inner_tpow_eq_zero_of_prod u hu ((Real.sqrt (m * d) : ℂ)⁻¹)
    (Function.update X ℓ a) ha
  rw [← h0]
  refine inner_tpow_congr fun ι hι j => ?_
  have hX : Function.update X ℓ a (ι j).1 = X (ι j).1 := Function.update_of_ne (havoid ι hι j) a X
  simp only [loopState, ofBlocks, PiLp.smul_apply, smul_eq_mul, hX]
  rfl

/-- Rotating a loop of at least three links twice moves every link. -/
theorem finRotate_finRotate_ne (hm : 3 ≤ m) (j : Fin m) : finRotate m (finRotate m j) ≠ j := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  rw [finRotate_apply, finRotate_apply, add_assoc]
  intro h
  have h2 : (1 + 1 : Fin (n + 3)) = 0 := by simpa using h
  have := congrArg Fin.val h2
  rw [Fin.val_add] at this
  simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3), Nat.mod_eq_of_lt (by omega : 2 < n + 3)] at this

/-- The single-block part, in block `b`, of the form `x ↦ ⟪u, x ⊗ x⟫` evaluated at the state
whose block `b` is `M` (scaled by `c = (md)^{-1/2}`). -/
def blockPart (u : Copies m d 2) (b : Fin m) (M : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ∑ ι : Fin 2 → Idx m d, if (ι 0).1 = b then
    star (u ι) * (((Real.sqrt (m * d) : ℂ)⁻¹ * M (ι 0).2.1 (ι 0).2.2) *
      ((Real.sqrt (m * d) : ℂ)⁻¹ * M (ι 1).2.1 (ι 1).2.2)) else 0

/-- A form whose monomials are each quadratic in a single block is the sum of its single-block
parts. -/
theorem inner_tpow_eq_sum_blockPart {u : Copies m d 2} (hdiag : ∀ ι, u ι ≠ 0 → (ι 0).1 = (ι 1).1)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    ⟪u, tpow 2 (((Real.sqrt (m * d) : ℂ)⁻¹) • ofBlocks B)⟫_ℂ = ∑ b, blockPart u b (B b) := by
  rw [inner_eq_sum]
  unfold blockPart
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true, tpow, PiLp.toLp_apply, Fin.prod_univ_two, ofBlocks,
    PiLp.smul_apply, smul_eq_mul]
  by_cases hu : u ι = 0
  · simp [hu]
  · rw [hdiag ι hu]

/-- On `SU(d)` the single-block parts are bounded. -/
theorem exists_bound_blockPart (u : Copies m d 2) (b : Fin m) :
    ∃ C : ℝ, ∀ P : Matrix.specialUnitaryGroup (Fin d) ℂ,
      ‖blockPart u b (P : Matrix (Fin d) (Fin d) ℂ)‖ ≤ C := by
  set c : ℂ := (Real.sqrt (m * d) : ℂ)⁻¹
  refine ⟨∑ ι : Fin 2 → Idx m d, ‖u ι‖ * (‖c‖ * ‖c‖), fun P => ?_⟩
  have hP : (P : Matrix (Fin d) (Fin d) ℂ) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp P.2).1
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ι _ => ?_)
  split_ifs
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star]
    have h1 := entry_norm_bound_of_unitary hP (ι 0).2.1 (ι 0).2.2
    have h2 := entry_norm_bound_of_unitary hP (ι 1).2.1 (ι 1).2.2
    gcongr
    · calc ‖c‖ * ‖(P : Matrix (Fin d) (Fin d) ℂ) (ι 0).2.1 (ι 0).2.2‖ ≤ ‖c‖ * 1 := by gcongr
        _ = ‖c‖ := mul_one _
    · calc ‖c‖ * ‖(P : Matrix (Fin d) (Fin d) ℂ) (ι 1).2.1 (ι 1).2.2‖ ≤ ‖c‖ * 1 := by gcongr
        _ = ‖c‖ := mul_one _
  · rw [norm_zero]; positivity

/-- A bounded function on a monoid with values in `ℂ` that is additive, `φ(PQ) = φ(P) + φ(Q)`, is
zero: `φ(Pⁿ) = n φ(P)`. -/
theorem eq_zero_of_add_of_bounded {G : Type*} [Monoid G] {φ : G → ℂ}
    (hadd : ∀ P Q, φ (P * Q) = φ P + φ Q) {C : ℝ} (hC : ∀ P, ‖φ P‖ ≤ C) (P : G) : φ P = 0 := by
  have hpow : ∀ n : ℕ, φ (P ^ n) = n * φ P := by
    intro n
    induction n with
    | zero =>
      have := hadd 1 1
      simp only [mul_one] at this
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linear_combination -this
    | succ n ih => rw [pow_succ, hadd, ih]; push_cast; ring
  by_contra hne
  have hpos : 0 < ‖φ P‖ := norm_pos_iff.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ‖φ P‖)
  have := hC (P ^ n)
  rw [hpow, norm_mul, Complex.norm_natCast] at this
  rw [div_lt_iff₀ hpos] at hn
  linarith

/-- Case of single-block monomials (`prop:wilson`, second case; the argument of
`thm:forms`, the case of one link used twice): if `u` is orthogonal to every `ψ₀(g)^{⊗2}` and every coordinate in
its support lies twice in one block, then `u` is orthogonal to `x ⊗ x` for every state `x` with
special unitary links. The variation `P ↦ blockPart u b P − blockPart u b I` is additive on `SU(d)`
(three frames around link `b`) and bounded, hence zero. -/
theorem inner_tpow_loopState_eq_zero_of_diag (hm : 3 ≤ m) {u : Copies m d 2}
    (hu : ∀ g : Frames m d, ⟪u, tpow 2 (refState g)⟫_ℂ = 0)
    (hdiag : ∀ ι, u ι ≠ 0 → (ι 0).1 = (ι 1).1)
    (V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ) :
    ⟪u, tpow 2 (loopState V)⟫_ℂ = 0 := by
  -- `φ b P`: the variation of the single-block part in block `b`.
  set φ : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ → ℂ := fun b P =>
    blockPart u b (P : Matrix (Fin d) (Fin d) ℂ) - blockPart u b (1 : Matrix.specialUnitaryGroup (Fin d) ℂ) with hφ
  have hφ1 : ∀ b, φ b 1 = 0 := fun b => sub_self _
  -- Every frame: `∑_b φ_b(link g b) = 0`.
  have hframe : ∀ g : Frames m d, ∑ b, blockPart u b (link g b) = 0 := by
    intro g
    rw [← inner_tpow_eq_sum_blockPart hdiag]
    exact hu g
  have hone : ∑ b, blockPart u b ((1 : Matrix.specialUnitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) = 0 := by
    have := hframe 1
    simpa [link] using this
  have hvar : ∀ g : Frames m d, ∑ b, φ b (g b * star (g (finRotate m b))) = 0 := by
    intro g
    simp only [hφ, Finset.sum_sub_distrib, hone, sub_zero]
    exact hframe g
  have hrot_ne : ∀ j : Fin m, finRotate m j ≠ j := finRotate_apply_ne_self (by omega)
  -- Three frames around link `j₁ = j + 1`.
  have hthree : ∀ (j : Fin m) (W Z : Matrix.specialUnitaryGroup (Fin d) ℂ),
      φ j (star W) + φ (finRotate m j) (W * star Z) + φ (finRotate m (finRotate m j)) Z = 0 := by
    intro j W Z
    set j₁ := finRotate m j
    set j₂ := finRotate m j₁
    have h01 : j ≠ j₁ := (hrot_ne j).symm
    have h12 : j₁ ≠ j₂ := (hrot_ne j₁).symm
    have h02 : j ≠ j₂ := (finRotate_finRotate_ne hm j).symm
    let g : Frames m d := Function.update (Function.update 1 j₁ W) j₂ Z
    have hg : ∀ x, g x = if x = j₂ then Z else if x = j₁ then W else 1 := by
      intro x; simp only [g, Function.update_apply, Pi.one_apply]
    have hpt : ∀ b, φ b (g b * star (g (finRotate m b))) =
        (if b = j then φ j (star W) else 0) + (if b = j₁ then φ j₁ (W * star Z) else 0) +
          (if b = j₂ then φ j₂ Z else 0) := by
      intro b
      have inj := (finRotate m).injective
      by_cases hb0 : b = j
      · rw [hb0]
        have e : finRotate m j = j₁ := rfl
        rw [e, hg, hg]
        simp [h01, h02, h12]
      by_cases hb1 : b = j₁
      · rw [hb1]
        have e : finRotate m j₁ = j₂ := rfl
        rw [e, hg, hg]
        simp [h12, h01.symm]
      by_cases hb2 : b = j₂
      · rw [hb2]
        have e1 : finRotate m j₂ ≠ j₂ := hrot_ne j₂
        have e2 : finRotate m j₂ ≠ j₁ := fun h => h02 (inj h).symm
        rw [hg, hg]
        simp only [e1, e2, ite_false]
        simp [h02.symm, h12.symm]
      · have e1 : finRotate m b ≠ j₂ := fun h => hb1 (inj h)
        have e2 : finRotate m b ≠ j₁ := fun h => hb0 (inj h)
        rw [hg, hg]
        simp only [e1, e2, hb1, hb2, ite_false]
        simp [hb0, hφ1]
    have := hvar g
    rw [Finset.sum_congr rfl fun b _ => hpt b] at this
    simpa [Finset.sum_add_distrib] using this
  -- Additivity of `φ` at every link.
  have hadd : ∀ b (P Q : Matrix.specialUnitaryGroup (Fin d) ℂ), φ b (P * Q) = φ b P + φ b Q := by
    intro b P Q
    obtain ⟨j, rfl⟩ : ∃ j, finRotate m j = b := ⟨_, (finRotate m).apply_symm_apply b⟩
    have e1 := hthree j P (star Q)
    have e2 := hthree j P 1
    have e3 := hthree j 1 (star Q)
    simp only [star_star, star_one, mul_one, one_mul, hφ1] at e1 e2 e3
    linear_combination e1 - e2 - e3
  have hzero : ∀ b (P : Matrix.specialUnitaryGroup (Fin d) ℂ), φ b P = 0 := by
    intro b P
    obtain ⟨C, hC⟩ := exists_bound_blockPart u b
    refine eq_zero_of_add_of_bounded (hadd b) (C := C + C) (fun Q => ?_) P
    calc ‖φ b Q‖ ≤ ‖blockPart u b (Q : Matrix (Fin d) (Fin d) ℂ)‖ +
          ‖blockPart u b ((1 : Matrix.specialUnitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hC Q) (hC 1)
  -- Conclusion: the form at `x` is its value at the reference state `ψ₀(1)`.
  have hx : loopState V = ((Real.sqrt (m * d) : ℂ)⁻¹) •
      ofBlocks (fun l => (V l : Matrix (Fin d) (Fin d) ℂ)) := rfl
  rw [hx, inner_tpow_eq_sum_blockPart hdiag]
  have : ∀ b, blockPart u b (V b : Matrix (Fin d) (Fin d) ℂ) =
      blockPart u b ((1 : Matrix.specialUnitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) := fun b => sub_eq_zero.mp (hzero b (V b))
  rw [Finset.sum_congr rfl fun b _ => this b, hone]

/-! ## Central characters on two copies -/

/-- Two coordinates of `H ⊗ H` with the same central character and different link-count vectors
are both single-block, away from the two loops (`eq_of_two_congr` in coordinates). -/
theorem eq_of_linkKey_eq (hm : 3 ≤ m) (hd : 2 ≤ d) (hmd : ¬((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2)))
    {ι ι' : Fin 2 → Idx m d} (hkey : linkKey d (linkCount ι) = linkKey d (linkCount ι'))
    (hne : linkCount ι ≠ linkCount ι') : (ι 0).1 = (ι 1).1 ∧ (ι' 0).1 = (ι' 1).1 := by
  have hcong := (linkKey_eq_iff _ _).mp hkey
  simp only [linkCount_sub_linkCount] at hcong
  refine eq_of_two_congr hm hd hmd hcong ?_
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
  refine ⟨l, ?_⟩
  rw [← linkCount_sub_linkCount]
  omega

/-- On two copies a single-block coordinate has even link count at every link. -/
theorem even_linkCount_of_eq {ι : Fin 2 → Idx m d} (h : (ι 0).1 = (ι 1).1) (l : Fin m) :
    linkCount ι l % 2 = 0 := by
  have e := linkCount_two ι l
  rw [h] at e
  split_ifs at e <;> omega

/-- The coordinates with key `κ` sum back to the vector. -/
theorem sum_classProj [NeZero d] {k : ℕ} (v : Copies m d k) : ∑ κ, classProj κ v = v := by
  ext ι
  simp [classProj, WithLp.ofLp_sum, Finset.sum_apply]

/-- `prop:wilson` for one central character: if `u` is orthogonal to every
`ψ₀(g)^{⊗2}` and all coordinates in its support have the same key, then `u` is orthogonal to
`x ⊗ x` for every state `x` with special unitary links, away from the two loops. Either all
monomials have one link-count vector, which misses a link as `m ≥ 3`, or all are single-block. -/
theorem inner_tpow_loopState_eq_zero_of_class (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hmd : ¬((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2))) {u : Copies m d 2}
    (hu : ∀ g : Frames m d, ⟪u, tpow 2 (refState g)⟫_ℂ = 0) (κ : Fin m → ZMod d)
    (hκ : ∀ ι, u ι ≠ 0 → linkKey d (linkCount ι) = κ)
    (V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ) :
    ⟪u, tpow 2 (loopState V)⟫_ℂ = 0 := by
  by_cases hsame : ∀ ι ι', u ι ≠ 0 → u ι' ≠ 0 → linkCount ι = linkCount ι'
  · -- One link-count vector: it misses some link `ℓ`.
    by_cases hz : ∃ ι₀, u ι₀ ≠ 0
    · obtain ⟨ι₀, hι₀⟩ := hz
      obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, linkCount ι₀ ℓ = 0 := by
        by_contra h
        push Not at h
        have hs := sum_linkCount ι₀
        have : ∑ _l : Fin m, 1 ≤ ∑ l, linkCount ι₀ l :=
          Finset.sum_le_sum fun l _ => Nat.one_le_iff_ne_zero.mpr (h l)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one] at this
        omega
      refine inner_tpow_loopState_eq_zero_of_avoid hu ℓ (fun ι hι j hj => ?_) V
      have h0 : linkCount ι ℓ = 0 := by rw [hsame ι ι₀ hι hι₀]; exact hℓ
      unfold linkCount at h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 (Finset.mem_univ j) hj
    · push Not at hz
      have hm0 : 0 < m := by omega
      exact inner_tpow_loopState_eq_zero_of_avoid hu ⟨0, hm0⟩
        (fun ι hι => absurd (hz ι) hι) V
  · -- Two link-count vectors: every monomial is single-block.
    push Not at hsame
    obtain ⟨ι₁, ι₂, h₁, h₂, h₁₂⟩ := hsame
    have hpair : ∀ ι ι', u ι ≠ 0 → u ι' ≠ 0 → linkCount ι ≠ linkCount ι' →
        (ι 0).1 = (ι 1).1 ∧ (ι' 0).1 = (ι' 1).1 := fun ι ι' hι hι' hne =>
      eq_of_linkKey_eq hm hd hmd ((hκ ι hι).trans (hκ ι' hι').symm) hne
    refine inner_tpow_loopState_eq_zero_of_diag hm hu (fun ι hι => ?_) V
    by_cases h : linkCount ι = linkCount ι₁
    · exact eq_of_linkCount_eq h (hpair ι₁ ι₂ h₁ h₂ h₁₂).1
    · exact (hpair ι ι₁ hι h₁ h).1

/-- `prop:wilson`, vector form: for `m ≥ 3`, `d ≥ 2` and `(m, d)` neither `(3, 3)` nor
`(4, 2)`, every vector of `W⁽²⁾` is orthogonal to `x ⊗ x` for every state
`x = (V₁, …, V_m)/√(md)` with `V_ℓ ∈ SU(d)`. -/
theorem inner_tpow_loopState_eq_zero (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hmd : ¬((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2))) {v : Copies m d 2} (hv : v ∈ unambSpace m d 2)
    (V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ) :
    ⟪v, tpow 2 (loopState V)⟫_ℂ = 0 := by
  have : NeZero d := ⟨by omega⟩
  rw [← sum_classProj v, sum_inner]
  refine Finset.sum_eq_zero fun κ _ => ?_
  refine inner_tpow_loopState_eq_zero_of_class hm hd hmd
    (inner_tpow_refState_of_mem_unambSpace (classProj_mem_unambSpace κ hv)) κ
    (fun ι hι => ?_) V
  by_contra h
  exact hι (by simp [classProj, h])

/-- The exclusion of `thm:two`, vector form: away from the two loops every vector of `W⁽²⁾`
is orthogonal to every `revState i g ⊗ revState i g`. Within one central character, two monomials of
different link counts are single-block, so the link counts at `i` always have even sum. -/
theorem inner_tpow_revState_eq_zero (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hmd : ¬((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2))) {v : Copies m d 2} (hv : v ∈ unambSpace m d 2)
    (i : Fin m) (g : Frames m d) : ⟪v, tpow 2 (revState i g)⟫_ℂ = 0 := by
  have : NeZero d := ⟨by omega⟩
  refine inner_revState_eq_zero_of_parity_of_mem hv i (fun ι ι' _ _ hkey => ?_) g
  by_cases h : linkCount ι = linkCount ι'
  · rw [h]; exact ⟨_, rfl⟩
  · obtain ⟨h1, h2⟩ := eq_of_linkKey_eq hm hd hmd hkey h
    have e1 := even_linkCount_of_eq h1 i
    have e2 := even_linkCount_of_eq h2 i
    rw [Nat.even_iff]
    omega

/-- An unambiguous test annihilates `x^{⊗k}` as soon as `x^{⊗k}` is orthogonal to `W⁽ᵏ⁾`. -/
theorem apply_tpow_eq_zero_of_forall_inner {k : ℕ} {E : Op m d k} (hE : IsUnambiguous E)
    {x : Space m d} (h : ∀ v ∈ unambSpace m d k, ⟪v, tpow k x⟫_ℂ = 0) : E (tpow k x) = 0 :=
  apply_eq_zero_of_apply_mem hE.1.1 (apply_mem_unambSpace_of_isUnambiguous hE)
    ((Submodule.mem_orthogonal _ _).mpr h)

/-- The theorem `thm:two`, exclusion direction: for `m ≥ 3`, `d ≥ 2` and `(m, d)` neither
`(3, 3)` nor `(4, 2)`, every unambiguous two-copy test has detection probability zero on every
reversed state. -/
theorem detectionProbability_revState_eq_zero :
    ∀ m d : ℕ, 3 ≤ m → 2 ≤ d → ¬((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2)) →
      ∀ E : Op m d 2, IsUnambiguous E → ∀ (g : Frames m d) (i : Fin m),
        detectionProbability E (revState i g) = 0 := by
  intro m d hm hd hmd E hE g i
  rw [detectionProbability, apply_tpow_eq_zero_of_forall_inner hE
    (fun v hv => inner_tpow_revState_eq_zero hm hd hmd hv i g), inner_zero_right, Complex.zero_re]

/-- The theorem `thm:two`, exclusion direction: `p*(m, d) = 0` away from the two loops. -/
theorem pStar_two_eq_zero (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hmd : ¬((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2))) : pStar m d 2 = 0 := by
  refine le_antisymm (pStar_le fun E hE => ?_) pStar_nonneg
  calc power E ≤ detectionProbability E (revState ⟨0, by omega⟩ 1) :=
        power_le_detectionProbability hE.1.1 1 _
    _ = 0 := detectionProbability_revState_eq_zero m d hm hd hmd E hE 1 _

/-- `prop:wilson`: for `m ≥ 3` and `(m, d)` neither `(3, 3)` nor `(4, 2)`, every
unambiguous two-copy test annihilates `x ⊗ x` for every state `x = (V₁, …, V_m)/√(md)` with
`V_ℓ ∈ SU(d)`, whatever its holonomy. (For `d = 0, 1` this is degenerate and true.) -/
theorem apply_tpow_loopState_eq_zero :
    ∀ m d : ℕ, 3 ≤ m → ¬((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2)) →
      ∀ (V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ) (E : Op m d 2), IsUnambiguous E →
        E (tpow 2 (loopState V)) = 0 := by
  intro m d hm hmd V E hE
  rcases Nat.lt_or_ge d 2 with hd | hd
  · -- `d ≤ 1`: the only state with special unitary links is the reference state `ψ₀(1)`.
    have hx : loopState V = refState 1 := by
      ext p
      obtain ⟨l, r, c⟩ := p
      have hr : r = c := Fin.ext (by have := r.2; have := c.2; omega)
      subst hr
      have hV : (V l : Matrix (Fin d) (Fin d) ℂ) r r = 1 := by
        have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp (V l).2).2
        have : d = 1 := by have := r.2; omega
        subst this
        rw [Matrix.det_unique] at hdet
        rwa [Subsingleton.elim r default]
      simp [loopState, refState, ofBlocks, link, hV]
    rw [hx]
    exact hE.2 1
  · exact apply_tpow_eq_zero_of_forall_inner hE (fun v hv => inner_tpow_loopState_eq_zero hm hd hmd hv V)

/-- `thm:two`: no loop has an unambiguous one-copy test of positive power,
`p*⁽¹⁾(m, d) = 0` for `m ≥ 3`, `d ≥ 2`. -/
theorem pStar_one_eq_zero (hm : 3 ≤ m) (hd : 2 ≤ d) : pStar m d 1 = 0 := by
  rw [pStar_eq_norm_sq (by omega), unambSpace_one_eq_bot hm hd]
  simp

/-- The theorem `thm:two`: for `m ≥ 3` and `d ≥ 2`, `p*(m, d) > 0` iff `(m, d)` is
`(3, 3)` or `(4, 2)`. The positivity on the triangle is `pStar_three_three_two_pos`, on the square
`Square.pStar_pos`. -/
theorem pStar_two_pos_iff (hm : 3 ≤ m) (hd : 2 ≤ d) :
    0 < pStar m d 2 ↔ (m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2) := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hmd
    rw [pStar_two_eq_zero hm hd hmd] at h
    exact lt_irrefl _ h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact pStar_three_three_two_pos
    · exact Square.pStar_pos

end QuantumLoops.Count
