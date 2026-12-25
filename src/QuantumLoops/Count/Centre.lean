/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Tools.CentralFourier
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-!
# Central character counts and the one-copy obstruction

A homogeneous polynomial `f` of degree `k` on `H` is written `f(x) = ⟪v, x^{⊗k}⟫` with
`v ∈ Symᵏ H`; its monomials with link-count vector `n` (the multidegree of the paper) are the
coordinates `ι` with `linkCount ι = n` and `v ι ≠ 0`. The polynomial vanishes on the reference
states iff `v` is orthogonal to every `ψ₀(g)^{⊗k}`, and then `v ∈ W⁽ᵏ⁾`.

The character of the center attached to a link-count vector `n` is
`χ_n(ζ) = ∏_ℓ (ζ_ℓ/ζ_{ℓ+1})^{n_ℓ}`, with `ζ_ℓ = e(a_ℓ)` (`centralChar`). Two link-count
vectors have the same central character, that is, lie in one phase class, when their keys agree.

## Main results

* `QuantumLoops.Count.centre_split`: if `v` is orthogonal to the reference states and pairs
  nontrivially with a reversed state `(revState i g)^{⊗k}`, two coordinates in the support of `v`
  have the same key and link counts at `i` of different parity.
* `QuantumLoops.Count.inner_revState_eq_zero_of_parity` (and `..._of_mem` for `v ∈ W⁽ᵏ⁾`): the
  same statement in contrapositive form, as consumed by the exclusion arguments.
* `QuantumLoops.Count.char_eq_iff`: `χ_n = χ_{n'}` iff all entries of `n - n'` are congruent
  modulo `d`.
* `QuantumLoops.Count.count_centre`: counting links for a form of degree `k`, as in the
  necessity part of `note:threshold`.
* `QuantumLoops.Count.eq_zero_of_sum_mul_specialUnitary`: a linear form vanishing on `SU(d)` is
  zero.
* `QuantumLoops.Count.unambSpace_one_eq_bot`: `thm:forms` (a), `W⁽¹⁾ = 0` for `m ≥ 3`,
  `d ≥ 2`.

## References

Linear independence of characters (Dedekind, Artin). The unitary group spans the matrix algebra:
every element of a unital C⋆-algebra is a combination of four unitaries; in Mathlib,
`CStarAlgebra.span_unitary`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Count

open Challenge.EntangledLoops QuantumLoops.Tools

variable {m d k : ℕ}

/-- The character `χ_n(ζ) = ∏_ℓ (ζ_ℓ/ζ_{ℓ+1})^{n_ℓ}` of the center `μ_d^m`, at
`ζ_ℓ = e(a_ℓ)`. -/
def centralChar (d : ℕ) [NeZero d] (n : Fin m → ℕ) (a : Fin m → ZMod d) : ℂ :=
  ∏ l, (ZMod.stdAddChar (a l) / ZMod.stdAddChar (a (finRotate m l))) ^ n l

/-- `χ_n(a) = e(∑_ℓ a_ℓ κ_ℓ)` with `κ = linkKey d n`. -/
theorem centralChar_eq [NeZero d] (n : Fin m → ℕ) (a : Fin m → ZMod d) :
    centralChar d n a = ZMod.stdAddChar (∑ l, a l * linkKey d n l) := by
  unfold centralChar
  simp_rw [← AddChar.map_sub_eq_div, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  rw [← stdAddChar_sum, ← sum_mul_linkPhase]
  rfl

/-- `χ_n = χ_{n'}` iff all entries of `w = n - n'` are
congruent modulo `d`. -/
theorem char_eq_iff [NeZero d] (n n' : Fin m → ℕ) :
    centralChar d n = centralChar d n' ↔
      ∀ l l' : Fin m, ((n l : ℤ) - n' l) ≡ ((n l' : ℤ) - n' l') [ZMOD d] := by
  rw [← linkKey_eq_iff]
  constructor
  · intro h
    funext l
    -- evaluate at the central element with `1` at site `l` and `0` elsewhere
    have h1 := congrFun h (Pi.single l 1)
    simp only [centralChar_eq] at h1
    simpa [Pi.single_apply] using ZMod.injective_stdAddChar h1
  · intro h
    funext a
    simp [centralChar_eq, h]

/-- The splitting by central characters, contrapositive form. Let `v` be orthogonal to every
reference state `ψ₀(g)^{⊗k}`. If coordinates in the support of `v` with the same central character
have link counts at `i` of the same parity, then `v` is orthogonal to every reversed state
`(revState i g)^{⊗k}`. -/
theorem inner_revState_eq_zero_of_parity [NeZero d] {v : Copies m d k}
    (hv : ∀ g : Frames m d, ⟪v, tpow k (refState g)⟫_ℂ = 0) (i : Fin m)
    (hpar : ∀ ι ι' : Fin k → Idx m d, v ι ≠ 0 → v ι' ≠ 0 →
      linkKey d (linkCount ι) = linkKey d (linkCount ι') →
        Even (linkCount ι i + linkCount ι' i))
    (g : Frames m d) : ⟪v, tpow k (revState i g)⟫_ℂ = 0 := by
  classical
  -- every class projection of `v` is orthogonal to the reference states
  have hvperp : v ∈ (refSpan m d k)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g', rfl⟩ := hx
      exact inner_eq_zero_symm.mp (hv g')
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hclass : ∀ κ, ⟪classProj κ v, tpow k (refState g)⟫_ℂ = 0 := fun κ =>
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp (classProj_mem_refPerp κ hvperp) _
      (Submodule.subset_span ⟨g, rfl⟩))
  -- the sign of the reversal on the support of each class
  let σ : (Fin m → ZMod d) → ℂ := fun κ =>
    if ∃ ι : Fin k → Idx m d, v ι ≠ 0 ∧ linkKey d (linkCount ι) = κ ∧ Odd (linkCount ι i)
    then -1 else 1
  have hσ : ∀ ι : Fin k → Idx m d, (starRingEnd ℂ) (v ι) * (-1) ^ linkCount ι i =
      σ (linkKey d (linkCount ι)) * (starRingEnd ℂ) (v ι) := by
    intro ι
    by_cases hv0 : v ι = 0
    · simp [hv0]
    by_cases ho : Odd (linkCount ι i)
    · have hex : ∃ ι' : Fin k → Idx m d, v ι' ≠ 0 ∧
          linkKey d (linkCount ι') = linkKey d (linkCount ι) ∧ Odd (linkCount ι' i) :=
        ⟨ι, hv0, rfl, ho⟩
      simp only [σ, hex, ↓reduceIte, ho.neg_one_pow]
      ring
    · have hnex : ¬∃ ι' : Fin k → Idx m d, v ι' ≠ 0 ∧
          linkKey d (linkCount ι') = linkKey d (linkCount ι) ∧ Odd (linkCount ι' i) := by
        rintro ⟨ι', h1, h2, h3⟩
        have he := hpar ι ι' hv0 h1 h2.symm
        rw [Nat.even_add] at he
        exact ho (Nat.not_even_iff_odd.mp (fun hev => Nat.not_even_iff_odd.mpr h3 (he.mp hev)))
      rw [Nat.not_odd_iff_even] at ho
      simp only [σ, hnex, ↓reduceIte, ho.neg_one_pow]
      ring
  -- group the pairing by central character
  calc ⟪v, tpow k (revState i g)⟫_ℂ
      = ∑ ι, σ (linkKey d (linkCount ι)) *
          ((starRingEnd ℂ) (v ι) * tpow k (refState g) ι) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, tpow_revState_apply]
        refine Finset.sum_congr rfl fun ι _ => ?_
        linear_combination (tpow k (refState g) ι) * hσ ι
    _ = ∑ κ, σ κ * ⟪classProj κ v, tpow k (refState g)⟫_ℂ := by
        rw [← Finset.sum_fiberwise Finset.univ (fun ι => linkKey d (linkCount ι))]
        refine Finset.sum_congr rfl fun κ _ => ?_
        simp only [PiLp.inner_apply, RCLike.inner_apply, classProj, apply_ite (starRingEnd ℂ),
          map_zero, Finset.mul_sum]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ι _ => ?_
        split_ifs with hκ
        · subst hκ
          ring
        · ring
    _ = 0 := by simp [hclass]

/-- A vector of `W⁽ᵏ⁾` is orthogonal to every reference state `ψ₀(g)^{⊗k}`. -/
theorem inner_tpow_refState_of_mem_unambSpace {v : Copies m d k} (hv : v ∈ unambSpace m d k)
    (g : Frames m d) : ⟪v, tpow k (refState g)⟫_ℂ = 0 :=
  inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp (Submodule.mem_inf.mp hv).2 _
    (Submodule.subset_span ⟨g, rfl⟩))

/-- The contrapositive form for `v ∈ W⁽ᵏ⁾`: if coordinates in its support with the same central
character have link counts at `i` of the same parity, then `v` is orthogonal to every reversed state
`(revState i g)^{⊗k}`. -/
theorem inner_revState_eq_zero_of_parity_of_mem [NeZero d] {v : Copies m d k}
    (hv : v ∈ unambSpace m d k) (i : Fin m)
    (hpar : ∀ ι ι' : Fin k → Idx m d, v ι ≠ 0 → v ι' ≠ 0 →
      linkKey d (linkCount ι) = linkKey d (linkCount ι') →
        Even (linkCount ι i + linkCount ι' i))
    (g : Frames m d) : ⟪v, tpow k (revState i g)⟫_ℂ = 0 :=
  inner_revState_eq_zero_of_parity (inner_tpow_refState_of_mem_unambSpace hv) i hpar g

/-- The splitting by central characters, in vector language: if `v` is orthogonal to every
`ψ₀(g)^{⊗k}` and `⟪v, (revState i g)^{⊗k}⟫ ≠ 0`, then two coordinates `ι, ι'` in the support of `v`
have the same key and `n_i - n'_i` odd. -/
theorem centre_split [NeZero d] {v : Copies m d k}
    (hv : ∀ g : Frames m d, ⟪v, tpow k (refState g)⟫_ℂ = 0) {i : Fin m} {g : Frames m d}
    (h : ⟪v, tpow k (revState i g)⟫_ℂ ≠ 0) :
    ∃ ι ι' : Fin k → Idx m d, v ι ≠ 0 ∧ v ι' ≠ 0 ∧
      linkKey d (linkCount ι) = linkKey d (linkCount ι') ∧
      Odd ((linkCount ι i : ℤ) - linkCount ι' i) := by
  by_contra hne
  push Not at hne
  refine h (inner_revState_eq_zero_of_parity hv i (fun ι ι' h1 h2 hk => ?_) g)
  have he := hne ι ι' h1 h2 hk
  rw [Int.even_sub] at he
  rw [Nat.even_add]
  exact_mod_cast he

/-- Counting links, in vector language. Let `v ∈ W⁽ᵏ⁾`, so that
`f(x) = ⟪v, x^{⊗k}⟫` is a form of degree `k` vanishing on every reference state, and suppose
`f(revState i g) ≠ 0`. Then there are monomials `ι, ι'` of `f` whose link-count vectors `n, n'` have
entries summing to `k`, satisfy `χ_n = χ_{n'}`, have all entries of `w = n - n'` congruent modulo
`d`, and have `w_i` odd. -/
theorem count_centre [NeZero d] {v : Copies m d k} (hv : v ∈ unambSpace m d k)
    {i : Fin m} {g : Frames m d} (h : ⟪v, tpow k (revState i g)⟫_ℂ ≠ 0) :
    ∃ ι ι' : Fin k → Idx m d, v ι ≠ 0 ∧ v ι' ≠ 0 ∧
      ∑ l, linkCount ι l = k ∧ ∑ l, linkCount ι' l = k ∧
      centralChar d (linkCount ι) = centralChar d (linkCount ι') ∧
      (∀ l l' : Fin m, ((linkCount ι l : ℤ) - linkCount ι' l) ≡
        ((linkCount ι l' : ℤ) - linkCount ι' l') [ZMOD d]) ∧
      Odd ((linkCount ι i : ℤ) - linkCount ι' i) := by
  obtain ⟨ι, ι', h1, h2, hk, ho⟩ :=
    centre_split (inner_tpow_refState_of_mem_unambSpace hv) h
  have hcong := (linkKey_eq_iff _ _).mp hk
  exact ⟨ι, ι', h1, h2, sum_linkCount ι, sum_linkCount ι', (char_eq_iff _ _).mpr hcong, hcong,
    ho⟩

open scoped Matrix.Norms.L2Operator in
/-- A linear form on `M_d(ℂ)` that vanishes on `SU(d)` is zero: if `∑_{ij} c_{ij} U_{ij} = 0`
for every `U ∈ SU(d)`, then `c = 0`. (The unitary group spans `M_d(ℂ)`, and every unitary is a
scalar times a special unitary.) -/
theorem eq_zero_of_sum_mul_specialUnitary {c : Matrix (Fin d) (Fin d) ℂ}
    (hc : ∀ U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ, ∑ i, ∑ j, c i j * U i j = 0) : c = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext i
    exact i.elim0
  -- the linear form `M ↦ ∑_{ij} c_{ij} M_{ij}`
  let L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => ∑ i, ∑ j, c i j * M i j
      map_add' := fun M N => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun z M => by simp [Finset.mul_sum, mul_left_comm] }
  -- it vanishes on unitaries: `U = μ (μ⁻¹ U)` with `μ^d = det U`, `μ⁻¹ U ∈ SU(d)`
  have hunit : ∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ), L U = 0 := by
    intro U hU
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq U.det hd
    have hdet : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hU)
    have hμn : ‖μ‖ = 1 := by
      have h' : ‖μ‖ ^ d = 1 := by rw [← norm_pow, hμ, hdet]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne').mp h'
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      simp at hμn
    have hμstar : μ⁻¹ * star μ⁻¹ = 1 := by
      rw [star_inv₀, ← mul_inv, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hμn]
      norm_num
    have hU' : μ⁻¹ • U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [star_smul, smul_mul_smul_comm, hμstar, one_smul]
        exact Matrix.mem_unitaryGroup_iff.mp hU
      · rw [Matrix.det_smul, Fintype.card_fin, ← hμ, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hμ0)]
    have hLU : L U = μ * L (μ⁻¹ • U) := by
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hμ0, one_mul]
    rw [hLU]
    show μ * (∑ i, ∑ j, c i j * (μ⁻¹ • U) i j) = 0
    rw [hc _ hU', mul_zero]
  -- unitaries span `M_d(ℂ)`
  have hker : (⊤ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) ≤ LinearMap.ker L := by
    rw [← CStarAlgebra.span_unitary]
    exact Submodule.span_le.mpr hunit
  ext i j
  have h := hker (Submodule.mem_top (x := Matrix.single i j 1))
  rw [LinearMap.mem_ker] at h
  simpa [L, Matrix.single_apply, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq] using h

/-- On a loop of at least two sites no link is fixed by the cyclic shift. -/
theorem finRotate_apply_ne_self (hm : 2 ≤ m) (l : Fin m) : finRotate m l ≠ l := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  intro h
  have hv := congrArg Fin.val h
  rw [coe_finRotate] at hv
  split_ifs at hv with hl
  · subst hl
    simp only [Fin.val_last] at hv
    omega
  · omega

/-- The link-count vector of one copy is the unit vector of its block. -/
theorem linkCount_one (ι : Fin 1 → Idx m d) (l : Fin m) :
    linkCount ι l = if (ι 0).1 = l then 1 else 0 := by
  rw [linkCount, Finset.card_filter, Fin.sum_univ_one]

/-- For `m ≥ 3` and `d ≥ 2`, the keys of one copy determine its block: distinct unit link-count
vectors give distinct characters. -/
theorem block_eq_of_linkKey_eq_one (hm : 3 ≤ m) (hd : 2 ≤ d) {ι ι' : Fin 1 → Idx m d}
    (h : linkKey d (linkCount ι') = linkKey d (linkCount ι)) : (ι' 0).1 = (ι 0).1 := by
  by_contra hne
  have hc := (linkKey_eq_iff _ _).mp h
  -- a third link, different from both blocks
  obtain ⟨l, h1, h2⟩ : ∃ l : Fin m, (ι' 0).1 ≠ l ∧ (ι 0).1 ≠ l := by
    by_contra hall
    push Not at hall
    have key : ∀ j (hj : j < m), (ι' 0).1.val ≠ j → (ι 0).1.val = j := fun j hj hj' =>
      congrArg Fin.val (hall ⟨j, hj⟩ (fun h' => hj' (by rw [h'])))
    have hv : (ι' 0).1.val ≠ (ι 0).1.val := fun hv => hne (Fin.ext hv)
    have e0 := key 0 (by omega)
    have e1 := key 1 (by omega)
    have e2 := key 2 (by omega)
    omega
  have h3 := hc (ι' 0).1 l
  simp only [linkCount_one, h1, h2, Ne.symm hne, ite_true, ite_false] at h3
  -- `1 ≡ 0 (mod d)` forces `d = 1`
  have hdv : (d : ℤ) ∣ 1 := by
    have := Int.ModEq.dvd h3
    simpa using this
  have := Int.le_of_dvd one_pos hdv
  omega

/-- `thm:forms` (a), for one copy: for `m ≥ 3` and `d ≥ 2` the space `W⁽¹⁾` is zero, so the
only unambiguous one-copy test is `0`. -/
theorem unambSpace_one_eq_bot (hm : 3 ≤ m) (hd : 2 ≤ d) : unambSpace m d 1 = ⊥ := by
  have : NeZero d := ⟨by omega⟩
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  have hperp : v ∈ (refSpan m d 1)ᗮ := (Submodule.mem_inf.mp hv).2
  ext ι
  set ℓ := (ι 0).1 with hℓ
  -- the component of `v` in block `ℓ` is orthogonal to the reference states
  set u := classProj (linkKey d (linkCount ι)) v with hu_def
  have hu : u ∈ (refSpan m d 1)ᗮ := classProj_mem_refPerp _ hperp
  have hu_apply : ∀ ι' : Fin 1 → Idx m d, u ι' = if (ι' 0).1 = ℓ then v ι' else 0 := by
    intro ι'
    by_cases h : (ι' 0).1 = ℓ
    · have hc : linkCount ι' = linkCount ι := funext fun l => by simp [linkCount_one, h, hℓ]
      simp [hu_def, classProj, h, hc]
    · have hk : linkKey d (linkCount ι') ≠ linkKey d (linkCount ι) := fun hk =>
        h (block_eq_of_linkKey_eq_one hm hd hk)
      simp [hu_def, classProj, h, hk]
  -- pair `u` with the frame that has `U` at site `ℓ` and `1` elsewhere
  have hsum : ∀ U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ,
      ∑ i, ∑ j, (starRingEnd ℂ) (v (fun _ => (ℓ, i, j))) * U i j = 0 := by
    intro U hU
    obtain ⟨g, hlink⟩ : ∃ g : Frames m d, link g ℓ = U := by
      refine ⟨Function.update 1 ℓ ⟨U, hU⟩, ?_⟩
      unfold link
      rw [Function.update_self,
        Function.update_of_ne (finRotate_apply_ne_self (by omega) ℓ)]
      simp
    have h0 : ⟪u, tpow 1 (refState g)⟫_ℂ = 0 := inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ⟨g, rfl⟩))
    rw [PiLp.inner_apply, ← (Equiv.funUnique (Fin 1) (Idx m d)).symm.sum_comp,
      Fintype.sum_prod_type] at h0
    simp only [hu_apply, tpow, refState, ofBlocks, PiLp.smul_apply, PiLp.toLp_apply,
      Finset.univ_unique, Finset.prod_singleton, Equiv.funUnique_symm_apply, Fintype.sum_prod_type,
      smul_eq_mul, RCLike.inner_apply, uniqueElim_const] at h0
    -- only block `ℓ` contributes
    rw [Finset.sum_eq_single ℓ (fun x _ hx => by simp [hx]) (by simp)] at h0
    have e : ∀ p : Idx m d, (uniqueElim p : Fin 1 → Idx m d) = fun _ => p := fun p =>
      funext fun _ => uniqueElim_const _ _
    simp only [ite_true, e] at h0
    rw [hlink] at h0
    have hc0 : ((Real.sqrt (m * d) : ℝ) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne')
    have h1 : ((Real.sqrt (m * d) : ℝ) : ℂ)⁻¹ *
        ∑ i, ∑ j, (starRingEnd ℂ) (v (fun _ => (ℓ, i, j))) * U i j = 0 := by
      rw [← h0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    exact (mul_eq_zero.mp h1).resolve_left hc0
  -- so block `ℓ` of `v` vanishes, and `ι` lies in block `ℓ`
  have hc := eq_zero_of_sum_mul_specialUnitary
    (c := Matrix.of fun i j => (starRingEnd ℂ) (v (fun _ => (ℓ, i, j)))) hsum
  have h2 := congrFun (congrFun hc (ι 0).2.1) (ι 0).2.2
  simp only [Matrix.of_apply, Matrix.zero_apply, map_eq_zero] at h2
  have hι : ι = fun _ => (ℓ, (ι 0).2.1, (ι 0).2.2) :=
    funext fun j => by rw [Subsingleton.elim j 0]
  rw [← hι] at h2
  simpa using h2

end QuantumLoops.Count
