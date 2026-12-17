/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Core.Frames

/-!
# Unitary frames: the sign of a link is unobservable (the unrestricted-unitary case)

If the frames range over `U(d)^m` instead of `SU(d)^m`, the reference states are all the vectors
`(V₁, …, V_m)/√(md)` with `V_ℓ ∈ U(d)` and `V₁⋯V_m = I` (`refStateU_iff_links`). Choose `λ` with
`λ^m = −1` and `|λ| = 1`. The blocks of `λ⁻¹ ψᵢ(g) √(md)` are `±λ⁻¹ V_ℓ ∈ U(d)`, with product
`λ^{−m}(−1)I = I`, so every reversed loop is a phase times a reference state in unitary frames,
and its tensor power is a phase times a tensor power of a reference state. Hence an operator that
annihilates the `k`-th tensor powers of all reference states in unitary frames annihilates the
`k`-th tensor powers of all reversed loops, and no such test has positive power.

## Main definitions

* `revStateU i g`: the reversed loop in unitary frames, `ψᵢ(g)` with `g ∈ U(d)^m`.

## Main results

* `revState_eq_smul_refStateU`, `revStateU_eq_smul_refStateU`: every reversed loop, in special
  unitary or unitary frames, is `λ ψ₀(g')` for a unit `λ` and unitary frames `g'`.
* `apply_tpow_revState_eq_zero_of_unitary`, `apply_tpow_revStateU_eq_zero_of_unitary`: an operator
  annihilating every `ψ₀(g)^{⊗k}`, `g ∈ U(d)^m`, annihilates every `ψᵢ(g)^{⊗k}`.
* `unitary_frames_detectionProbability_eq_zero`, `unitary_frames_power_zero`
  (the unrestricted-unitary case): its detection probability on every reversed loop is zero, so its power is
  zero.

No hypothesis on `m`, `d`, `k` or on the operator (positivity, `E ≤ 1`) is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops QuantumLoops.Core

namespace QuantumLoops.Loops

variable {m d k : ℕ}

/-- The reversed loop in unitary frames, `ψᵢ(g)` for `g ∈ U(d)^m`: the reference state
`refStateU g` with the sign of block `i` changed. -/
def revStateU (i : Fin m) (g : UFrames m d) : Space m d :=
  ((Real.sqrt (m * d) : ℂ)⁻¹) • ofBlocks (fun l => if l = i then -linkU g l else linkU g l)

/-! ## Phases of signed loops -/

/-- Scalars pull out of an ordered product: `∏ₗ (sₗ Bₗ) = (∏ₗ sₗ) ∏ₗ Bₗ`. -/
private theorem prod_ofFn_smul {n : ℕ} (s : Fin n → ℂ) (B : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    (List.ofFn fun l => s l • B l).prod = (∏ l, s l) • (List.ofFn B).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      ih (fun l => s l.succ) (fun l => B l.succ), smul_mul_smul_comm]

/-- `ofBlocks` commutes with scalars. -/
private theorem ofBlocks_smul (c : ℂ) (B : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    ofBlocks (fun l => c • B l) = c • ofBlocks B := by
  ext p; simp [ofBlocks]

/-- A unit `λ` with `λ^m = −1`, for `m ≥ 1`: `λ = exp(πi/m)`. -/
private theorem exists_root_neg_one (hm : 0 < m) : ∃ c : ℂ, ‖c‖ = 1 ∧ c ^ m = -1 := by
  refine ⟨Complex.exp ((Real.pi / m : ℝ) * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
  rw [← Complex.exp_nat_mul]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have : (m : ℂ) * ((Real.pi / m : ℝ) * Complex.I) = Real.pi * Complex.I := by
    push_cast; field_simp
  rw [this, Complex.exp_pi_mul_I]

/-- The key step of the unrestricted-unitary case: a normalized tuple of unitary blocks with product `−I` is
`λ ψ₀(g')` for a unit `λ` and unitary frames `g'`. -/
private theorem signed_eq_smul_refStateU (hm : 0 < m) (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hB : ∀ l, B l ∈ Matrix.unitaryGroup (Fin d) ℂ) (hprod : (List.ofFn B).prod = -1) :
    ∃ (c : ℂ) (g' : UFrames m d), ‖c‖ = 1 ∧
      ((Real.sqrt (m * d) : ℂ)⁻¹) • ofBlocks B = c • refStateU g' := by
  obtain ⟨c, hc, hcm⟩ := exists_root_neg_one hm
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  -- the blocks `c⁻¹ Bₗ` are unitary
  have hV : ∀ l, c⁻¹ • B l ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    intro l
    have hu : (c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, one_mul]
      have : c⁻¹ * star c⁻¹ = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv, hc]
        simp
      rw [this, one_smul]
    have := Submonoid.mul_mem _ hu (hB l)
    simpa using this
  -- and their product is `c^{−m}(−I) = I`
  have hprodV : (List.ofFn fun l => ((⟨c⁻¹ • B l, hV l⟩ : Matrix.unitaryGroup (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ)).prod = 1 := by
    simp only
    rw [prod_ofFn_smul (fun _ => c⁻¹) B, hprod, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, inv_pow, hcm]
    simp
  obtain ⟨g', hg'⟩ := (refStateU_iff_links _).mpr ⟨_, hprodV, rfl⟩
  refine ⟨c, g', hc, ?_⟩
  rw [← hg', ofBlocks_smul, smul_smul, smul_smul]
  congr 1
  field_simp

/-- The sign pattern of a reversed loop: `sₗ = −1` at `l = i`, else `1`; `∏ sₗ = −1`. -/
private theorem prod_sign (i : Fin m) :
    (∏ l : Fin m, (if l = i then (-1 : ℂ) else 1)) = -1 := by
  rw [Finset.prod_ite_eq' Finset.univ i (fun _ => (-1 : ℂ))]
  simp

private theorem signed_blocks (i : Fin m) (B : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    (fun l => if l = i then -B l else B l) =
      fun l => (if l = i then (-1 : ℂ) else 1) • B l := by
  funext l; split_ifs <;> simp

private theorem signed_mem_unitary (i : Fin m) (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hB : ∀ l, B l ∈ Matrix.unitaryGroup (Fin d) ℂ) (l : Fin m) :
    (if l = i then -B l else B l) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  split_ifs
  · rw [Matrix.mem_unitaryGroup_iff, star_neg, neg_mul_neg]
    exact Matrix.mem_unitaryGroup_iff.mp (hB l)
  · exact hB l

private theorem signed_prod (i : Fin m) (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hB : (List.ofFn B).prod = 1) :
    (List.ofFn fun l => if l = i then -B l else B l).prod = -1 := by
  rw [signed_blocks, prod_ofFn_smul, prod_sign, hB, neg_one_smul]

/-! ## Reversed loops are phases of reference states -/


/-- The unrestricted-unitary case, the key step: every reversed loop `ψᵢ(g)`, `g ∈ SU(d)^m`, is `λ ψ₀(g')` for
a complex number `λ` of modulus one and frames `g' ∈ U(d)^m`. -/
theorem revState_eq_smul_refStateU (i : Fin m) (g : Frames m d) :
    ∃ (c : ℂ) (g' : UFrames m d), ‖c‖ = 1 ∧ revState i g = c • refStateU g' := by
  have hm : 0 < m := Fin.pos i
  refine signed_eq_smul_refStateU hm _ (signed_mem_unitary i _ ?_) (signed_prod i _ (prod_link g))
  intro l
  exact (Matrix.mem_specialUnitaryGroup_iff.mp (link_mem_specialUnitaryGroup g l)).1

/-- The same for reversed loops in unitary frames: `ψᵢ(g) = λ ψ₀(g')` with `|λ| = 1`,
`g, g' ∈ U(d)^m`. -/
theorem revStateU_eq_smul_refStateU (i : Fin m) (g : UFrames m d) :
    ∃ (c : ℂ) (g' : UFrames m d), ‖c‖ = 1 ∧ revStateU i g = c • refStateU g' := by
  have hm : 0 < m := Fin.pos i
  obtain ⟨V, hV, hgV⟩ := (refStateU_iff_links (refStateU g)).mp ⟨g, rfl⟩
  by_cases hc : ((Real.sqrt (m * d) : ℂ)⁻¹) = 0
  · -- degenerate normalization: both sides vanish
    refine ⟨1, g, by simp, ?_⟩
    simp only [revStateU, refStateU, hc, zero_smul, smul_zero]
  · -- the link blocks are the unitaries `V`, with product `I`
    have hlink : linkU g = fun l => (V l : Matrix (Fin d) (Fin d) ℂ) := by
      have h := (smul_right_injective _ hc) (by simpa [refStateU] using hgV)
      funext l; ext a b
      have := congrArg (fun x : Space m d => x (l, a, b)) h
      simpa [ofBlocks] using this
    have := signed_eq_smul_refStateU hm _
      (signed_mem_unitary i (linkU g) (by rw [hlink]; exact fun l => (V l).2) )
      (signed_prod i _ (by rw [hlink]; exact hV))
    simpa [revStateU] using this

/-- An operator on `k` copies that annihilates `ψ₀(g)^{⊗k}` for every `g ∈ U(d)^m` annihilates
`ψᵢ(g)^{⊗k}` for every `g ∈ SU(d)^m` and every link `i`. -/
theorem apply_tpow_revState_eq_zero_of_unitary (E : Op m d k)
    (hE : ∀ g : UFrames m d, E (tpow k (refStateU g)) = 0) (i : Fin m) (g : Frames m d) :
    E (tpow k (revState i g)) = 0 := by
  obtain ⟨c, g', -, h⟩ := revState_eq_smul_refStateU i g
  rw [h, tpow_smul, map_smul, hE, smul_zero]

/-- The same for reversed loops in unitary frames. -/
theorem apply_tpow_revStateU_eq_zero_of_unitary (E : Op m d k)
    (hE : ∀ g : UFrames m d, E (tpow k (refStateU g)) = 0) (i : Fin m) (g : UFrames m d) :
    E (tpow k (revStateU i g)) = 0 := by
  obtain ⟨c, g', -, h⟩ := revStateU_eq_smul_refStateU i g
  rw [h, tpow_smul, map_smul, hE, smul_zero]

/-- The unrestricted-unitary case. With frames in `U(d)^m`, a `k`-copy operator that annihilates every
reference state `ψ₀(g)^{⊗k}`, `g ∈ U(d)^m`, has detection probability zero on every reversed loop
`ψᵢ(g)`, for frames in `SU(d)^m` and in `U(d)^m`. -/
theorem unitary_frames_detectionProbability_eq_zero (E : Op m d k)
    (hE : ∀ g : UFrames m d, E (tpow k (refStateU g)) = 0) (i : Fin m) :
    (∀ g : Frames m d, detectionProbability E (revState i g) = 0) ∧
      ∀ g : UFrames m d, detectionProbability E (revStateU i g) = 0 := by
  refine ⟨fun g => ?_, fun g => ?_⟩
  · simp [detectionProbability, apply_tpow_revState_eq_zero_of_unitary E hE i g]
  · simp [detectionProbability, apply_tpow_revStateU_eq_zero_of_unitary E hE i g]

/-- The unrestricted-unitary case: with frames in `U(d)^m`, no unambiguous test on any number of copies has
positive power. An operator annihilating every `ψ₀(g)^{⊗k}`, `g ∈ U(d)^m`, has power zero, both
for the power of `def:routes:test` (an infimum over `SU(d)^m`) and for the infimum over `U(d)^m`. -/
theorem unitary_frames_power_zero (E : Op m d k)
    (hE : ∀ g : UFrames m d, E (tpow k (refStateU g)) = 0) :
    power E = 0 ∧ (⨅ g : UFrames m d, ⨅ i : Fin m, detectionProbability E (revStateU i g)) = 0 := by
  have h1 := fun i => (unitary_frames_detectionProbability_eq_zero E hE i).1
  have h2 := fun i => (unitary_frames_detectionProbability_eq_zero E hE i).2
  refine ⟨?_, ?_⟩
  · simp only [power, fun g i => h1 i g]
    simp
  · simp only [fun g i => h2 i g]
    simp

/-- The zero test is unambiguous. -/
example : IsTest (0 : Op m d k) ∧ ∀ g : UFrames m d, (0 : Op m d k) (tpow k (refStateU g)) = 0 :=
  ⟨⟨le_rfl, (symProj_nonneg_le_one k).1⟩, fun _ => rfl⟩

end QuantumLoops.Loops
