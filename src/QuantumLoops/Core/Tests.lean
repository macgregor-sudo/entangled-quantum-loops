/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Core.Frames
public import QuantumLoops.Core.Forms
public import QuantumLoops.Tools.PositiveKernel

/-!
# Tests, power and `p*`: bounds and junk-value guards

The statement file defines tests (`0 ≤ E ≤ symProj`), detection probability, unambiguous tests,
power (an infimum over frames and links) and `p*⁽ᵏ⁾(m,d)` (a supremum over unambiguous tests) as
real infima and suprema, which Lean totalizes. This file proves the guards that make those
definitions mean what `def:routes:test` says: detection probabilities of tests lie in
`[0, ‖x‖^{2k}]`, the zero test is unambiguous, the power of a test lies in `[0, 1]` and is the
greatest lower bound of its detection probabilities on reversed loops, and `p*` is the least upper
bound of the powers of unambiguous tests, in `[0, 1]`.

## Main results

* `detectionProbability_nonneg`, `detectionProbability_le`, `detectionProbability_le_one`.
* `isTest_starProjection`, `isTest_formProj`, `IsTest.symProj_comp`, `IsTest.comp_symProj`.
* `isUnambiguous_zero`, `frames_nonempty`.
* `power_nonneg`, `power_le_one`, `power_le_detectionProbability`, `le_power`, `power_eq_of_forall`.
* `bddAbove_power`, `le_pStar`, `pStar_le`, `pStar_nonneg`, `pStar_le_one`.
* `mem_unambSpace_iff`, `unambSpace_le_symSub`, with the helper `mem_orthogonal_span_range_iff`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate

open Challenge.EntangledLoops

namespace QuantumLoops.Core

variable {m d k : ℕ}

/-! ## Tests -/

/-- The orthogonal projector onto a subspace of `Symᵏ H` is a test. -/
theorem isTest_starProjection {K : Submodule ℂ (Copies m d k)} (hK : K ≤ symSub m d k) :
    IsTest K.starProjection := by
  exact ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.IsPositive.of_isStarProjection isStarProjection_starProjection),
    starProjection_le_symProj k hK⟩

/-- The projector `formProj F` onto the span of representing vectors of quadratic forms is a test. -/
theorem isTest_formProj {ι : Type} (F : ι → Space m d → ℂ) : IsTest (formProj F) := by
  exact isTest_starProjection (formSpan_le_symSub F)

/-- A test is self-adjoint. -/
theorem IsTest.isSelfAdjoint {E : Op m d k} (hE : IsTest E) : IsSelfAdjoint E := by
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hE.1).isSelfAdjoint

/-- A test satisfies `E ≤ 1`. -/
theorem IsTest.le_one {E : Op m d k} (hE : IsTest E) : E ≤ 1 := by
  exact hE.2.trans (symProj_nonneg_le_one k).2

/-- A test is supported on `Symᵏ H`: `symProj ∘ E = E`. -/
theorem IsTest.symProj_comp {E : Op m d k} (hE : IsTest E) : symProj m d k ∘L E = E := by
  exact QuantumLoops.Tools.starProjection_comp_of_le (symSub m d k) hE.1 hE.2

/-- A test is supported on `Symᵏ H`: `E ∘ symProj = E`. -/
theorem IsTest.comp_symProj {E : Op m d k} (hE : IsTest E) : E ∘L symProj m d k = E := by
  exact QuantumLoops.Tools.comp_starProjection_of_le (symSub m d k) hE.1 hE.2

/-! ## Detection probabilities -/

/-- Detection probabilities of a positive operator are nonnegative. -/
theorem detectionProbability_nonneg {E : Op m d k} (hE : 0 ≤ E) (x : Space m d) :
    0 ≤ detectionProbability E x := by
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hE).re_inner_nonneg_right _

/-- Detection probabilities of a test are at most `‖x‖^{2k}`. -/
theorem detectionProbability_le {E : Op m d k} (hE : IsTest E) (x : Space m d) :
    detectionProbability E x ≤ ‖x‖ ^ (2 * k) := by
  -- `⟨t, E t⟩ ≤ ⟨t, symProj t⟩ = ‖t‖² = ‖x‖^{2k}` for `t = x^{⊗k}`.
  have h := QuantumLoops.Tools.re_inner_le_of_le hE.2 (tpow k x)
  have e : (⟪tpow k x, tpow k x⟫_ℂ).re = ‖tpow k x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [symProj_tpow, e, norm_tpow, ← pow_mul, mul_comm] at h
  exact h

/-- On vectors of norm at most one, detection probabilities of a test are at most one. -/
theorem detectionProbability_le_one {E : Op m d k} (hE : IsTest E) {x : Space m d} (hx : ‖x‖ ≤ 1) :
    detectionProbability E x ≤ 1 := by
  exact (detectionProbability_le hE x).trans (pow_le_one₀ (norm_nonneg x) hx)

/-- The detection probability of an orthogonal projector is `‖P x^{⊗k}‖²`. -/
theorem detectionProbability_starProjection (K : Submodule ℂ (Copies m d k)) (x : Space m d) :
    detectionProbability K.starProjection x = ‖K.starProjection (tpow k x)‖ ^ 2 := by
  unfold detectionProbability
  rw [← K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem (tpow k x)),
    ← K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.mpr
      (K.starProjection_apply_mem (tpow k x))]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- For a positive `E`, zero detection probability at `x` means `E x^{⊗k} = 0` (the test annihilates
`x`). -/
theorem apply_tpow_eq_zero_iff {E : Op m d k} (hE : 0 ≤ E) (x : Space m d) :
    E (tpow k x) = 0 ↔ detectionProbability E x = 0 := by
  refine ⟨fun h => by simp [detectionProbability, h], fun h => ?_⟩
  exact QuantumLoops.Tools.apply_eq_zero_of_re_inner_eq_zero hE h

/-- An unambiguous test has detection probability zero on every reference state. -/
theorem IsUnambiguous.detectionProbability_refState {E : Op m d k} (hE : IsUnambiguous E)
    (g : Frames m d) : detectionProbability E (refState g) = 0 := by
  simp [detectionProbability, hE.2 g]

/-! ## Junk-value guards -/

/-- The set of frames is nonempty. -/
theorem frames_nonempty : Nonempty (Frames m d) := ⟨1⟩

/-- The zero operator is an unambiguous test (so `p*` is a supremum over a nonempty set). -/
theorem isUnambiguous_zero : IsUnambiguous (0 : Op m d k) := by
  exact ⟨⟨le_rfl, (symProj_nonneg_le_one k).1⟩, fun _ => rfl⟩

/-! ## Power -/

/-- The power of a positive operator is nonnegative. -/
theorem power_nonneg {E : Op m d k} (hE : 0 ≤ E) : 0 ≤ power E := by
  exact Real.iInf_nonneg fun g => Real.iInf_nonneg fun i => detectionProbability_nonneg hE _

/-- The power of a positive operator is at most its detection probability on each reversed loop
(the infimum is over a set bounded below by `0`). -/
theorem power_le_detectionProbability {E : Op m d k} (hE : 0 ≤ E) (g : Frames m d) (i : Fin m) :
    power E ≤ detectionProbability E (revState i g) := by
  have hb : BddBelow (Set.range fun g' : Frames m d =>
      ⨅ i' : Fin m, detectionProbability E (revState i' g')) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g', rfl⟩
    exact Real.iInf_nonneg fun i' => detectionProbability_nonneg hE _
  exact (ciInf_le hb g).trans (ciInf_le (Set.finite_range _).bddBelow i)

/-- The power of a test is at most one. -/
theorem power_le_one {E : Op m d k} (hE : IsTest E) : power E ≤ 1 := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · -- No links: every inner infimum is over the empty set, hence `0`.
    simp [power]
  · obtain ⟨i⟩ := hm
    exact (power_le_detectionProbability hE.1 1 i).trans
      (detectionProbability_le_one hE (norm_revState_le_one i 1))

/-- The power is the greatest lower bound: a lower bound for the detection probabilities on all
reversed loops is at most the power (there is at least one link). -/
theorem le_power (hm : 0 < m) {E : Op m d k} {c : ℝ}
    (h : ∀ (g : Frames m d) (i : Fin m), c ≤ detectionProbability E (revState i g)) :
    c ≤ power E := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact le_ciInf fun g => le_ciInf fun i => h g i

/-- If the detection probability is the same number `p` on every reversed loop, the power is `p`. -/
theorem power_eq_of_forall (hm : 0 < m) {E : Op m d k} {p : ℝ}
    (h : ∀ (g : Frames m d) (i : Fin m), detectionProbability E (revState i g) = p) :
    power E = p := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simp only [power, h, ciInf_const]

/-! ## The best power `p*` -/

/-- The powers of the unambiguous tests are bounded above (by one). -/
theorem bddAbove_power :
    BddAbove (Set.range fun E : {E : Op m d k // IsUnambiguous E} => power E.1) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨E, rfl⟩
  exact power_le_one E.2.1

/-- The power of an unambiguous test is at most `p*`. -/
theorem le_pStar {E : Op m d k} (hE : IsUnambiguous E) : power E ≤ pStar m d k := by
  exact le_ciSup (bddAbove_power (m := m) (d := d) (k := k)) ⟨E, hE⟩

/-- `p*` is the least upper bound of the powers of unambiguous tests. -/
theorem pStar_le {c : ℝ} (h : ∀ E : Op m d k, IsUnambiguous E → power E ≤ c) : pStar m d k ≤ c := by
  have : Nonempty {E : Op m d k // IsUnambiguous E} := ⟨⟨0, isUnambiguous_zero⟩⟩
  exact ciSup_le fun E => h E.1 E.2

/-- `0 ≤ p*`. -/
theorem pStar_nonneg : 0 ≤ pStar m d k := by
  exact (power_nonneg isUnambiguous_zero.1.1).trans (le_pStar isUnambiguous_zero)

/-- `p* ≤ 1`. -/
theorem pStar_le_one : pStar m d k ≤ 1 := by
  exact pStar_le fun _ hE => power_le_one hE.1

/-! ## The space `W⁽ᵏ⁾` -/

/-- A vector is orthogonal to the span of a family iff it is orthogonal to every member. -/
theorem mem_orthogonal_span_range_iff {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (f : ι → V) (v : V) :
    v ∈ (Submodule.span ℂ (Set.range f))ᗮ ↔ ∀ i, ⟪v, f i⟫_ℂ = 0 := by
  rw [Submodule.mem_orthogonal']
  refine ⟨fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩), fun h u hu => ?_⟩
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- `v ∈ W⁽ᵏ⁾` iff `v ∈ Symᵏ H` and its form vanishes on every reference state. -/
theorem mem_unambSpace_iff (v : Copies m d k) :
    v ∈ unambSpace m d k ↔ v ∈ symSub m d k ∧ ∀ g : Frames m d, ⟪v, tpow k (refState g)⟫_ℂ = 0 := by
  rw [unambSpace, Submodule.mem_inf, mem_orthogonal_span_range_iff]

/-- `W⁽ᵏ⁾ ⊆ Symᵏ H`. -/
theorem unambSpace_le_symSub : unambSpace m d k ≤ symSub m d k := inf_le_left

end QuantumLoops.Core
