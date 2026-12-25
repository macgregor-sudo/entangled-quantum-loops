/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Core.Tests

/-!
# Unambiguous tests and optimal tests

`lem:tests` of the paper. With `Π_W⁽ᵏ⁾` the orthogonal projector
onto `W⁽ᵏ⁾ = unambSpace m d k` (the vectors of `Symᵏ H` orthogonal to every `ψ₀(g)^{⊗k}`):

(a) a test is unambiguous iff `E ≤ Π_W⁽ᵏ⁾`;
(b) `Π_W⁽ᵏ⁾` is unambiguous and its detection probability on `revState i g` depends neither
    on `g` nor on `i`. Its value is `p*⁽ᵏ⁾(m,d) = ‖Π_W⁽ᵏ⁾ ψ₁(1)^{⊗k}‖²`.
(c) With `L` the span of the projected reversed states `Π_W (revState i g)^{⊗k}`
(`reversalSpan`), an unambiguous test has the largest power iff `Π_L ≤ E ≤ Π_W`, and then its
detection probability is `p*` on every reversed state. The paper states (c) for two
copies; it is stated here for every `k`, which contains that case.

Consequently `p*⁽ᵏ⁾ > 0` iff some degree-`k` form vanishes on every reference state and
not at `ψ₁(1)`. Here `ψ₁` denotes reversal of the first link, `revState ⟨0, hm⟩`.

## Main results

* `isUnambiguous_iff_le`, `isUnambiguous_iff`, `isUnambiguous_iff_range`, through
  `apply_mem_unambSpace_of_isUnambiguous` (an unambiguous test maps into `W⁽ᵏ⁾`).
* `copiesAction_mem_unambSpace`, `copiesShift_mem_unambSpace`, `commute_copiesAction_unambProj`,
  `commute_copiesShift_unambProj`: the symmetries used in (b).
* `isUnambiguous_unambProj`, `detectionProbability_unambProj_revState`.
* `detectionProbability_le_unambProj`, `power_unambProj`, `pStar_eq`,
  `pStar_eq_norm_sq`, `detectionProbability_unambProj_pos_iff`, `pStar_pos_iff`,
  `pStar_pos_iff_exists`, `pStar_pos_iff_form`.
* `reversalSpan`, `optimum_iff`, `optimum_detection`, `isUnambiguous_of_le_of_le`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate

open Challenge.EntangledLoops QuantumLoops.Core

namespace QuantumLoops.Loops

variable {m d k : ℕ}

/-! ## Helpers -/

/-- Each `ψ₀(g)^{⊗k}` is orthogonal to `W⁽ᵏ⁾`. -/
theorem tpow_refState_mem_orthogonal (g : Frames m d) :
    tpow k (refState g) ∈ (unambSpace m d k)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  exact ((mem_unambSpace_iff u).mp hu).2 g

/-- `Π_W⁽ᵏ⁾` annihilates each `ψ₀(g)^{⊗k}`. -/
theorem unambProj_tpow_refState (g : Frames m d) :
    (unambSpace m d k).starProjection (tpow k (refState g)) = 0 :=
  QuantumLoops.Tools.starProjection_apply_eq_zero_of_mem_orthogonal _
    (tpow_refState_mem_orthogonal g)

/-- An unambiguous test maps every vector into `W⁽ᵏ⁾`. -/
theorem apply_mem_unambSpace_of_isUnambiguous {E : Op m d k} (hE : IsUnambiguous E)
    (v : Copies m d k) :
    E v ∈ unambSpace m d k := by
  have hP : E.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hE.1.1
  rw [mem_unambSpace_iff]
  refine ⟨?_, fun g => ?_⟩
  · rw [← IsTest.symProj_comp hE.1, ContinuousLinearMap.comp_apply]
    exact (symSub m d k).starProjection_apply_mem _
  · rw [hP.inner_left_eq_inner_right, hE.2 g, inner_zero_right]

/-- A positive operator with range in a subspace `K` annihilates `Kᗮ`. -/
theorem apply_eq_zero_of_apply_mem {K : Submodule ℂ (Copies m d k)} {E : Op m d k} (hE : 0 ≤ E)
    (hR : ∀ v, E v ∈ K) {v : Copies m d k} (hv : v ∈ Kᗮ) : E v = 0 := by
  have hP : E.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hE
  rw [Submodule.mem_orthogonal] at hv
  have h1 : ⟪E (E v), v⟫_ℂ = 0 := hv _ (hR _)
  have h2 : ⟪E v, E v⟫_ℂ = 0 := by
    rw [hP.inner_left_eq_inner_right]
    exact inner_eq_zero_symm.mp h1
  exact inner_self_eq_zero.mp h2

/-! ## Unambiguous tests -/

/-- `lem:tests` (a): a test is unambiguous if and only if `E ≤ Π_W⁽ᵏ⁾`. -/
theorem isUnambiguous_iff_le (E : Op m d k) (hE : IsTest E) :
    IsUnambiguous E ↔ E ≤ (unambSpace m d k).starProjection := by
  constructor
  · -- An unambiguous test maps into `W⁽ᵏ⁾`, so it annihilates `W⁽ᵏ⁾ᗮ` and lies below `Π_W⁽ᵏ⁾`.
    intro h
    exact QuantumLoops.Tools.le_starProjection_of_apply_orthogonal _ hE.1 (IsTest.le_one hE)
      fun v hv => apply_eq_zero_of_apply_mem hE.1 (apply_mem_unambSpace_of_isUnambiguous h) hv
  · -- Below `Π_W⁽ᵏ⁾`, `E = E Π_W⁽ᵏ⁾`, and `Π_W⁽ᵏ⁾ ψ₀(g)^{⊗k} = 0`.
    intro h
    refine ⟨hE, fun g => ?_⟩
    rw [← QuantumLoops.Tools.comp_starProjection_of_le _ hE.1 h, ContinuousLinearMap.comp_apply,
      unambProj_tpow_refState, map_zero]

/-- `lem:tests` (a), without assuming a test: `E` is an unambiguous test if and only if
`0 ≤ E ≤ Π_W⁽ᵏ⁾`. -/
theorem isUnambiguous_iff (E : Op m d k) :
    IsUnambiguous E ↔ 0 ≤ E ∧ E ≤ (unambSpace m d k).starProjection := by
  constructor
  · intro h
    exact ⟨h.1.1, (isUnambiguous_iff_le E h.1).mp h⟩
  · rintro ⟨h0, h1⟩
    have hT : IsTest E := ⟨h0, h1.trans (starProjection_le_symProj k unambSpace_le_symSub)⟩
    exact (isUnambiguous_iff_le E hT).mpr h1

/-- A test is unambiguous if and only if its range lies in `W⁽ᵏ⁾`. -/
theorem isUnambiguous_iff_range (E : Op m d k) :
    IsUnambiguous E ↔ IsTest E ∧ ∀ v, E v ∈ unambSpace m d k := by
  constructor
  · intro h
    exact ⟨h.1, apply_mem_unambSpace_of_isUnambiguous h⟩
  · rintro ⟨hT, hR⟩
    exact (isUnambiguous_iff_le E hT).mpr
      (QuantumLoops.Tools.le_starProjection_of_apply_orthogonal _ hT.1 (IsTest.le_one hT)
        fun v hv => apply_eq_zero_of_apply_mem hT.1 hR hv)

/-! ## Symmetries of `W⁽ᵏ⁾` -/

/-- The frame action on `k` copies maps `W⁽ᵏ⁾` into itself. -/
theorem copiesAction_mem_unambSpace (g : Frames m d) {v : Copies m d k}
    (hv : v ∈ unambSpace m d k) : copiesAction k g v ∈ unambSpace m d k := by
  rw [mem_unambSpace_iff] at hv ⊢
  refine ⟨tmap_mem_symSub k _ hv.1, fun h => ?_⟩
  -- `ψ₀(h)^{⊗k} = g^{⊗k} ψ₀(g⁻¹h)^{⊗k}`, and `g^{⊗k}` is unitary.
  have : tpow k (refState h) = copiesAction k g (tpow k (refState (g⁻¹ * h))) := by
    rw [copiesAction_tpow, frameAction_refState, mul_inv_cancel_left]
  rw [this, ContinuousLinearMap.inner_map_map_of_mem_unitary (copiesAction_mem_unitary k g)]
  exact hv.2 _

/-- The cyclic shift on `k` copies maps `W⁽ᵏ⁾` into itself. -/
theorem copiesShift_mem_unambSpace {v : Copies m d k} (hv : v ∈ unambSpace m d k) :
    copiesShift k v ∈ unambSpace m d k := by
  rw [mem_unambSpace_iff] at hv ⊢
  refine ⟨tmap_mem_symSub k _ hv.1, fun h => ?_⟩
  -- `ψ₀(h)^{⊗k} = σ^{⊗k} ψ₀(h ∘ rot⁻¹)^{⊗k}`, and `σ^{⊗k}` is unitary.
  have : tpow k (refState h) = copiesShift k (tpow k (refState (h ∘ (finRotate m).symm))) := by
    rw [copiesShift_tpow, shiftMap_refState, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id]
  rw [this, ContinuousLinearMap.inner_map_map_of_mem_unitary (copiesShift_mem_unitary k)]
  exact hv.2 _

/-- The frame action on `k` copies commutes with `Π_W⁽ᵏ⁾`. -/
theorem commute_copiesAction_unambProj (g : Frames m d) :
    copiesAction k g ∘L (unambSpace m d k).starProjection =
      (unambSpace m d k).starProjection ∘L copiesAction k g := by
  exact QuantumLoops.Tools.comp_starProjection_comm_of_mapsTo _ (copiesAction_mem_unitary k g)
    fun _ hv => copiesAction_mem_unambSpace g hv

/-- The cyclic shift on `k` copies commutes with `Π_W⁽ᵏ⁾`. -/
theorem commute_copiesShift_unambProj :
    copiesShift k ∘L (unambSpace m d k).starProjection =
      (unambSpace m d k).starProjection ∘L copiesShift k := by
  exact QuantumLoops.Tools.comp_starProjection_comm_of_mapsTo _ (copiesShift_mem_unitary k)
    fun _ hv => copiesShift_mem_unambSpace hv

/-! ## The projector `Π_W⁽ᵏ⁾` -/

/-- `lem:tests` (a), applied to the projector: `Π_W⁽ᵏ⁾` is an unambiguous test. -/
theorem isUnambiguous_unambProj : IsUnambiguous (unambSpace m d k).starProjection := by
  exact (isUnambiguous_iff _).mpr ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.IsPositive.of_isStarProjection isStarProjection_starProjection), le_rfl⟩

/-- `lem:tests` (b), the detection probability of `Π_W⁽ᵏ⁾` on `revState i g` equals
its value on `ψ₁(1)`, for every frame `g` and every link `i`. -/
theorem detectionProbability_unambProj_revState (hm : 0 < m) (g : Frames m d) (i : Fin m) :
    detectionProbability (unambSpace m d k).starProjection (revState i g) =
      detectionProbability (unambSpace m d k).starProjection (revState ⟨0, hm⟩ 1) := by
  -- Frames: `(revState i g)^{⊗k} = g^{⊗k} (revState i 1)^{⊗k}` and `g^{⊗k}` commutes with `P`.
  have hframe : ∀ (g : Frames m d) (i : Fin m),
      detectionProbability (unambSpace m d k).starProjection (revState i g) =
        detectionProbability (unambSpace m d k).starProjection (revState i 1) := by
    intro g i
    rw [detectionProbability_starProjection, detectionProbability_starProjection,
      revState_eq_frameAction i g, ← copiesAction_tpow, ← ContinuousLinearMap.comp_apply,
      ← commute_copiesAction_unambProj, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.norm_map_of_mem_unitary (copiesAction_mem_unitary k g)]
  -- Links: the shift sends `revState (rot j) 1` to `revState j 1` and commutes with `P`.
  have hshift : ∀ j : Fin m,
      detectionProbability (unambSpace m d k).starProjection (revState (finRotate m j) 1) =
        detectionProbability (unambSpace m d k).starProjection (revState j 1) := by
    intro j
    have hj : revState j (1 : Frames m d) = shiftMap (revState (finRotate m j) 1) := by
      rw [shiftMap_revState, Equiv.symm_apply_apply, Pi.one_comp]
    rw [hj, detectionProbability_starProjection, detectionProbability_starProjection,
      ← copiesShift_tpow, ← ContinuousLinearMap.comp_apply,
      ← commute_copiesShift_unambProj, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.norm_map_of_mem_unitary (copiesShift_mem_unitary k)]
  -- Walk from link `0` to link `n` by repeated shifts.
  have hall : ∀ (n : ℕ) (hn : n < m),
      detectionProbability (unambSpace m d k).starProjection (revState ⟨n, hn⟩ 1) =
        detectionProbability (unambSpace m d k).starProjection (revState ⟨0, hm⟩ 1) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hrot : finRotate (m' + 1) ⟨n, by omega⟩ = ⟨n + 1, hn⟩ :=
        finRotate_of_lt (by omega : n < m')
      rw [← hrot, hshift, ih]
  rw [hframe g i]
  exact hall i.1 i.2

/-! ## The value of `p*⁽ᵏ⁾` -/

/-- Every unambiguous test detects at most as often as `Π_W⁽ᵏ⁾`, at every vector. -/
theorem detectionProbability_le_unambProj {E : Op m d k} (hE : IsUnambiguous E) (x : Space m d) :
    detectionProbability E x ≤ detectionProbability (unambSpace m d k).starProjection x := by
  exact QuantumLoops.Tools.re_inner_le_of_le ((isUnambiguous_iff_le E hE.1).mp hE) _

/-- The power of `Π_W⁽ᵏ⁾` is `p*⁽ᵏ⁾`: the supremum defining `p*` is attained. -/
theorem power_unambProj : power (unambSpace m d k).starProjection = pStar m d k := by
  refine le_antisymm (le_pStar isUnambiguous_unambProj) (pStar_le fun E hE => ?_)
  -- The power is monotone in the detection probabilities.
  unfold power
  refine ciInf_mono ?_ fun g =>
    ciInf_mono (Set.finite_range _).bddBelow fun i => detectionProbability_le_unambProj hE _
  refine ⟨0, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact Real.iInf_nonneg fun i => detectionProbability_nonneg hE.1.1 _

/-- `lem:tests` (b): `p*⁽ᵏ⁾(m,d)` is the detection probability of `Π_W⁽ᵏ⁾` on `ψ₁(1)`. -/
theorem pStar_eq (hm : 0 < m) :
    pStar m d k = detectionProbability (unambSpace m d k).starProjection (revState ⟨0, hm⟩ 1) := by
  rw [← power_unambProj]
  exact power_eq_of_forall hm fun g i => detectionProbability_unambProj_revState hm g i

/-- `lem:tests` (b): `p*⁽ᵏ⁾(m,d) = ‖Π_W⁽ᵏ⁾ ψ₁(1)^{⊗k}‖²`. -/
theorem pStar_eq_norm_sq (hm : 0 < m) :
    pStar m d k = ‖(unambSpace m d k).starProjection (tpow k (revState ⟨0, hm⟩ 1))‖ ^ 2 := by
  rw [pStar_eq hm, detectionProbability_starProjection]

/-- The projector `Π_W⁽ᵏ⁾` detects `x` with positive probability iff some vector of `W⁽ᵏ⁾` pairs
nontrivially with `x^{⊗k}`. -/
theorem detectionProbability_unambProj_pos_iff (x : Space m d) :
    0 < detectionProbability (unambSpace m d k).starProjection x ↔
      ∃ v ∈ unambSpace m d k, ⟪v, tpow k x⟫_ℂ ≠ 0 := by
  set W := unambSpace m d k
  set t := tpow k x
  rw [detectionProbability_starProjection]
  constructor
  · intro h
    refine ⟨W.starProjection t, W.starProjection_apply_mem t, fun h0 => ?_⟩
    have h1 : ⟪t, W.starProjection t⟫_ℂ = 0 := inner_eq_zero_symm.mp h0
    have h2 := detectionProbability_starProjection W x
    unfold detectionProbability at h2
    rw [h1, Complex.zero_re] at h2
    rw [← h2] at h
    exact lt_irrefl _ h
  · rintro ⟨v, hv, hne⟩
    by_contra hle
    have hsq : ‖W.starProjection t‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
    have hz : W.starProjection t = 0 :=
      norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq)
    have hker : t ∈ (W.starProjection : Copies m d k →ₗ[ℂ] Copies m d k).ker := hz
    rw [Submodule.ker_starProjection, Submodule.mem_orthogonal] at hker
    exact hne (hker v hv)

/-- `p*⁽ᵏ⁾ > 0` iff some vector of `W⁽ᵏ⁾` pairs nontrivially with `ψ₁(1)^{⊗k}`. -/
theorem pStar_pos_iff (hm : 0 < m) :
    0 < pStar m d k ↔ ∃ v ∈ unambSpace m d k, ⟪v, tpow k (revState ⟨0, hm⟩ 1)⟫_ℂ ≠ 0 := by
  rw [pStar_eq hm, detectionProbability_unambProj_pos_iff]

/-- `p*⁽ᵏ⁾ > 0` iff some vector of `W⁽ᵏ⁾` pairs nontrivially with some
`(revState i g)^{⊗k}`. -/
theorem pStar_pos_iff_exists :
    0 < pStar m d k ↔
      ∃ v ∈ unambSpace m d k, ∃ (g : Frames m d) (i : Fin m), ⟪v, tpow k (revState i g)⟫_ℂ ≠ 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- No links: the power of every operator is an infimum over the empty set, so `p* = 0`.
    have h0 : pStar 0 d k = 0 := by
      rw [← power_unambProj]
      simp [power]
    rw [h0]
    simp only [lt_irrefl, false_iff, not_exists, not_and]
    intro _ _ _ i
    exact i.elim0
  · rw [pStar_eq hm]
    constructor
    · intro h
      obtain ⟨v, hv, hne⟩ := (detectionProbability_unambProj_pos_iff _).mp h
      exact ⟨v, hv, 1, ⟨0, hm⟩, hne⟩
    · rintro ⟨v, hv, g, i, hne⟩
      rw [← detectionProbability_unambProj_revState hm g i]
      exact (detectionProbability_unambProj_pos_iff _).mpr ⟨v, hv, hne⟩

/-- A consequence of `lem:tests` (b): `p*⁽ᵏ⁾ > 0` iff some homogeneous polynomial of degree
`k` (a vector `v ∈ Symᵏ H`, the form `x ↦ ⟪v, x^{⊗k}⟫`) vanishes on every reference state and not at
`ψ₁(1)`. -/
theorem pStar_pos_iff_form (hm : 0 < m) :
    0 < pStar m d k ↔
      ∃ v ∈ symSub m d k, (∀ g : Frames m d, ⟪v, tpow k (refState g)⟫_ℂ = 0) ∧
        ⟪v, tpow k (revState ⟨0, hm⟩ 1)⟫_ℂ ≠ 0 := by
  rw [pStar_pos_iff hm]
  simp only [mem_unambSpace_iff, and_assoc]

/-! ## Optimal tests (`lem:tests`) -/

/-- The space `L ⊆ W⁽ᵏ⁾` of `lem:tests`: the span of the projected reversed states
`Π_W⁽ᵏ⁾ (revState i g)^{⊗k}` over all frames `g` and links `i`. -/
def reversalSpan (m d k : ℕ) : Submodule ℂ (Copies m d k) :=
  Submodule.span ℂ
    (Set.range fun p : Frames m d × Fin m =>
      (unambSpace m d k).starProjection (tpow k (revState p.2 p.1)))

/-- `L ⊆ W⁽ᵏ⁾`. -/
theorem reversalSpan_le_unambSpace : reversalSpan m d k ≤ unambSpace m d k := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, rfl⟩
  exact (unambSpace m d k).starProjection_apply_mem _

/-- `Π_L (revState i g)^{⊗k} = Π_W (revState i g)^{⊗k}`. -/
theorem reversalProj_revState (g : Frames m d) (i : Fin m) :
    (reversalSpan m d k).starProjection (tpow k (revState i g)) =
      (unambSpace m d k).starProjection (tpow k (revState i g)) := by
  -- `Π_W t ∈ L`, and `t − Π_W t ⊥ W ⊇ L`.
  exact Submodule.eq_starProjection_of_mem_orthogonal (Submodule.subset_span ⟨(g, i), rfl⟩)
    (Submodule.orthogonal_le reversalSpan_le_unambSpace
      ((unambSpace m d k).sub_starProjection_mem_orthogonal _))

/-- An operator with `Π_L ≤ E ≤ Π_W` is an unambiguous test. -/
theorem isUnambiguous_of_le_of_le {E : Op m d k} (h1 : (reversalSpan m d k).starProjection ≤ E)
    (h2 : E ≤ (unambSpace m d k).starProjection) : IsUnambiguous E := by
  refine (isUnambiguous_iff E).mpr ⟨le_trans ?_ h1, h2⟩
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.IsPositive.of_isStarProjection isStarProjection_starProjection)

/-- `lem:tests` (c), for any copy count: every test with `Π_L ≤ E ≤ Π_W` has detection probability
exactly `p*⁽ᵏ⁾` on every reversed state `revState i g`. -/
theorem optimum_detection (hm : 0 < m) {E : Op m d k} (h1 : (reversalSpan m d k).starProjection ≤ E)
    (h2 : E ≤ (unambSpace m d k).starProjection) (g : Frames m d) (i : Fin m) :
    detectionProbability E (revState i g) = pStar m d k := by
  have hE := isUnambiguous_of_le_of_le h1 h2
  have heq :
      detectionProbability (unambSpace m d k).starProjection (revState i g) = pStar m d k := by
    rw [pStar_eq hm, detectionProbability_unambProj_revState hm g i]
  apply le_antisymm
  · exact (detectionProbability_le_unambProj hE _).trans heq.le
  · -- `p* = ‖Π_W t‖² = ‖Π_L t‖² ≤ ⟨t, E t⟩`.
    rw [← heq, detectionProbability_starProjection, ← reversalProj_revState,
      ← detectionProbability_starProjection]
    exact QuantumLoops.Tools.re_inner_le_of_le h1 _

/-- `lem:tests`: an unambiguous test has the largest power `p*⁽ᵏ⁾` if and only if
`Π_L ≤ E ≤ Π_W`. -/
theorem optimum_iff (hm : 0 < m) (E : Op m d k) (hE : IsUnambiguous E) :
    power E = pStar m d k ↔
      (reversalSpan m d k).starProjection ≤ E ∧ E ≤ (unambSpace m d k).starProjection := by
  set P := (unambSpace m d k).starProjection with hPdef
  constructor
  · intro hp
    have h2 : E ≤ P := ((isUnambiguous_iff E).mp hE).2
    refine ⟨?_, h2⟩
    have h0 := hE.1.1
    have hD0 : 0 ≤ P - E := sub_nonneg.mpr h2
    -- `D = Π_W − E` has zero expectation, hence vanishes, on every `(revState i g)^{⊗k}`.
    have hDt : ∀ (g : Frames m d) (i : Fin m), (P - E) (tpow k (revState i g)) = 0 := by
      intro g i
      apply QuantumLoops.Tools.apply_eq_zero_of_re_inner_eq_zero hD0
      have hlow : pStar m d k ≤ detectionProbability E (revState i g) :=
        hp ▸ power_le_detectionProbability h0 g i
      have hup := detectionProbability_le_unambProj hE (revState i g)
      have heq : detectionProbability P (revState i g) = pStar m d k := by
        rw [pStar_eq hm, detectionProbability_unambProj_revState hm g i]
      unfold detectionProbability at hlow hup heq
      rw [sub_apply, inner_sub_right, Complex.sub_re]
      linarith
    have hEP : ∀ v, E (P v) = E v := fun v => by
      rw [← ContinuousLinearMap.comp_apply, QuantumLoops.Tools.comp_starProjection_of_le _ h0 h2]
    have hPP : ∀ v, P (P v) = P v := fun v =>
      (unambSpace m d k).starProjection_eq_self_iff.mpr
        ((unambSpace m d k).starProjection_apply_mem v)
    -- So `D` vanishes on the generators `Π_W (revState i g)^{⊗k}` of `L`, hence on `L`.
    have hDL : ∀ w ∈ reversalSpan m d k, (P - E) w = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨g, i⟩, rfl⟩ := hx
        have := hDt g i
        rw [sub_apply] at this ⊢
        rw [hPP, hEP]
        exact this
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, hx, smul_zero]
    -- `E` fixes every vector of `L ⊆ W`, so `Π_L ≤ E`.
    refine QuantumLoops.Tools.starProjection_le_of_apply_eq_self _ h0 ?_
    intro w hw
    have hwW : P w = w :=
      (unambSpace m d k).starProjection_eq_self_iff.mpr (reversalSpan_le_unambSpace hw)
    have := hDL w hw
    rw [sub_apply, hwW, sub_eq_zero] at this
    exact this.symm
  · rintro ⟨h1, h2⟩
    exact power_eq_of_forall hm fun g i => optimum_detection hm h1 h2 g i

/-- The optimal test is unique (equal to `Π_W`) when `L = W⁽ᵏ⁾`. -/
theorem optimum_unique (hm : 0 < m) (hL : reversalSpan m d k = unambSpace m d k) (E : Op m d k)
    (hE : IsUnambiguous E) : power E = pStar m d k ↔ E = (unambSpace m d k).starProjection := by
  constructor
  · intro hp
    obtain ⟨h1, h2⟩ := (optimum_iff hm E hE).mp hp
    rw [Submodule.starProjection_inj.mpr hL] at h1
    exact le_antisymm h2 h1
  · rintro rfl
    exact power_unambProj

end QuantumLoops.Loops
