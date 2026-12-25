/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Count.Diamond

/-!
# Networks: definitions, the criterion for unambiguous tests, the loop and the diamond

A network has `n` sites joined by `L` directed links,
each between two distinct sites, any two sites joined by at most one link in total (`Network`).
A link from site `s` to site `t` carries the block `U_s U_t†` of the frames `g = (U_s)`, and the
reference state `ψ₀(g)` has these blocks, normalized by `1/√(L d)` (`Network.refState`); for the
loop it is `refState g`. Reversing link `i` changes the sign of block `i` (`Network.revState`).
Tests, unambiguous tests, the power and the optimal power `p*` are defined as for the loop, with the
network's reference and reversed states (`Network.IsUnambiguous`, `Network.power`,
`Network.pStar`, `Network.unambSpace`).

The counterparts of `lem:tests` (a) and (b) allow the detection probability of `Π_W`
to depend on the reversed link:

* `Network.isUnambiguous_iff_le`: a test is unambiguous iff `E ≤ Π_W⁽ᵏ⁾`;
* `Network.isUnambiguous_unambProj`, `Network.detectionProbability_unambProj_revState`:
  `Π_W⁽ᵏ⁾` is unambiguous, and its detection probability on `N.revState i g` does not depend on `g`;
* `Network.power_unambProj`, `Network.pStar_eq`: `Π_W⁽ᵏ⁾` attains
  `p* = minᵢ ‖Π_W⁽ᵏ⁾ (N.revState i 1)^{⊗k}‖²`; `Network.pStar_pos_iff_form`: `p* > 0` iff for each
  link `i` some form of degree `k` vanishes on the reference states and not at `N.revState i 1`.

Instances. The loop of `m ≥ 3` sites, link `ℓ` from site `ℓ` to site `ℓ + 1`, is a network
(`loopNetwork`) whose reference states, reversed states, unambiguous tests, power, `W⁽ᵏ⁾` and `p*`
are those of `EntangledLoops.Definitions` (`loopNetwork_refState`, ..., `loopNetwork_pStar`).
The diamond of `QuantumLoops.Count.Diamond` is a network (`diamondNetwork`) with the same reference
and reversed states, unambiguous tests and power (`diamondNetwork_refState`, ...,
`diamondNetwork_power`), so it has `p* > 0` at two copies in every dimension
(`diamondNetwork_pStar_two_pos`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops QuantumLoops.Core QuantumLoops.Loops

namespace QuantumLoops.Count

/-- A network of `n` sites and `L` directed links. Link `l` runs from site `src l` to site
`tgt l`; these are distinct, and any two sites are joined by at most one link in total (in either
direction). -/
structure Network (n L : ℕ) where
  /-- The tail site of each link. -/
  src : Fin L → Fin n
  /-- The head site of each link. -/
  tgt : Fin L → Fin n
  /-- Each link joins two distinct sites. -/
  src_ne_tgt : ∀ l, src l ≠ tgt l
  /-- Two links joining the same two sites, in either direction, are equal. -/
  link_unique : ∀ l l', (src l = src l' ∧ tgt l = tgt l') ∨ (src l = tgt l' ∧ tgt l = src l') →
    l = l'

namespace Network

variable {n L d k : ℕ} (N : Network n L)

/-- Link `l` joins sites `s` and `t`, in one of the two directions. -/
def Joins (l : Fin L) (s t : Fin n) : Prop :=
  (N.src l = s ∧ N.tgt l = t) ∨ (N.src l = t ∧ N.tgt l = s)

/-- Link `l` lies on a cycle of length `c`: there are `c` distinct sites `v₀, …, v_{c−1}` and `c`
distinct links `e₀, …, e_{c−1}`, one of them `l`, with `e_j` joining `v_j` and `v_{j+1}` (indices
modulo `c`, links in either direction). -/
def OnCycle (c : ℕ) (l : Fin L) : Prop :=
  ∃ (v : Fin c → Fin n) (e : Fin c → Fin L), Function.Injective v ∧ Function.Injective e ∧
    (∃ j, e j = l) ∧ ∀ j, N.Joins (e j) (v j) (v (finRotate c j))

/-- The block `U_s U_t†` of a link from site `s` to site `t`. -/
def linkBlock (g : Frames n d) (l : Fin L) : Matrix (Fin d) (Fin d) ℂ :=
  (g (N.src l) : Matrix (Fin d) (Fin d) ℂ) * star (g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ)

/-- The reference state of the network, the link blocks normalized by `1/√(L d)`. -/
protected def refState (g : Frames n d) : Space L d :=
  ((Real.sqrt (L * d) : ℂ)⁻¹) • ofBlocks (N.linkBlock g)

/-- The reference state with link `i` reversed: the sign of block `i` changed. -/
protected def revState (i : Fin L) (g : Frames n d) : Space L d :=
  ((Real.sqrt (L * d) : ℂ)⁻¹) •
    ofBlocks (fun l => if l = i then -N.linkBlock g l else N.linkBlock g l)

/-- A `k`-copy test on the network is unambiguous if it annihilates every `ψ₀(g)^{⊗k}`. -/
protected def IsUnambiguous (E : Op L d k) : Prop :=
  IsTest E ∧ ∀ g : Frames n d, E (tpow k (N.refState g)) = 0

/-- The power of a test on the network: its least detection probability over all frames and all
reversed links. -/
protected def power (E : Op L d k) : ℝ :=
  ⨅ g : Frames n d, ⨅ i : Fin L, detectionProbability E (N.revState i g)

/-- `p*⁽ᵏ⁾` of the network: the supremum of the power over unambiguous `k`-copy tests. -/
protected def pStar (d k : ℕ) : ℝ :=
  ⨆ E : {E : Op L d k // N.IsUnambiguous E}, N.power E.1

/-- `W⁽ᵏ⁾` of the network: the part of `Symᵏ H` orthogonal to all `ψ₀(g)^{⊗k}`. -/
protected def unambSpace (d k : ℕ) : Submodule ℂ (Copies L d k) :=
  symSub L d k ⊓ (Submodule.span ℂ (Set.range fun g : Frames n d => tpow k (N.refState g)))ᗮ

/-! ## Helpers -/

/-- `v ∈ W⁽ᵏ⁾` of the network iff `v ∈ Symᵏ H` and its form vanishes on every reference state. -/
theorem mem_unambSpace_iff (v : Copies L d k) :
    v ∈ N.unambSpace d k ↔ v ∈ symSub L d k ∧ ∀ g : Frames n d, ⟪v, tpow k (N.refState g)⟫_ℂ = 0 := by
  rw [Network.unambSpace, Submodule.mem_inf, mem_orthogonal_span_range_iff]

/-- `W⁽ᵏ⁾ ⊆ Symᵏ H`. -/
theorem unambSpace_le_symSub : N.unambSpace d k ≤ symSub L d k := inf_le_left

/-- Each `ψ₀(g)^{⊗k}` is orthogonal to `W⁽ᵏ⁾`. -/
theorem tpow_refState_mem_orthogonal (g : Frames n d) :
    tpow k (N.refState g) ∈ (N.unambSpace d k)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  exact ((N.mem_unambSpace_iff u).mp hu).2 g

/-- An unambiguous test maps every vector into `W⁽ᵏ⁾`. -/
theorem apply_mem_unambSpace_of_isUnambiguous {E : Op L d k} (hE : N.IsUnambiguous E)
    (v : Copies L d k) : E v ∈ N.unambSpace d k := by
  have hP : E.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hE.1.1
  rw [mem_unambSpace_iff]
  refine ⟨?_, fun g => ?_⟩
  · rw [← IsTest.symProj_comp hE.1, ContinuousLinearMap.comp_apply]
    exact (symSub L d k).starProjection_apply_mem _
  · rw [hP.inner_left_eq_inner_right, hE.2 g, inner_zero_right]

/-! ## Unambiguous tests -/

/-- `lem:tests` (a) for networks. A test is unambiguous if and
only if `E ≤ Π_W⁽ᵏ⁾`. -/
theorem isUnambiguous_iff_le (E : Op L d k) (hE : IsTest E) :
    N.IsUnambiguous E ↔ E ≤ (N.unambSpace d k).starProjection := by
  constructor
  · -- An unambiguous test maps into `W⁽ᵏ⁾`, so it annihilates `W⁽ᵏ⁾ᗮ` and lies below `Π_W⁽ᵏ⁾`.
    intro h
    exact QuantumLoops.Tools.le_starProjection_of_apply_orthogonal _ hE.1 (IsTest.le_one hE)
      fun v hv => apply_eq_zero_of_apply_mem hE.1 (N.apply_mem_unambSpace_of_isUnambiguous h) hv
  · -- Below `Π_W⁽ᵏ⁾`, `E = E Π_W⁽ᵏ⁾`, and `Π_W⁽ᵏ⁾ ψ₀(g)^{⊗k} = 0`.
    intro h
    refine ⟨hE, fun g => ?_⟩
    rw [← QuantumLoops.Tools.comp_starProjection_of_le _ hE.1 h, ContinuousLinearMap.comp_apply,
      QuantumLoops.Tools.starProjection_apply_eq_zero_of_mem_orthogonal _
        (N.tpow_refState_mem_orthogonal g), map_zero]

/-! ## The frame action on a network -/

/-- The action of frames `g = (U_s)` on the Hilbert space of a network:
`(g·x)_ℓ = U_{src ℓ} x_ℓ U_{tgt ℓ}†`, a unitary operator. -/
protected def frameAction (g : Frames n d) : Space L d ≃ₗᵢ[ℂ] Space L d where
  toFun x := ofBlocks fun l =>
    (g (N.src l) : Matrix (Fin d) (Fin d) ℂ) * block x l *
      star (g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ)
  invFun x := ofBlocks fun l =>
    star (g (N.src l) : Matrix (Fin d) (Fin d) ℂ) * block x l *
      (g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ)
  map_add' x y := by
    apply Core.ext_block; intro l
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by
    apply Core.ext_block; intro l
    simp
  left_inv x := by
    apply Core.ext_block; intro l
    show star (g (N.src l) : Matrix (Fin d) (Fin d) ℂ) *
        ((g (N.src l) : Matrix (Fin d) (Fin d) ℂ) * block x l *
          star (g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ)) *
        (g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ) = block x l
    rw [show star (g (N.src l) : Matrix (Fin d) (Fin d) ℂ) *
          ((g (N.src l) : Matrix (Fin d) (Fin d) ℂ) * block x l *
            star (g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ)) *
          (g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ) =
        (star (g (N.src l) : Matrix (Fin d) (Fin d) ℂ) * g (N.src l)) * block x l *
          (star (g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ) * g (N.tgt l)) by
        simp only [Matrix.mul_assoc]]
    rw [Core.su_star_mul_self, Core.su_star_mul_self, Matrix.one_mul, Matrix.mul_one]
  right_inv x := by
    apply Core.ext_block; intro l
    show (g (N.src l) : Matrix (Fin d) (Fin d) ℂ) *
        (star (g (N.src l) : Matrix (Fin d) (Fin d) ℂ) * block x l *
          (g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ)) *
        star (g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ) = block x l
    rw [show (g (N.src l) : Matrix (Fin d) (Fin d) ℂ) *
          (star (g (N.src l) : Matrix (Fin d) (Fin d) ℂ) * block x l *
            (g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ)) *
          star (g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ) =
        ((g (N.src l) : Matrix (Fin d) (Fin d) ℂ) * star (g (N.src l) : Matrix (Fin d) (Fin d) ℂ)) *
          block x l * ((g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ) *
            star (g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ)) by
        simp only [Matrix.mul_assoc]]
    rw [Core.su_mul_star_self, Core.su_mul_star_self, Matrix.one_mul, Matrix.mul_one]
  norm_map' x := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, Core.inner_eq_sum_trace,
      Core.inner_eq_sum_trace x x]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    set U := (g (N.src l) : Matrix (Fin d) (Fin d) ℂ)
    set W := (g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ)
    have hU : Uᴴ * U = 1 := Core.su_star_mul_self _
    have hW : Wᴴ * W = 1 := Core.su_star_mul_self _
    show ((U * block x l * star W)ᴴ * (U * block x l * star W)).trace = _
    rw [Matrix.star_eq_conjTranspose W, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    rw [show W * ((block x l)ᴴ * Uᴴ) * (U * block x l * Wᴴ) =
        W * ((block x l)ᴴ * (Uᴴ * U) * block x l) * Wᴴ by simp only [Matrix.mul_assoc], hU,
      Matrix.mul_one, Matrix.trace_mul_cycle, hW, Matrix.one_mul]

/-- The blocks of `g·x`. -/
theorem block_frameAction (g : Frames n d) (x : Space L d) (l : Fin L) :
    block (N.frameAction g x) l =
      (g (N.src l) : Matrix (Fin d) (Fin d) ℂ) * block x l *
        star (g (N.tgt l) : Matrix (Fin d) (Fin d) ℂ) := rfl

/-- `g·ψ₀(h) = ψ₀(gh)`. -/
theorem frameAction_refState (g h : Frames n d) :
    N.frameAction g (N.refState h) = N.refState (g * h) := by
  unfold Network.refState
  rw [LinearIsometryEquiv.map_smul]
  congr 1
  apply Core.ext_block; intro l
  simp [block_frameAction, linkBlock, Matrix.mul_assoc, star_mul]

/-- `g·(N.revState i h) = N.revState i (gh)`. -/
theorem frameAction_revState (g h : Frames n d) (i : Fin L) :
    N.frameAction g (N.revState i h) = N.revState i (g * h) := by
  unfold Network.revState
  rw [LinearIsometryEquiv.map_smul]
  congr 1
  apply Core.ext_block; intro l
  simp only [block_frameAction, Core.block_ofBlocks]
  split_ifs <;> simp [linkBlock, Matrix.mul_assoc, star_mul]

/-- The frame action on `k` copies, `(g·)^{⊗k}`. -/
protected def copiesAction (k : ℕ) (g : Frames n d) : Op L d k :=
  tmap k (N.frameAction g).toLinearMap

/-- `(g·)^{⊗k} x^{⊗k} = (g·x)^{⊗k}`. -/
theorem copiesAction_tpow (g : Frames n d) (x : Space L d) :
    N.copiesAction k g (tpow k x) = tpow k (N.frameAction g x) :=
  tmap_tpow k _ x

/-- The action on `k` copies is unitary. -/
theorem copiesAction_mem_unitary (g : Frames n d) : N.copiesAction k g ∈ unitary (Op L d k) :=
  Core.tmap_mem_unitary k (N.frameAction g)

/-- The frame action on `k` copies maps `W⁽ᵏ⁾` into itself. -/
theorem copiesAction_mem_unambSpace (g : Frames n d) {v : Copies L d k}
    (hv : v ∈ N.unambSpace d k) : N.copiesAction k g v ∈ N.unambSpace d k := by
  rw [mem_unambSpace_iff] at hv ⊢
  refine ⟨tmap_mem_symSub k _ hv.1, fun h => ?_⟩
  -- `ψ₀(h)^{⊗k} = g^{⊗k} ψ₀(g⁻¹h)^{⊗k}`, and `g^{⊗k}` is unitary.
  have : tpow k (N.refState h) = N.copiesAction k g (tpow k (N.refState (g⁻¹ * h))) := by
    rw [copiesAction_tpow, frameAction_refState, mul_inv_cancel_left]
  rw [this, ContinuousLinearMap.inner_map_map_of_mem_unitary (N.copiesAction_mem_unitary g)]
  exact hv.2 _

/-! ## The projector `Π_W⁽ᵏ⁾` -/

/-- `lem:tests` (a) for networks, applied to the projector: `Π_W⁽ᵏ⁾` is an unambiguous test. -/
theorem isUnambiguous_unambProj : N.IsUnambiguous (N.unambSpace d k).starProjection :=
  (N.isUnambiguous_iff_le _ (isTest_starProjection N.unambSpace_le_symSub)).mpr le_rfl

/-- The detection probability of `Π_W⁽ᵏ⁾` on `N.revState i g` depends only on `i`. -/
theorem detectionProbability_unambProj_revState (g : Frames n d) (i : Fin L) :
    detectionProbability (N.unambSpace d k).starProjection (N.revState i g) =
      detectionProbability (N.unambSpace d k).starProjection (N.revState i 1) := by
  -- `g^{⊗k}` takes the tensor power at `1` to that at `g`, is unitary and commutes with `Π_W⁽ᵏ⁾`.
  have hU := N.copiesAction_mem_unitary (k := k) g
  have hcomm := QuantumLoops.Tools.comp_starProjection_comm_of_mapsTo (N.unambSpace d k) hU
    fun _ hv => N.copiesAction_mem_unambSpace g hv
  have hg : N.revState i g = N.frameAction g (N.revState i 1) := by
    rw [frameAction_revState, mul_one]
  rw [detectionProbability_starProjection, detectionProbability_starProjection, hg,
    ← copiesAction_tpow, ← ContinuousLinearMap.comp_apply,
    ← hcomm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.norm_map_of_mem_unitary hU]

/-! ## The value of `p*⁽ᵏ⁾` -/

/-- Every unambiguous test detects at most as often as `Π_W⁽ᵏ⁾`, at every vector. -/
theorem detectionProbability_le_unambProj {E : Op L d k} (hE : N.IsUnambiguous E)
    (x : Space L d) :
    detectionProbability E x ≤ detectionProbability (N.unambSpace d k).starProjection x :=
  QuantumLoops.Tools.re_inner_le_of_le ((N.isUnambiguous_iff_le E hE.1).mp hE) _

/-- The power of a positive operator is nonnegative-bounded: the inner infima are bounded below. -/
private theorem bddBelow_power {E : Op L d k} (hE : 0 ≤ E) :
    BddBelow (Set.range fun g : Frames n d => ⨅ i : Fin L, detectionProbability E (N.revState i g)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact Real.iInf_nonneg fun i => detectionProbability_nonneg hE _

/-- The power of an unambiguous test is at most that of `Π_W⁽ᵏ⁾`. -/
theorem power_le_power_unambProj {E : Op L d k} (hE : N.IsUnambiguous E) :
    N.power E ≤ N.power (N.unambSpace d k).starProjection := by
  unfold Network.power
  exact ciInf_mono (N.bddBelow_power hE.1.1) fun g =>
    ciInf_mono (Set.finite_range _).bddBelow fun i => N.detectionProbability_le_unambProj hE _

/-- The power of an unambiguous test is at most `p*`. -/
theorem le_pStar {E : Op L d k} (hE : N.IsUnambiguous E) : N.power E ≤ N.pStar d k := by
  refine le_ciSup (f := fun E : {E : Op L d k // N.IsUnambiguous E} => N.power E.1)
    ⟨N.power (N.unambSpace d k).starProjection, ?_⟩ ⟨E, hE⟩
  rintro _ ⟨E', rfl⟩
  exact N.power_le_power_unambProj E'.2

/-- The network version of `lem:tests` (b): the supremum defining `p*` is attained by `Π_W⁽ᵏ⁾`. -/
theorem power_unambProj : N.power (N.unambSpace d k).starProjection = N.pStar d k := by
  refine le_antisymm (N.le_pStar N.isUnambiguous_unambProj) ?_
  have : Nonempty {E : Op L d k // N.IsUnambiguous E} := ⟨⟨_, N.isUnambiguous_unambProj⟩⟩
  exact ciSup_le fun E => N.power_le_power_unambProj E.2

/-- The network version of `lem:tests` (b): `p*⁽ᵏ⁾ = minᵢ ‖Π_W⁽ᵏ⁾ (N.revState i 1)^{⊗k}‖²`. -/
theorem pStar_eq :
    N.pStar d k = ⨅ i : Fin L, ‖(N.unambSpace d k).starProjection (tpow k (N.revState i 1))‖ ^ 2 := by
  rw [← power_unambProj, Network.power]
  simp only [N.detectionProbability_unambProj_revState _ _, detectionProbability_starProjection]
  have : Nonempty (Frames n d) := ⟨1⟩
  exact ciInf_const

/-- The projector onto `K` detects `t` (`‖P t‖² > 0`) iff some vector of `K` pairs nontrivially
with `t`. -/
private theorem norm_starProjection_sq_pos_iff (K : Submodule ℂ (Copies L d k)) (t : Copies L d k) :
    0 < ‖K.starProjection t‖ ^ 2 ↔ ∃ v ∈ K, ⟪v, t⟫_ℂ ≠ 0 := by
  constructor
  · intro h
    refine ⟨K.starProjection t, K.starProjection_apply_mem t, fun h0 => ?_⟩
    have h1 : ⟪K.starProjection t, K.starProjection t⟫_ℂ = 0 := by
      rw [← K.inner_starProjection_left_eq_right,
        K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem t), h0]
    rw [inner_self_eq_zero] at h1
    rw [h1, norm_zero] at h
    norm_num at h
  · rintro ⟨v, hv, hne⟩
    by_contra hle
    have hsq : ‖K.starProjection t‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
    have hz : K.starProjection t = 0 :=
      norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq)
    have hker : t ∈ (K.starProjection : Copies L d k →ₗ[ℂ] Copies L d k).ker := hz
    rw [Submodule.ker_starProjection, Submodule.mem_orthogonal] at hker
    exact hne (hker v hv)

/-- Positive power on a network requires, for each link `i`, a form of degree `k` that vanishes
on the reference states and not at `N.revState i 1`; and this suffices. (A network with no link has
`p* = 0`, so `0 < L` is assumed.) -/
theorem pStar_pos_iff_form (hL : 0 < L) :
    0 < N.pStar d k ↔ ∀ i : Fin L,
      ∃ v ∈ symSub L d k, (∀ g : Frames n d, ⟪v, tpow k (N.refState g)⟫_ℂ = 0) ∧
        ⟪v, tpow k (N.revState i 1)⟫_ℂ ≠ 0 := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hi : ∀ i : Fin L, (0 < ‖(N.unambSpace d k).starProjection (tpow k (N.revState i 1))‖ ^ 2 ↔
      ∃ v ∈ symSub L d k, (∀ g : Frames n d, ⟪v, tpow k (N.refState g)⟫_ℂ = 0) ∧
        ⟪v, tpow k (N.revState i 1)⟫_ℂ ≠ 0) := by
    intro i
    rw [norm_starProjection_sq_pos_iff]
    simp only [mem_unambSpace_iff, and_assoc]
  rw [pStar_eq]
  constructor
  · intro h i
    exact (hi i).mp (h.trans_le (ciInf_le (Set.finite_range _).bddBelow i))
  · intro h
    obtain ⟨i, hi'⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin L =>
      ‖(N.unambSpace d k).starProjection (tpow k (N.revState i 1))‖ ^ 2)
    rw [← hi']
    exact (hi i).mpr (h i)

end Network

/-! ## The loop is a network -/

/-- The loop of `m ≥ 3` sites as a network: link `ℓ` runs from site `ℓ` to site `ℓ + 1`. -/
def loopNetwork (m : ℕ) (hm : 3 ≤ m) : Network m m where
  src := id
  tgt := finRotate m
  src_ne_tgt l := (finRotate_apply_ne_self (by omega) l).symm
  link_unique := by
    rintro l l' (⟨h1, -⟩ | ⟨h1, h2⟩)
    · exact h1
    · exfalso
      simp only [id] at h1
      subst h1
      exact Count.finRotate_finRotate_ne hm _ h2

section Loop

variable {m d k : ℕ} (hm : 3 ≤ m)

/-- The reference states of the loop network are those of the loop. -/
theorem loopNetwork_refState (g : Frames m d) : (loopNetwork m hm).refState g = refState g :=
  rfl

/-- The reversed states of the loop network are those of the loop. -/
theorem loopNetwork_revState (i : Fin m) (g : Frames m d) :
    (loopNetwork m hm).revState i g = revState i g :=
  rfl

/-- The unambiguous tests of the loop network are those of the loop. -/
theorem loopNetwork_isUnambiguous_iff (E : Op m d k) :
    (loopNetwork m hm).IsUnambiguous E ↔ IsUnambiguous E :=
  Iff.rfl

/-- The power on the loop network is the power on the loop. -/
theorem loopNetwork_power (E : Op m d k) : (loopNetwork m hm).power E = power E :=
  rfl

/-- `W⁽ᵏ⁾` of the loop network is `W⁽ᵏ⁾` of the loop. -/
theorem loopNetwork_unambSpace : (loopNetwork m hm).unambSpace d k = unambSpace m d k :=
  rfl

/-- `p*` of the loop network is `p*` of the loop. -/
theorem loopNetwork_pStar : (loopNetwork m hm).pStar d k = pStar m d k :=
  rfl

end Loop

/-! ## The diamond is a network -/

/-- The diamond as a network: sites `u, a, b, v = 0, 1, 2, 3`, links `u → a`, `a → v`, `u → b`,
`b → v`. -/
def diamondNetwork : Network 4 4 where
  src := diamondSrc
  tgt := diamondTgt
  src_ne_tgt := by decide
  link_unique := by decide

section Diamond

variable {d : ℕ}

/-- The reference states of the diamond network are those of `QuantumLoops.Count.Diamond`. -/
theorem diamondNetwork_refState (g : Frames 4 d) :
    diamondNetwork.refState g = diamondRef (frameMats g) := by
  simp only [Network.refState, diamondRef, Nat.cast_ofNat]
  rfl

/-- The reversed states of the diamond network are those of `QuantumLoops.Count.Diamond`. -/
theorem diamondNetwork_revState (i : Fin 4) (g : Frames 4 d) :
    diamondNetwork.revState i g = diamondRev i (frameMats g) := by
  simp only [Network.revState, diamondRev, Nat.cast_ofNat]
  rfl

/-- The unambiguous tests of the diamond network are those of `QuantumLoops.Count.Diamond`. -/
theorem diamondNetwork_isUnambiguous_iff (E : Op 4 d 2) :
    diamondNetwork.IsUnambiguous E ↔ IsDiamondUnambiguous E := by
  simp only [Network.IsUnambiguous, IsDiamondUnambiguous, diamondNetwork_refState]

/-- The power on the diamond network is `diamondPower`. -/
theorem diamondNetwork_power (E : Op 4 d 2) : diamondNetwork.power E = diamondPower E := by
  simp only [Network.power, diamondPower, diamondNetwork_revState]

/-- The two-path diamond example: the diamond has an unambiguous two-copy test of positive power, so
`p* > 0`, in every dimension `d ≥ 1`. -/
theorem diamondNetwork_pStar_two_pos (hd : 1 ≤ d) : 0 < diamondNetwork.pStar d 2 := by
  obtain ⟨E, hE, hpos⟩ := exists_diamond_unambiguous_power_pos hd
  rw [← diamondNetwork_isUnambiguous_iff] at hE
  rw [← diamondNetwork_power] at hpos
  exact hpos.trans_le (diamondNetwork.le_pStar hE)

end Diamond

end QuantumLoops.Count
