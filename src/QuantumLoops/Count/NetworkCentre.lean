/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Count.Network

/-!
# Networks: counting links, and the localization to short cycles

A necessary condition for detecting a reversed link in a network.

The centre of the frame group `SU(d)^n` of a network consists of the tuples `(ζ_s I)` with each
`ζ_s` a `d`-th root of unity, parametrized as in `QuantumLoops.Tools.CentralFourier` by
`a : Fin n → ZMod d`, `ζ_s = e(a_s)`. It multiplies the block of a link from `s` to `t` by
`ζ_s/ζ_t`, so a monomial with link-count vector `c` by the character
`χ_c(ζ) = ∏_ℓ (ζ_{src ℓ}/ζ_{tgt ℓ})^{c_ℓ}` (`Network.centralChar`). Writing `w = c − c'`,
`χ_c = χ_{c'}` iff at each site the sum of `w_ℓ` over outgoing links minus the sum over incoming
links is `0` modulo `d` (`Network.char_eq_iff`). The central character degree count carries over with this
congruence (`Network.count_centre`).

At two copies the links with `w_ℓ ≢ 0 (mod d)` include the reversed link `i`, are at most four, and
meet every site they touch at least twice (`Network.exists_localizing_links`); such a set of links
in a network contains a triangle or a four-cycle through `i` (`Network.onCycle_of_two_touches`).
Hence if link `i` lies on no cycle of length three or four, no unambiguous two-copy test detects its
reversal (`Network.detectionProbability_eq_zero_of_not_onCycle`).

## References

Orthogonality of the characters of a finite abelian group (Frobenius, 1896); in Mathlib,
`AddChar.sum_mulShift` and `ZMod.isPrimitive_stdAddChar`, used through
`QuantumLoops.Tools.sum_stdAddChar_sum_mul`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops QuantumLoops.Core QuantumLoops.Loops QuantumLoops.Tools

namespace QuantumLoops.Count.Network

variable {n L d k : ℕ} (N : Network n L)

/-- Link `l` touches site `s`: `s` is its tail or its head. -/
def Touches (l : Fin L) (s : Fin n) : Prop := N.src l = s ∨ N.tgt l = s

/-- The character `χ_c(ζ) = ∏_ℓ (ζ_{src ℓ}/ζ_{tgt ℓ})^{c_ℓ}` of the centre `μ_d^n` attached to a
link-count vector `c`, at `ζ_s = e(a_s)`. -/
def centralChar (d : ℕ) [NeZero d] (c : Fin L → ℕ) (a : Fin n → ZMod d) : ℂ :=
  ∏ l, (ZMod.stdAddChar (a (N.src l)) / ZMod.stdAddChar (a (N.tgt l))) ^ c l

/-- The net flow of an integer vector `w` on the links at site `s`: the sum over outgoing links
minus the sum over incoming links. -/
def siteFlow (w : Fin L → ℤ) (s : Fin n) : ℤ :=
  ∑ l, (if N.src l = s then w l else 0) - ∑ l, (if N.tgt l = s then w l else 0)

/-! ## Site keys and characters -/

/-- The key of a link-count vector `c` at site `s`, in `ZMod d`: the sum of `c_ℓ` over outgoing
links minus the sum over incoming links. The character `χ_c` is `a ↦ e(∑_s a_s κ_s)`. -/
def siteKey (d : ℕ) (c : Fin L → ℕ) (s : Fin n) : ZMod d :=
  ∑ l, (if N.src l = s then (c l : ZMod d) else 0) - ∑ l, (if N.tgt l = s then (c l : ZMod d) else 0)

/-- The phase exponent `a_{src ℓ} − a_{tgt ℓ}` by which the central element `a` multiplies the
block of link `ℓ`. -/
def linkPhase (a : Fin n → ZMod d) (l : Fin L) : ZMod d := a (N.src l) - a (N.tgt l)

/-- Summation by parts on the network: `∑_ℓ c_ℓ (a_{src ℓ} − a_{tgt ℓ}) = ∑_s a_s κ_s`. -/
theorem sum_mul_linkPhase (a : Fin n → ZMod d) (c : Fin L → ℕ) :
    ∑ l, (c l : ZMod d) * N.linkPhase a l = ∑ s, a s * N.siteKey d c s := by
  simp only [linkPhase, siteKey, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite,
    mul_zero]
  rw [Finset.sum_comm (f := fun s l => if N.src l = s then a s * (c l : ZMod d) else 0),
    Finset.sum_comm (f := fun s l => if N.tgt l = s then a s * (c l : ZMod d) else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1 <;> exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- `χ_c(a) = e(∑_s a_s κ_s)` with `κ = siteKey d c`. -/
theorem centralChar_eq [NeZero d] (c : Fin L → ℕ) (a : Fin n → ZMod d) :
    N.centralChar d c a = ZMod.stdAddChar (∑ s, a s * N.siteKey d c s) := by
  unfold centralChar
  simp_rw [← AddChar.map_sub_eq_div, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  rw [← stdAddChar_sum, ← sum_mul_linkPhase]
  rfl

/-- The key difference is the net flow of `w = c − c'`, read in `ZMod d`. -/
theorem siteKey_sub (c c' : Fin L → ℕ) (s : Fin n) :
    N.siteKey d c s - N.siteKey d c' s =
      ((N.siteFlow (fun l => (c l : ℤ) - c' l) s : ℤ) : ZMod d) := by
  simp only [siteKey, siteFlow]
  push_cast
  have h1 : ∀ (p : Fin L → Prop) [DecidablePred p],
      ∑ l, (if p l then ((c l : ZMod d) - c' l) else 0) =
        ∑ l, (if p l then (c l : ZMod d) else 0) - ∑ l, (if p l then (c' l : ZMod d) else 0) := by
    intro p _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
  rw [h1, h1]
  ring

/-- Two keys agree iff the net flow of `w = c − c'` at every site is `0` modulo `d`. -/
theorem siteKey_eq_iff (c c' : Fin L → ℕ) :
    N.siteKey d c = N.siteKey d c' ↔
      ∀ s : Fin n, N.siteFlow (fun l => (c l : ℤ) - c' l) s ≡ 0 [ZMOD d] := by
  rw [funext_iff]
  refine forall_congr' fun s => ?_
  rw [← sub_eq_zero, siteKey_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.modEq_zero_iff_dvd]

/-- The central character degree count for a network. `χ_c = χ_{c'}` iff at each site
the sum of `w_ℓ = c_ℓ − c'_ℓ` over outgoing links minus the sum over incoming links is `0` modulo
`d`. -/
theorem char_eq_iff [NeZero d] (c c' : Fin L → ℕ) :
    N.centralChar d c = N.centralChar d c' ↔
      ∀ s : Fin n, N.siteFlow (fun l => (c l : ℤ) - c' l) s ≡ 0 [ZMOD d] := by
  rw [← siteKey_eq_iff]
  constructor
  · intro h
    funext s
    -- evaluate at the central element with `1` at site `s` and `0` elsewhere
    have h1 := congrFun h (Pi.single s 1)
    simp only [centralChar_eq] at h1
    simpa [Pi.single_apply] using ZMod.injective_stdAddChar h1
  · intro h
    funext a
    simp [centralChar_eq, h]

/-! ## The centre acting on a network -/

/-- The central element `a` acting on the network: block `ℓ` is multiplied by
`e(a_{src ℓ} − a_{tgt ℓ})`. -/
def centralAct [NeZero d] (a : Fin n → ZMod d) (x : Space L d) : Space L d :=
  WithLp.toLp 2 fun p => ZMod.stdAddChar (N.linkPhase a p.1) * x p

/-- The link blocks of `ζ g` are those of `g` times `e(a_{src ℓ} − a_{tgt ℓ})`. -/
theorem linkBlock_centralFrame_mul [NeZero d] (a : Fin n → ZMod d) (g : Frames n d) (l : Fin L) :
    N.linkBlock (centralFrame a * g) l = (ZMod.stdAddChar (N.linkPhase a l) : ℂ) • N.linkBlock g l := by
  simp only [linkBlock, centralFrame, Pi.mul_apply, Submonoid.coe_mul]
  rw [linkPhase, sub_eq_add_neg, AddChar.map_add_eq_mul, ← star_stdAddChar]
  simp only [smul_mul_assoc, one_mul, mul_smul_comm, star_smul, smul_smul, mul_comm]

/-- The centre preserves the reference states of the network: `ψ₀(ζ g) = ζ · ψ₀(g)`. -/
theorem centralAct_refState [NeZero d] (a : Fin n → ZMod d) (g : Frames n d) :
    N.centralAct a (N.refState g) = N.refState (centralFrame a * g) := by
  ext p
  simp only [centralAct, Network.refState, ofBlocks, linkBlock_centralFrame_mul, PiLp.toLp_apply,
    PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The scalar `e(∑_s a_s κ_s)` by which `a` multiplies coordinate `ι` of `k` copies. -/
def copiesScalar [NeZero d] (a : Fin n → ZMod d) (ι : Fin k → Idx L d) : ℂ :=
  ZMod.stdAddChar (∑ s, a s * N.siteKey d (linkCount ι) s)

/-- The central element `a` acting on `k` copies, coordinatewise by `copiesScalar a`. -/
def copiesAct [NeZero d] (a : Fin n → ZMod d) : Copies L d k →ₗ[ℂ] Copies L d k where
  toFun v := WithLp.toLp 2 fun ι => N.copiesScalar a ι * v ι
  map_add' v w := by
    ext ι
    simp [mul_add]
  map_smul' c v := by
    ext ι
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The central action on `k` copies is the `k`-th tensor power of the action on `H`. -/
theorem copiesAct_tpow [NeZero d] (a : Fin n → ZMod d) (x : Space L d) :
    N.copiesAct a (tpow k x) = tpow k (N.centralAct a x) := by
  ext ι
  simp only [copiesAct, LinearMap.coe_mk, AddHom.coe_mk, tpow, centralAct, PiLp.toLp_apply]
  rw [Finset.prod_mul_distrib, copiesScalar, ← sum_mul_linkPhase, ← stdAddChar_sum,
    sum_comp_eq_sum_linkCount_mul]

/-- The adjoint of the action of `a` is the action of `-a`. -/
theorem inner_copiesAct [NeZero d] (a : Fin n → ZMod d) (u v : Copies L d k) :
    ⟪N.copiesAct (-a) u, v⟫_ℂ = ⟪u, N.copiesAct a v⟫_ℂ := by
  simp only [copiesAct, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
    copiesScalar]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [map_mul]
  have h : (starRingEnd ℂ) (ZMod.stdAddChar (∑ s, (-a) s * N.siteKey d (linkCount ι) s)) =
      ZMod.stdAddChar (∑ s, a s * N.siteKey d (linkCount ι) s) := by
    rw [← Complex.star_def, star_stdAddChar]
    simp [Finset.sum_neg_distrib]
  rw [h]
  ring

/-- The coordinate projection onto the monomials of key `κ`. -/
def classProj (κ : Fin n → ZMod d) (v : Copies L d k) : Copies L d k :=
  WithLp.toLp 2 fun ι => if N.siteKey d (linkCount ι) = κ then v ι else 0

/-- The class projection is the character average `d^{-n} ∑_a e(-∑_s a_s κ_s) (a · v)`. -/
theorem classProj_eq_sum [NeZero d] (κ : Fin n → ZMod d) (v : Copies L d k) :
    N.classProj κ v = ((d : ℂ) ^ n)⁻¹ •
      ∑ a : Fin n → ZMod d, ZMod.stdAddChar (-∑ s, a s * κ s) • N.copiesAct a v := by
  ext ι
  simp only [classProj, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply, copiesAct, LinearMap.coe_mk, AddHom.coe_mk, copiesScalar]
  have h : ∀ a : Fin n → ZMod d,
      (ZMod.stdAddChar (-∑ s, a s * κ s) : ℂ) *
          (ZMod.stdAddChar (∑ s, a s * N.siteKey d (linkCount ι) s) * v ι) =
        ZMod.stdAddChar (∑ s, a s * (N.siteKey d (linkCount ι) - κ) s) * v ι := by
    intro a
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.sum_mul, sum_stdAddChar_sum_mul]
  by_cases h1 : N.siteKey d (linkCount ι) = κ
  · have hd : ((d : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne d))
    simp [h1, hd]
  · simp [h1, sub_eq_zero]

/-- The span of the network's reference states `ψ₀(g)^{⊗k}`. -/
abbrev refSpan (d k : ℕ) : Submodule ℂ (Copies L d k) :=
  Submodule.span ℂ (Set.range fun g : Frames n d => tpow k (N.refState g))

/-- The centre preserves the span of the reference states. -/
theorem copiesAct_mem_refSpan [NeZero d] (a : Fin n → ZMod d) {v : Copies L d k}
    (hv : v ∈ N.refSpan d k) : N.copiesAct a v ∈ N.refSpan d k := by
  refine (Submodule.span_le.mpr ?_ : N.refSpan d k ≤ (N.refSpan d k).comap (N.copiesAct a)) hv
  rintro _ ⟨g, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, copiesAct_tpow, centralAct_refState]
  exact Submodule.subset_span ⟨_, rfl⟩

/-- Class projections preserve the orthogonal complement of the reference states. -/
theorem classProj_mem_refPerp [NeZero d] (κ : Fin n → ZMod d) {v : Copies L d k}
    (hv : v ∈ (N.refSpan d k)ᗮ) : N.classProj κ v ∈ (N.refSpan d k)ᗮ := by
  have hS : ∀ a : Fin n → ZMod d, ∀ w ∈ (N.refSpan d k)ᗮ, N.copiesAct a w ∈ (N.refSpan d k)ᗮ := by
    intro a w hw
    rw [Submodule.mem_orthogonal] at hw ⊢
    intro u hu
    rw [← inner_copiesAct]
    exact hw _ (N.copiesAct_mem_refSpan (-a) hu)
  rw [classProj_eq_sum]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hS a v hv))

/-- Reversing link `i` multiplies coordinate `ι` of `ψ₀(g)^{⊗k}` by `(-1)^{c_i}`, where `c` is the
link-count vector of `ι`. -/
theorem tpow_revState_apply (i : Fin L) (g : Frames n d) (ι : Fin k → Idx L d) :
    tpow k (N.revState i g) ι = (-1) ^ linkCount ι i * tpow k (N.refState g) ι := by
  have h : ∀ p : Idx L d, N.revState i g p = (if p.1 = i then -1 else 1) * N.refState g p := by
    intro p
    by_cases hp : p.1 = i <;> simp [Network.revState, Network.refState, ofBlocks, hp]
  simp only [tpow, PiLp.toLp_apply]
  rw [Finset.prod_congr rfl (fun j _ => h (ι j)), Finset.prod_mul_distrib, Finset.prod_ite]
  simp [linkCount]

/-! ## The central character degree count for networks -/

/-- The splitting by central characters, contrapositive form, for a network. -/
theorem inner_revState_eq_zero_of_parity [NeZero d] {v : Copies L d k}
    (hv : ∀ g : Frames n d, ⟪v, tpow k (N.refState g)⟫_ℂ = 0) (i : Fin L)
    (hpar : ∀ ι ι' : Fin k → Idx L d, v ι ≠ 0 → v ι' ≠ 0 →
      N.siteKey d (linkCount ι) = N.siteKey d (linkCount ι') →
        Even (linkCount ι i + linkCount ι' i))
    (g : Frames n d) : ⟪v, tpow k (N.revState i g)⟫_ℂ = 0 := by
  classical
  have hvperp : v ∈ (N.refSpan d k)ᗮ := by
    rw [mem_orthogonal_span_range_iff]
    exact hv
  have hclass : ∀ κ, ⟪N.classProj κ v, tpow k (N.refState g)⟫_ℂ = 0 := fun κ =>
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp (N.classProj_mem_refPerp κ hvperp) _
      (Submodule.subset_span ⟨g, rfl⟩))
  -- the sign of the reversal on the support of each class
  let σ : (Fin n → ZMod d) → ℂ := fun κ =>
    if ∃ ι : Fin k → Idx L d, v ι ≠ 0 ∧ N.siteKey d (linkCount ι) = κ ∧ Odd (linkCount ι i)
    then -1 else 1
  have hσ : ∀ ι : Fin k → Idx L d, (starRingEnd ℂ) (v ι) * (-1) ^ linkCount ι i =
      σ (N.siteKey d (linkCount ι)) * (starRingEnd ℂ) (v ι) := by
    intro ι
    by_cases hv0 : v ι = 0
    · simp [hv0]
    by_cases ho : Odd (linkCount ι i)
    · have hex : ∃ ι' : Fin k → Idx L d, v ι' ≠ 0 ∧
          N.siteKey d (linkCount ι') = N.siteKey d (linkCount ι) ∧ Odd (linkCount ι' i) :=
        ⟨ι, hv0, rfl, ho⟩
      simp only [σ, hex, ↓reduceIte, ho.neg_one_pow]
      ring
    · have hnex : ¬∃ ι' : Fin k → Idx L d, v ι' ≠ 0 ∧
          N.siteKey d (linkCount ι') = N.siteKey d (linkCount ι) ∧ Odd (linkCount ι' i) := by
        rintro ⟨ι', h1, h2, h3⟩
        have he := hpar ι ι' hv0 h1 h2.symm
        rw [Nat.even_add] at he
        exact ho (Nat.not_even_iff_odd.mp (fun hev => Nat.not_even_iff_odd.mpr h3 (he.mp hev)))
      rw [Nat.not_odd_iff_even] at ho
      simp only [σ, hnex, ↓reduceIte, ho.neg_one_pow]
      ring
  -- group the pairing by key class
  calc ⟪v, tpow k (N.revState i g)⟫_ℂ
      = ∑ ι, σ (N.siteKey d (linkCount ι)) *
          ((starRingEnd ℂ) (v ι) * tpow k (N.refState g) ι) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, tpow_revState_apply]
        refine Finset.sum_congr rfl fun ι _ => ?_
        linear_combination (tpow k (N.refState g) ι) * hσ ι
    _ = ∑ κ, σ κ * ⟪N.classProj κ v, tpow k (N.refState g)⟫_ℂ := by
        rw [← Finset.sum_fiberwise Finset.univ (fun ι => N.siteKey d (linkCount ι))]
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

/-- The splitting by central characters for a network: if `v` is orthogonal to every
`ψ₀(g)^{⊗k}` and `⟪v, ψᵢ(g)^{⊗k}⟫ ≠ 0`, then two coordinates `ι, ι'` in the support of `v` have the
same key and `c_i − c'_i` odd. -/
theorem centre_split [NeZero d] {v : Copies L d k}
    (hv : ∀ g : Frames n d, ⟪v, tpow k (N.refState g)⟫_ℂ = 0) {i : Fin L} {g : Frames n d}
    (h : ⟪v, tpow k (N.revState i g)⟫_ℂ ≠ 0) :
    ∃ ι ι' : Fin k → Idx L d, v ι ≠ 0 ∧ v ι' ≠ 0 ∧
      N.siteKey d (linkCount ι) = N.siteKey d (linkCount ι') ∧
      Odd ((linkCount ι i : ℤ) - linkCount ι' i) := by
  by_contra hne
  push Not at hne
  refine h (N.inner_revState_eq_zero_of_parity hv i (fun ι ι' h1 h2 hk => ?_) g)
  have he := hne ι ι' h1 h2 hk
  rw [Int.even_sub] at he
  rw [Nat.even_add]
  exact_mod_cast he

/-- The central character degree count for a network, in vector
language. Let `v ∈ W⁽ᵏ⁾` of the network, so that `f(x) = ⟪v, x^{⊗k}⟫` is a form of degree `k`
vanishing on every reference state, and suppose `f(ψᵢ(g)) ≠ 0`. Then there are monomials `ι, ι'`
of `f` whose link-count vectors `c, c'` have entries summing to `k`, satisfy `χ_c = χ_{c'}`, have
at every site net flow of `w = c − c'` divisible by `d`, and have `w_i` odd. -/
theorem count_centre [NeZero d] {v : Copies L d k} (hv : v ∈ N.unambSpace d k)
    {i : Fin L} {g : Frames n d} (h : ⟪v, tpow k (N.revState i g)⟫_ℂ ≠ 0) :
    ∃ ι ι' : Fin k → Idx L d, v ι ≠ 0 ∧ v ι' ≠ 0 ∧
      ∑ l, linkCount ι l = k ∧ ∑ l, linkCount ι' l = k ∧
      N.centralChar d (linkCount ι) = N.centralChar d (linkCount ι') ∧
      (∀ s : Fin n, N.siteFlow (fun l => (linkCount ι l : ℤ) - linkCount ι' l) s ≡ 0 [ZMOD d]) ∧
      Odd ((linkCount ι i : ℤ) - linkCount ι' i) := by
  obtain ⟨ι, ι', h1, h2, hk, ho⟩ := N.centre_split ((N.mem_unambSpace_iff v).mp hv).2 h
  have hcong := (N.siteKey_eq_iff _ _).mp hk
  exact ⟨ι, ι', h1, h2, sum_linkCount ι, sum_linkCount ι', (N.char_eq_iff _ _).mpr hcong, hcong,
    ho⟩

/-- The links `ℓ` with `w_ℓ = c_ℓ − c'_ℓ ≢ 0 (mod d)` for the link-count vectors of `ι, ι'`. -/
def offLinks (d : ℕ) (ι ι' : Fin k → Idx L d) : Finset (Fin L) :=
  Finset.univ.filter fun l => ¬ (d : ℤ) ∣ ((linkCount ι l : ℤ) - linkCount ι' l)

/-- At two copies the counting localizes. If `v ∈ W⁽²⁾` of the network and
`⟪v, ψᵢ(g)^{⊗2}⟫ ≠ 0`, with `d ≥ 2`, there are monomials `ι, ι'` of the form such that the links with
`w_ℓ ≢ 0 (mod d)` include link `i`, are at most four, and meet every site they touch at least
twice. -/
theorem exists_localizing_links (hd : 2 ≤ d) {v : Copies L d 2} (hv : v ∈ N.unambSpace d 2)
    {i : Fin L} {g : Frames n d} (h : ⟪v, tpow 2 (N.revState i g)⟫_ℂ ≠ 0) :
    ∃ ι ι' : Fin 2 → Idx L d, v ι ≠ 0 ∧ v ι' ≠ 0 ∧ i ∈ offLinks d ι ι' ∧
      (offLinks d ι ι').card ≤ 4 ∧
      ∀ l ∈ offLinks d ι ι', ∀ s, N.Touches l s →
        ∃ l' ∈ offLinks d ι ι', l' ≠ l ∧ N.Touches l' s := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨ι, ι', h1, h2, hs, hs', -, hflow, hodd⟩ := N.count_centre hv h
  refine ⟨ι, ι', h1, h2, ?_, ?_, ?_⟩
  · -- `w_i` is odd and `|w_i| ≤ 2`, so `w_i = ±1`, not divisible by `d ≥ 2`.
    simp only [offLinks, Finset.mem_filter, Finset.mem_univ, true_and]
    have hci := Finset.single_le_sum (f := linkCount ι) (fun l _ => Nat.zero_le _)
      (Finset.mem_univ i)
    have hci' := Finset.single_le_sum (f := linkCount ι') (fun l _ => Nat.zero_le _)
      (Finset.mem_univ i)
    obtain ⟨t, ht⟩ := hodd
    have hpm : (linkCount ι i : ℤ) - linkCount ι' i = 1 ∨
        (linkCount ι i : ℤ) - linkCount ι' i = -1 := by omega
    intro hdvd
    rcases hpm with hw | hw <;> rw [hw] at hdvd
    · have := Int.le_of_dvd one_pos hdvd
      omega
    · have := Int.le_of_dvd one_pos (Int.dvd_neg.mp hdvd)
      omega
  · -- each link of the set carries `c_ℓ + c'_ℓ ≥ 1`, and these numbers sum to `4`.
    have hcard : (((offLinks d ι ι').card : ℕ) : ℤ) ≤
        ∑ l, ((linkCount ι l : ℤ) + linkCount ι' l) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      calc ∑ l ∈ offLinks d ι ι', (1 : ℤ)
          ≤ ∑ l ∈ offLinks d ι ι', ((linkCount ι l : ℤ) + linkCount ι' l) :=
            Finset.sum_le_sum fun l hl => by
              simp only [offLinks, Finset.mem_filter, Finset.mem_univ, true_and] at hl
              by_contra hlt
              have h0 : (linkCount ι l : ℤ) - linkCount ι' l = 0 := by omega
              exact hl (h0 ▸ dvd_zero _)
        _ ≤ ∑ l, ((linkCount ι l : ℤ) + linkCount ι' l) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => by
              positivity
    have h4 : ∑ l, ((linkCount ι l : ℤ) + linkCount ι' l) = 4 := by
      rw [Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hs, hs']
      norm_num
    omega
  · -- a site met by only one link `ℓ` of the set has net flow `±w_ℓ ≢ 0 (mod d)`.
    intro l hl s hts
    by_contra hno
    push Not at hno
    simp only [offLinks, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    apply hl
    set w : Fin L → ℤ := fun l => (linkCount ι l : ℤ) - linkCount ι' l with hw
    have h0 := hflow s
    rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hsum : ((N.siteFlow w s : ℤ) : ZMod d) = ∑ l', ((if N.src l' = s then (1 : ZMod d) else 0) -
        (if N.tgt l' = s then 1 else 0)) * (w l' : ZMod d) := by
      simp only [siteFlow]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l' _ => ?_
      split_ifs <;> ring
    rw [hsum, Finset.sum_eq_single l] at h0
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      rcases hts with hsrc | htgt
      · have : N.tgt l ≠ s := hsrc ▸ (N.src_ne_tgt l).symm
        simpa [hsrc, this, hw] using h0
      · have : N.src l ≠ s := htgt ▸ N.src_ne_tgt l
        simp [htgt, this, hw] at h0 ⊢
        linear_combination -h0
    · intro l' _ hne
      by_cases hl' : l' ∈ offLinks d ι ι'
      · have := hno l' hl' hne
        simp only [Touches, not_or] at this
        simp [this.1, this.2]
      · simp only [offLinks, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hl'
        rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hl', mul_zero]
    · simp

/-! ## The graph step -/

section Graph

variable {N}

/-- Joining is symmetric in the two sites. -/
theorem Joins.symm {l : Fin L} {s t : Fin n} (h : N.Joins l s t) : N.Joins l t s := Or.symm h

/-- A link joins two distinct sites. -/
theorem Joins.ne {l : Fin L} {s t : Fin n} (h : N.Joins l s t) : s ≠ t := by
  rintro rfl
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact N.src_ne_tgt l (h1.trans h2.symm)

/-- Two links joining the same two sites are equal. -/
theorem Joins.eq {l l' : Fin L} {s t : Fin n} (h : N.Joins l s t) (h' : N.Joins l' s t) :
    l = l' := by
  rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h' with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact N.link_unique _ _ (Or.inl ⟨a1.trans b1.symm, a2.trans b2.symm⟩)
  · exact N.link_unique _ _ (Or.inr ⟨a1.trans b2.symm, a2.trans b1.symm⟩)
  · exact N.link_unique _ _ (Or.inr ⟨a1.trans b2.symm, a2.trans b1.symm⟩)
  · exact N.link_unique _ _ (Or.inl ⟨a1.trans b1.symm, a2.trans b2.symm⟩)

/-- A link touches the sites it joins. -/
theorem Joins.touches {l : Fin L} {s t : Fin n} (h : N.Joins l s t) : N.Touches l s := by
  rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
  exacts [Or.inl h1, Or.inr h2]

/-- A link touching `s` joins `s` to some site. -/
theorem exists_joins_of_touches {l : Fin L} {s : Fin n} (h : N.Touches l s) :
    ∃ t, N.Joins l s t := by
  rcases h with h | h
  exacts [⟨_, Or.inl ⟨h, rfl⟩⟩, ⟨_, Or.inr ⟨rfl, h⟩⟩]

/-- A link joining `s` and `t` touches no other site. -/
theorem Joins.eq_or_eq_of_touches {l : Fin L} {s t u : Fin n} (h : N.Joins l s t)
    (hu : N.Touches l u) : u = s ∨ u = t := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hu with hu | hu
  · exact Or.inl (hu.symm.trans h1)
  · exact Or.inr (hu.symm.trans h2)
  · exact Or.inr (hu.symm.trans h1)
  · exact Or.inl (hu.symm.trans h2)

end Graph

/-- In a network, a set of at most four links containing link
`i`, meeting every site it touches at least twice, contains a triangle or a four-cycle through `i`
(a graph without multiple edges, with at most four edges and every vertex of degree at least two,
is such a cycle). -/
theorem onCycle_of_two_touches {S : Finset (Fin L)} (hS : S.card ≤ 4) {i : Fin L} (hi : i ∈ S)
    (hdeg : ∀ l ∈ S, ∀ s, N.Touches l s → ∃ l' ∈ S, l' ≠ l ∧ N.Touches l' s) :
    N.OnCycle 3 i ∨ N.OnCycle 4 i := by
  classical
  -- link `i` joins `a` and `b`; a second link `j` at `a` goes to `c`, a second link `j'` at `b` to `e`
  obtain ⟨a, b, hab⟩ : ∃ a b, N.Joins i a b := ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨j, hjS, hji, hja⟩ := hdeg i hi a hab.touches
  obtain ⟨c, hjac⟩ := exists_joins_of_touches hja
  obtain ⟨j', hj'S, hj'i, hj'b⟩ := hdeg i hi b (hab.symm.touches)
  obtain ⟨e, hj'be⟩ := exists_joins_of_touches hj'b
  have hab' : a ≠ b := hab.ne
  have hac : a ≠ c := hjac.ne
  have hbe : b ≠ e := hj'be.ne
  have hcb : c ≠ b := by
    rintro rfl
    exact hji (hjac.eq hab)
  have hea : e ≠ a := by
    rintro rfl
    exact hj'i (hj'be.eq hab.symm)
  have hjj' : j ≠ j' := by
    rintro rfl
    rcases hjac.eq_or_eq_of_touches hj'be.touches with h | h
    exacts [hab' h.symm, hcb h.symm]
  by_cases hce : c = e
  · -- a triangle `a, b, c`
    subst hce
    left
    refine ⟨![a, b, c], ![i, j', j], ?_, ?_, ⟨0, rfl⟩, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;> simp_all [eq_comm]
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;> simp_all [eq_comm]
    · intro x
      fin_cases x
      · exact hab
      · exact hj'be
      · exact hjac.symm
  · -- a third link `k` at `c`, which must also be the second link at `e`
    right
    obtain ⟨k, hkS, hkj, hkc⟩ := hdeg j hjS c hjac.symm.touches
    have hki : k ≠ i := by
      rintro rfl
      rcases hab.eq_or_eq_of_touches hkc with h | h
      exacts [hac h.symm, hcb h]
    have hkj' : k ≠ j' := by
      rintro rfl
      rcases hj'be.eq_or_eq_of_touches hkc with h | h
      exacts [hcb h, hce h]
    obtain ⟨k', hk'S, hk'j', hk'e⟩ := hdeg j' hj'S e hj'be.symm.touches
    have hk'k : k' = k := by
      by_contra hk'k
      have hk'i : k' ≠ i := by
        rintro rfl
        rcases hab.eq_or_eq_of_touches hk'e with h | h
        exacts [hea h, hbe h.symm]
      have hk'j : k' ≠ j := by
        rintro rfl
        rcases hjac.eq_or_eq_of_touches hk'e with h | h
        exacts [hea h, hce h.symm]
      -- five distinct links in a set of at most four
      have hsub : ({i, j, j', k, k'} : Finset (Fin L)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have h5 : ({i, j, j', k, k'} : Finset (Fin L)).card = 5 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hk'k)]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Ne.symm hkj', Ne.symm hk'j'⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hjj', Ne.symm hkj, Ne.symm hk'j⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Ne.symm hji, Ne.symm hj'i, Ne.symm hki, Ne.symm hk'i⟩
      have := Finset.card_le_card hsub
      omega
    rw [hk'k] at hk'e
    obtain ⟨t, hkct⟩ := exists_joins_of_touches hkc
    have hkce : N.Joins k c e := by
      rcases hkct.eq_or_eq_of_touches hk'e with h | h
      · exact absurd h.symm hce
      · exact h ▸ hkct
    -- the four-cycle `a, b, e, c`
    refine ⟨![a, b, e, c], ![i, j', k, j], ?_, ?_, ⟨0, rfl⟩, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;> simp_all [eq_comm]
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;> simp_all [eq_comm]
    · intro x
      fin_cases x
      · exact hab
      · exact hj'be
      · exact hkce.symm
      · exact hjac.symm

/-- For `d ≥ 2`, if link `i` lies on no cycle of length three or
four, no unambiguous two-copy test detects its reversal: its detection probability on `ψᵢ(g)` is
`0` for every frame `g`. -/
theorem detectionProbability_eq_zero_of_not_onCycle (hd : 2 ≤ d) {i : Fin L}
    (h3 : ¬ N.OnCycle 3 i) (h4 : ¬ N.OnCycle 4 i) {E : Op L d 2} (hE : N.IsUnambiguous E)
    (g : Frames n d) : detectionProbability E (N.revState i g) = 0 := by
  set t := tpow 2 (N.revState i g)
  -- `E t ∈ W⁽²⁾`; if it paired nontrivially with `t`, link `i` would lie on a short cycle.
  have hEt := N.apply_mem_unambSpace_of_isUnambiguous hE t
  have h0 : ⟪E t, t⟫_ℂ = 0 := by
    by_contra hne
    obtain ⟨ι, ι', -, -, hi, hcard, hdeg⟩ := N.exists_localizing_links hd hEt hne
    rcases N.onCycle_of_two_touches hcard hi hdeg with h | h
    exacts [h3 h, h4 h]
  unfold detectionProbability
  rw [← inner_conj_symm, h0]
  simp

end QuantumLoops.Count.Network
