/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EntangledLoops.Definitions
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The center of the frame group and phase classes

The center of `SU(d)^m` consists of the tuples `(ζ₁ I, …, ζ_m I)` with each `ζ_ℓ` a `d`-th root of
unity. Its parameters are `a : Fin m → ZMod d`, with `ζ_ℓ = e(a_ℓ)` and
`e = ZMod.stdAddChar`, `e(j) = exp(2πi j/d)`; this is a bijection of `(ZMod d)^m` onto `μ_d^m`.
The element `a` multiplies block `ℓ` of a vector of `H` by `ζ_ℓ ζ_{ℓ+1}^{-1} = e(a_ℓ - a_{ℓ+1})`
(`centralAct`), and it maps each reference state `ψ₀(g)` to `ψ₀(ζ g)` (`centralAct_refState`).

A coordinate `ι : Fin k → Idx m d` of `k` copies is a monomial of degree `k` in the entries of
`H`. Its link-count vector `n = linkCount ι` (the multidegree of the paper) records how many of its
factors come from each block. On `k` copies the element `a` multiplies coordinate `ι` by
`e(∑_ℓ a_ℓ κ_ℓ)`, where `κ = linkKey d n` has entries `κ_ℓ = n_ℓ - n_{ℓ-1}` in `ZMod d`
(`copiesAct_tpow`). Two link-count vectors have the same central character, that is, lie in one
phase class, exactly when their keys agree.

The projection `classProj κ` onto a phase class keeps the coordinates of key `κ`. By orthogonality
of the characters of `(ZMod d)^m` it is an average of the central action (`classProj_eq_sum`), so
it preserves every subspace stable under the center, in particular `Symᵏ H`
(`classProj_mem_symSub`), the orthogonal complement of the tensor powers
`ψ₀(g)^{⊗k}` of the reference states (`classProj_mem_refPerp`) and `W⁽ᵏ⁾`
(`classProj_mem_unambSpace`).

## Main results

* `QuantumLoops.Tools.sum_stdAddChar_sum_mul`: `∑_a e(∑_ℓ a_ℓ t_ℓ) = d^m` if `t = 0`, else `0`.
* `QuantumLoops.Tools.copiesAct_tpow`: the central action on `x^{⊗k}`.
* `QuantumLoops.Tools.classProj_eq_sum`: the class projection as an average over
  the center, weighted by a character.
* `QuantumLoops.Tools.classProj_mem_unambSpace`: class projections preserve `W⁽ᵏ⁾`.
* `QuantumLoops.Tools.tpow_revState_apply`: reversing link `i` multiplies coordinate `ι` of
  `ψ₀(g)^{⊗k}` by `(-1)^{n_i}`.
* `QuantumLoops.Tools.linkKey_eq_iff`: two keys agree iff all entries of `n - n'` are congruent
  modulo `d`.

## References

Orthogonality of the characters of a finite abelian group (Frobenius, 1896); in Mathlib,
`AddChar.sum_mulShift` and `ZMod.isPrimitive_stdAddChar`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Tools

open Challenge.EntangledLoops

variable {m d k : ℕ}

/-! ## Link counts and keys -/

/-- The link-count vector of a coordinate `ι` of `k` copies: `n_ℓ` is the number of factors of
the monomial `ι` taken from block `ℓ`. -/
def linkCount (ι : Fin k → Idx m d) (l : Fin m) : ℕ :=
  (Finset.univ.filter fun j => (ι j).1 = l).card

/-- The entries of a link-count vector sum to the number of copies. -/
theorem sum_linkCount (ι : Fin k → Idx m d) : ∑ l, linkCount ι l = k := by
  unfold linkCount
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
  simp

/-- The key `κ_ℓ = n_ℓ - n_{ℓ-1}` in `ZMod d` of a link-count vector `n` (indices cyclic). The
character `χ_n` of the center is `a ↦ e(∑_ℓ a_ℓ κ_ℓ)`. -/
def linkKey (d : ℕ) (n : Fin m → ℕ) : Fin m → ZMod d :=
  fun l => (n l : ZMod d) - n ((finRotate m).symm l)

/-- The phase exponent `a_ℓ - a_{ℓ+1}` by which the central element `a` multiplies block `ℓ`. -/
def linkPhase (a : Fin m → ZMod d) (l : Fin m) : ZMod d := a l - a (finRotate m l)

/-- Summation by parts around the loop: `∑_ℓ n_ℓ (a_ℓ - a_{ℓ+1}) = ∑_ℓ a_ℓ (n_ℓ - n_{ℓ-1})`. -/
theorem sum_mul_linkPhase (a : Fin m → ZMod d) (n : Fin m → ℕ) :
    ∑ l, (n l : ZMod d) * linkPhase a l = ∑ l, a l * linkKey d n l := by
  simp only [linkPhase, linkKey, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  · -- reindex the shifted sum by `ℓ ↦ ℓ - 1`
    rw [← (finRotate m).symm.sum_comp]
    exact Finset.sum_congr rfl fun l _ => by rw [Equiv.apply_symm_apply, mul_comm]

/-- A function on the links that is invariant under the cyclic shift is constant. -/
theorem eq_of_finRotate_invariant {α : Type*} {f : Fin m → α}
    (hf : ∀ l, f (finRotate m l) = f l) (l l' : Fin m) : f l = f l' := by
  cases m with
  | zero => exact l.elim0
  | succ n =>
    -- every link equals link `0` by induction along the loop
    have key : ∀ (j : ℕ) (hj : j < n + 1), f ⟨j, hj⟩ = f 0 := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have hjn : j < n := by omega
        rw [← ih (by omega), ← hf ⟨j, by omega⟩, finRotate_of_lt hjn]
    rw [key l.1 l.2, key l'.1 l'.2]

/-- Two keys agree iff all entries of `w = n - n'` are congruent modulo `d`, that is, iff
`w_ℓ ≡ w_{ℓ'} (mod d)` for all links `ℓ, ℓ'`. -/
theorem linkKey_eq_iff (n n' : Fin m → ℕ) :
    linkKey d n = linkKey d n' ↔
      ∀ l l' : Fin m, ((n l : ℤ) - n' l) ≡ ((n l' : ℤ) - n' l') [ZMOD d] := by
  -- `W ℓ = n_ℓ - n'_ℓ` in `ZMod d`
  set W : Fin m → ZMod d := fun l => (n l : ZMod d) - n' l with hW
  have hrhs : (∀ l l' : Fin m, ((n l : ℤ) - n' l) ≡ ((n l' : ℤ) - n' l') [ZMOD d]) ↔
      ∀ l l', W l = W l' := by
    refine forall_congr' fun l => forall_congr' fun l' => ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast [hW]
    rfl
  rw [hrhs, funext_iff]
  constructor
  · intro h
    refine eq_of_finRotate_invariant fun l => ?_
    have := h (finRotate m l)
    simp only [linkKey, Equiv.symm_apply_apply] at this
    simp only [hW]
    linear_combination this
  · intro h l
    have := h l ((finRotate m).symm l)
    simp only [hW] at this
    simp only [linkKey]
    linear_combination this

/-! ## Class projections, coordinatewise -/

/-- The coordinate projection onto the monomials of key `κ`. -/
def classProj (κ : Fin m → ZMod d) (v : Copies m d k) : Copies m d k :=
  WithLp.toLp 2 fun ι => if linkKey d (linkCount ι) = κ then v ι else 0

/-- The span of the tensor powers `ψ₀(g)^{⊗k}` of the reference states. -/
abbrev refSpan (m d k : ℕ) : Submodule ℂ (Copies m d k) :=
  Submodule.span ℂ (Set.range fun g : Frames m d => tpow k (refState g))

/-! ## Reversed states -/

/-- Reversing link `i` multiplies coordinate `ι` of `ψ₀(g)^{⊗k}` by `(-1)^{n_i}`, where `n` is
the link-count vector of `ι`. -/
theorem tpow_revState_apply (i : Fin m) (g : Frames m d) (ι : Fin k → Idx m d) :
    tpow k (revState i g) ι = (-1) ^ linkCount ι i * tpow k (refState g) ι := by
  have h : ∀ p : Idx m d, revState i g p = (if p.1 = i then -1 else 1) * refState g p := by
    intro p
    by_cases hp : p.1 = i <;> simp [revState, refState, ofBlocks, hp]
  simp only [tpow, PiLp.toLp_apply]
  rw [Finset.prod_congr rfl (fun j _ => h (ι j)), Finset.prod_mul_distrib, Finset.prod_ite]
  simp [linkCount]

/-! ## Character sums -/

variable [NeZero d]


/-- `e` turns finite sums into products. -/
theorem stdAddChar_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod d) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, (ZMod.stdAddChar (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Orthogonality of the characters of `(ZMod d)^m`:
`∑_a e(∑_ℓ a_ℓ t_ℓ) = d^m` if `t = 0` and `0` otherwise. -/
theorem sum_stdAddChar_sum_mul (t : Fin m → ZMod d) :
    ∑ a : Fin m → ZMod d, ZMod.stdAddChar (∑ l, a l * t l) =
      if t = 0 then (d : ℂ) ^ m else 0 := by
  simp_rw [stdAddChar_sum]
  -- the sum over `(ZMod d)^m` of a product is the product of the sums over `ZMod d`
  rw [← Fintype.prod_sum (f := fun l b => (ZMod.stdAddChar (b * t l) : ℂ))]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d)]
  split_ifs with ht
  · subst ht
    simp [ZMod.card]
  · obtain ⟨l, hl⟩ := Function.ne_iff.mp ht
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp only [Pi.zero_apply] at hl; simp [hl])

/-- `star (e(x)) = e(-x)`. -/
theorem star_stdAddChar (x : ZMod d) :
    star (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

/-! ## The central action -/

/-- `e(x) · star (e(x)) = 1`. -/
theorem stdAddChar_mul_star (x : ZMod d) :
    (ZMod.stdAddChar x : ℂ) * star (ZMod.stdAddChar x : ℂ) = 1 := by
  rw [star_stdAddChar, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

/-- `e(x)^d = 1`. -/
theorem stdAddChar_pow_self (x : ZMod d) : (ZMod.stdAddChar x : ℂ) ^ d = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

/-- The central element `a` acting on `H`: block `ℓ` is multiplied by `e(a_ℓ - a_{ℓ+1})`. -/
def centralAct (a : Fin m → ZMod d) (x : Space m d) : Space m d :=
  WithLp.toLp 2 fun p => ZMod.stdAddChar (linkPhase a p.1) * x p

/-- The central frame `(e(a₁) I, …, e(a_m) I)` of `SU(d)^m`. -/
def centralFrame (a : Fin m → ZMod d) : Frames m d := fun l =>
  ⟨(ZMod.stdAddChar (a l) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [star_smul, star_one, smul_mul_smul_comm, mul_one, stdAddChar_mul_star, one_smul]
    · rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, stdAddChar_pow_self]⟩

/-- The link blocks of `ζ g` are those of `g` times `e(a_ℓ - a_{ℓ+1})`. -/
theorem link_centralFrame_mul (a : Fin m → ZMod d) (g : Frames m d) (l : Fin m) :
    link (centralFrame a * g) l = (ZMod.stdAddChar (linkPhase a l) : ℂ) • link g l := by
  simp only [link, centralFrame, Pi.mul_apply, Submonoid.coe_mul]
  rw [linkPhase, sub_eq_add_neg, AddChar.map_add_eq_mul, ← star_stdAddChar]
  simp only [smul_mul_assoc, one_mul, mul_smul_comm, star_smul, smul_smul, mul_comm]

/-- The center preserves the set of reference states: `ψ₀(ζ g) = ζ · ψ₀(g)`. -/
theorem centralAct_refState (a : Fin m → ZMod d) (g : Frames m d) :
    centralAct a (refState g) = refState (centralFrame a * g) := by
  ext p
  simp only [centralAct, refState, ofBlocks, link_centralFrame_mul, PiLp.toLp_apply,
    PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The scalar `e(∑_ℓ a_ℓ κ_ℓ)` by which `a` multiplies coordinate `ι` of `k` copies. -/
def copiesScalar (a : Fin m → ZMod d) (ι : Fin k → Idx m d) : ℂ :=
  ZMod.stdAddChar (∑ l, a l * linkKey d (linkCount ι) l)

/-- The central element `a` acting on `k` copies, coordinatewise by `copiesScalar a`. -/
def copiesAct (a : Fin m → ZMod d) : Copies m d k →ₗ[ℂ] Copies m d k where
  toFun v := WithLp.toLp 2 fun ι => copiesScalar a ι * v ι
  map_add' v w := by
    ext ι
    simp [mul_add]
  map_smul' c v := by
    ext ι
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

omit [NeZero d] in
/-- Grouping the factors of a monomial by link:
`∑_j φ(ℓ_j) = ∑_ℓ n_ℓ φ(ℓ)` for the blocks `ℓ_j` of the factors of `ι`. -/
theorem sum_comp_eq_sum_linkCount_mul (ι : Fin k → Idx m d) (φ : Fin m → ZMod d) :
    ∑ j, φ (ι j).1 = ∑ l, (linkCount ι l : ZMod d) * φ l := by
  rw [← Finset.sum_fiberwise Finset.univ (fun j => (ι j).1)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.sum_const,
    nsmul_eq_mul, linkCount]

/-- The central action on `k` copies is the `k`-th tensor power of the action on `H`. -/
theorem copiesAct_tpow (a : Fin m → ZMod d) (x : Space m d) :
    copiesAct a (tpow k x) = tpow k (centralAct a x) := by
  ext ι
  simp only [copiesAct, LinearMap.coe_mk, AddHom.coe_mk, tpow, centralAct, PiLp.toLp_apply]
  rw [Finset.prod_mul_distrib, copiesScalar, ← sum_mul_linkPhase, ← stdAddChar_sum,
    sum_comp_eq_sum_linkCount_mul]

/-- The adjoint of the action of `a` is the action of `-a`. -/
theorem inner_copiesAct (a : Fin m → ZMod d) (u v : Copies m d k) :
    ⟪copiesAct (-a) u, v⟫_ℂ = ⟪u, copiesAct a v⟫_ℂ := by
  simp only [copiesAct, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
    copiesScalar]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [map_mul]
  -- `conj e(-s) = e(s)`
  have h : (starRingEnd ℂ) (ZMod.stdAddChar (∑ l, (-a) l * linkKey d (linkCount ι) l)) =
      ZMod.stdAddChar (∑ l, a l * linkKey d (linkCount ι) l) := by
    rw [← Complex.star_def, star_stdAddChar]
    simp [Finset.sum_neg_distrib]
  rw [h]
  ring

/-! ## Class projections -/

/-- The class projection is the average over the center, weighted by a character,
`d^{-m} ∑_a e(-∑_ℓ a_ℓ κ_ℓ) (a · v)`. -/
theorem classProj_eq_sum (κ : Fin m → ZMod d) (v : Copies m d k) :
    classProj κ v = ((d : ℂ) ^ m)⁻¹ •
      ∑ a : Fin m → ZMod d, ZMod.stdAddChar (-∑ l, a l * κ l) • copiesAct a v := by
  ext ι
  simp only [classProj, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply, copiesAct, LinearMap.coe_mk, AddHom.coe_mk, copiesScalar]
  -- combine the two characters into `e(∑_ℓ a_ℓ (key_ℓ - κ_ℓ))`
  have h : ∀ a : Fin m → ZMod d,
      (ZMod.stdAddChar (-∑ l, a l * κ l) : ℂ) *
          (ZMod.stdAddChar (∑ l, a l * linkKey d (linkCount ι) l) * v ι) =
        ZMod.stdAddChar (∑ l, a l * (linkKey d (linkCount ι) - κ) l) * v ι := by
    intro a
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.sum_mul, sum_stdAddChar_sum_mul]
  by_cases h1 : linkKey d (linkCount ι) = κ
  · have hd : ((d : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne d))
    simp [h1, hd]
  · simp [h1, sub_eq_zero]

/-- A class projection preserves every subspace stable under the center. -/
theorem classProj_mem_of_stable (S : Submodule ℂ (Copies m d k))
    (hS : ∀ a : Fin m → ZMod d, ∀ v ∈ S, copiesAct a v ∈ S) (κ : Fin m → ZMod d)
    {v : Copies m d k} (hv : v ∈ S) : classProj κ v ∈ S := by
  rw [classProj_eq_sum]
  exact S.smul_mem _ (S.sum_mem fun a _ => S.smul_mem _ (hS a v hv))

/-- The center preserves `Symᵏ H`. -/
theorem copiesAct_mem_symSub (a : Fin m → ZMod d) {v : Copies m d k}
    (hv : v ∈ symSub m d k) : copiesAct a v ∈ symSub m d k := by
  refine (Submodule.span_le.mpr ?_ : symSub m d k ≤ (symSub m d k).comap (copiesAct a)) hv
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, copiesAct_tpow]
  exact Submodule.subset_span ⟨_, rfl⟩

/-- The center preserves the span of the tensor powers of the reference states. -/
theorem copiesAct_mem_refSpan (a : Fin m → ZMod d) {v : Copies m d k}
    (hv : v ∈ refSpan m d k) : copiesAct a v ∈ refSpan m d k := by
  refine (Submodule.span_le.mpr ?_ : refSpan m d k ≤ (refSpan m d k).comap (copiesAct a)) hv
  rintro _ ⟨g, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, copiesAct_tpow, centralAct_refState]
  exact Submodule.subset_span ⟨_, rfl⟩

/-- The center preserves the orthogonal complement of the tensor powers of the reference states. -/
theorem copiesAct_mem_refPerp (a : Fin m → ZMod d) {v : Copies m d k}
    (hv : v ∈ (refSpan m d k)ᗮ) : copiesAct a v ∈ (refSpan m d k)ᗮ := by
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  rw [← inner_copiesAct]
  exact hv _ (copiesAct_mem_refSpan (-a) hu)

/-- Class projections preserve `Symᵏ H`. -/
theorem classProj_mem_symSub (κ : Fin m → ZMod d) {v : Copies m d k}
    (hv : v ∈ symSub m d k) : classProj κ v ∈ symSub m d k :=
  classProj_mem_of_stable _ (fun a _ hw => copiesAct_mem_symSub a hw) κ hv

/-- Class projections preserve the orthogonal complement of the tensor powers of the reference
states. -/
theorem classProj_mem_refPerp (κ : Fin m → ZMod d) {v : Copies m d k}
    (hv : v ∈ (refSpan m d k)ᗮ) : classProj κ v ∈ (refSpan m d k)ᗮ :=
  classProj_mem_of_stable _ (fun a _ hw => copiesAct_mem_refPerp a hw) κ hv

/-- Class projections preserve `W⁽ᵏ⁾`. -/
theorem classProj_mem_unambSpace (κ : Fin m → ZMod d) {v : Copies m d k}
    (hv : v ∈ unambSpace m d k) : classProj κ v ∈ unambSpace m d k :=
  Submodule.mem_inf.mpr ⟨classProj_mem_symSub κ (Submodule.mem_inf.mp hv).1,
    classProj_mem_refPerp κ (Submodule.mem_inf.mp hv).2⟩

end QuantumLoops.Tools
