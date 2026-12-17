/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EntangledLoops.Definitions
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Sym.Card

/-!
# Tensor powers and the symmetric power `Symᵏ H`

`k` copies of `H = M_d(ℂ)^m` are the coordinate space `Copies m d k`, and `Symᵏ H` is the span
`symSub m d k` of the tensor powers `x^{⊗k} = tpow k x`. This file gives the basic API of these
objects: the inner product and norm of tensor powers, homogeneity, membership of tensor powers in
`Symᵏ H`, the description of `Symᵏ H` as the permutation-invariant tensors, the projector `symProj`
and its dimension, and the `k`-th tensor power `tmap k A` of an operator `A` on `H`.

## Main results

* `block_ofBlocks`, `ext_block`, `block_add`, `block_smul`, `inner_eq_sum_trace`: the block
  coordinates `H = M_d(ℂ)^m`.
* `inner_tpow`: `⟪x^{⊗k}, y^{⊗k}⟫ = ⟪x, y⟫^k`; `norm_tpow`: `‖x^{⊗k}‖ = ‖x‖^k`.
* `tpow_smul`: `(c x)^{⊗k} = c^k x^{⊗k}`.
* `mem_symSub_iff`: `Symᵏ H` is the space of tensors invariant under permuting the copies.
* `symProj_tpow`, `starProjection_le_symProj`.
* `finrank_symSub`: `dim Symᵏ H = (md² + k − 1 choose k)`; in particular `378` for `(3,3,2)` and
  `136` for `(4,2,2)`.
* `tmap`, `tmap_tpow`, `tmap_comp`, `adjoint_tmap`, `tmap_mem_symSub`: the operator `A^{⊗k}`.

## Conventions

Inner products are conjugate-linear in the first slot (Mathlib).

## Proof notes

`mem_symSub_iff` is the classical polarization fact that over a field of characteristic zero the
symmetric tensors are spanned by the tensor powers: a permutation-invariant tensor orthogonal to
every `x^{⊗k}` defines a polynomial vanishing on `ℂ^N`, whose coefficients are positive integer
multiples of its entries (`eq_zero_of_perm_invariant_of_inner_tpow`). `finrank_symSub` identifies
`Symᵏ H` with the functions on multisets of size `k` (`symCoord`, `range_symCoord`) and counts
these by stars and bars (`Sym.card_sym_eq_choose`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Core

variable {m d : ℕ}

/-! ## Blocks -/

/-- Block `l` of `ofBlocks B` is `B l`. -/
@[simp] theorem block_ofBlocks (B : Fin m → Matrix (Fin d) (Fin d) ℂ) (l : Fin m) :
    block (ofBlocks B) l = B l := rfl

/-- Coordinates of `ofBlocks B`. -/
theorem ofBlocks_apply (B : Fin m → Matrix (Fin d) (Fin d) ℂ) (p : Idx m d) :
    ofBlocks B p = B p.1 p.2.1 p.2.2 := rfl

/-- Coordinates of a block. -/
theorem block_apply (x : Space m d) (l : Fin m) (i j : Fin d) :
    block x l i j = x (l, i, j) := rfl

/-- Two vectors with the same blocks are equal. -/
theorem ext_block {x y : Space m d} (h : ∀ l, block x l = block y l) : x = y := by
  ext ⟨l, i, j⟩
  exact congrFun (congrFun (h l) i) j

/-- Blocks are additive. -/
@[simp] theorem block_add (x y : Space m d) (l : Fin m) :
    block (x + y) l = block x l + block y l := rfl

/-- Blocks commute with subtraction. -/
@[simp] theorem block_sub (x y : Space m d) (l : Fin m) :
    block (x - y) l = block x l - block y l := rfl

/-- Blocks commute with negation. -/
@[simp] theorem block_neg (x : Space m d) (l : Fin m) :
    block (-x) l = -block x l := rfl

/-- Blocks commute with scalars. -/
@[simp] theorem block_smul (c : ℂ) (x : Space m d) (l : Fin m) :
    block (c • x) l = c • block x l := rfl

/-- The blocks of `0` vanish. -/
@[simp] theorem block_zero (l : Fin m) : block (0 : Space m d) l = 0 := rfl

/-- Every vector is built from its blocks. -/
theorem ofBlocks_block (x : Space m d) : ofBlocks (block x) = x := rfl

/-- The inner product by blocks: `⟪x, y⟫ = ∑_ℓ tr(x_ℓ† y_ℓ)`. -/
theorem inner_eq_sum_trace (x y : Space m d) :
    ⟪x, y⟫_ℂ = ∑ l, ((block x l)ᴴ * block y l).trace := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, block, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]; rfl

/-! ## Pairs of indices -/

/-- A map `Fin 2 → α` equals `![a, b]` exactly when its values are `a` and `b`. -/
theorem eq_vecTwo_iff {α : Type} (ι : Fin 2 → α) (a b : α) : ι = ![a, b] ↔ ι 0 = a ∧ ι 1 = b := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    funext k
    fin_cases k <;> simp [h0, h1]

/-- `![a, b] = ![c, d]` exactly when `a = c` and `b = d`. -/
theorem vecTwo_eq_iff {α : Type} (a b c d : α) :
    (![a, b] : Fin 2 → α) = ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-! ## Tensor powers -/

/-- Coordinates of the tensor power: `(x^{⊗k})_ι = ∏_j x_{ι j}`. -/
theorem tpow_apply (k : ℕ) (x : Space m d) (ι : Fin k → Idx m d) :
    tpow k x ι = ∏ j, x (ι j) := rfl

/-- `⟪x^{⊗k}, y^{⊗k}⟫ = ⟪x, y⟫^k`. -/
theorem inner_tpow (k : ℕ) (x y : Space m d) : ⟪tpow k x, tpow k y⟫_ℂ = ⟪x, y⟫_ℂ ^ k := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, tpow]
  rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ι _ => ?_
  simp only [Pi.star_apply, star_prod, Finset.prod_mul_distrib]

/-- `‖x^{⊗k}‖ = ‖x‖^k`. -/
theorem norm_tpow (k : ℕ) (x : Space m d) : ‖tpow k x‖ = ‖x‖ ^ k := by
  -- compare squares, which are the inner products of `inner_tpow`
  have h := inner_tpow k x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← pow_mul] at h
  have h' : ‖tpow k x‖ ^ 2 = (‖x‖ ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm]
    exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) two_ne_zero).mp h'

/-- Homogeneity: `(c x)^{⊗k} = c^k x^{⊗k}`. -/
theorem tpow_smul (k : ℕ) (c : ℂ) (x : Space m d) : tpow k (c • x) = c ^ k • tpow k x := by
  ext ι
  simp [tpow, Finset.prod_mul_distrib, Finset.prod_const]

/-- `x^{⊗k}` lies in `Symᵏ H`. -/
theorem tpow_mem_symSub (k : ℕ) (x : Space m d) : tpow k x ∈ symSub m d k :=
  Submodule.subset_span ⟨x, rfl⟩

/-- For `k ≥ 1` the tensor power of `0` is `0`. -/
theorem tpow_zero_of_pos {k : ℕ} (hk : 0 < k) : tpow k (0 : Space m d) = 0 := by
  ext ι
  simp only [tpow, PiLp.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) rfl

/-! ## The symmetric power -/

/-- Two index tuples with the same number of entries equal to each value differ by a permutation
of the positions. -/
theorem exists_perm_of_card_fiber_eq {α : Type*} [DecidableEq α] {k : ℕ} (ι ι' : Fin k → α)
    (h : ∀ a, (Finset.univ.filter fun j => ι j = a).card =
      (Finset.univ.filter fun j => ι' j = a).card) :
    ∃ σ : Equiv.Perm (Fin k), ι' = ι ∘ σ := by
  -- match the fibres of `ι'` with those of `ι` and glue the matchings
  have e : ∀ a, {j // ι' j = a} ≃ {j // ι j = a} := fun a =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  exact ⟨Equiv.ofFiberEquiv e, funext fun j => (Equiv.ofFiberEquiv_map e j).symm⟩

/-- The exponent vector of the monomial `∏_j X_{ι j}`. -/
def idxDegree {k : ℕ} (ι : Fin k → Idx m d) : Idx m d →₀ ℕ := ∑ j, Finsupp.single (ι j) 1

/-- The exponent of the coordinate `a` in `∏_j X_{ι j}` is the number of positions `j` with
`ι j = a`. -/
theorem idxDegree_apply {k : ℕ} (ι : Fin k → Idx m d) (a : Idx m d) :
    idxDegree ι a = (Finset.univ.filter fun j => ι j = a).card := by
  simp [idxDegree, Finset.sum_apply', Finsupp.single_apply, Finset.sum_boole]

/-- A permutation-invariant tensor that pairs to zero with every tensor power vanishes
(polarization over `ℂ`: the pairing is a polynomial vanishing identically, whose coefficients are
positive multiples of the entries). -/
theorem eq_zero_of_perm_invariant_of_inner_tpow {k : ℕ} (v : Copies m d k)
    (hsym : ∀ (σ : Equiv.Perm (Fin k)) (ι : Fin k → Idx m d), v (ι ∘ σ) = v ι)
    (h : ∀ x : Space m d, ⟪v, tpow k x⟫_ℂ = 0) : v = 0 := by
  classical
  let P : MvPolynomial (Idx m d) ℂ :=
    ∑ ι : Fin k → Idx m d, MvPolynomial.C (conj (v ι)) * ∏ j, MvPolynomial.X (ι j)
  have hP : P = 0 := by
    refine MvPolynomial.funext fun x => ?_
    have hx := h (WithLp.toLp 2 x)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, tpow] at hx
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
      map_zero]
    rw [← hx]
    refine Finset.sum_congr rfl fun ι _ => ?_
    simp [mul_comm]
  ext κ
  have hc := congrArg (fun p : MvPolynomial (Idx m d) ℂ => p.coeff (idxDegree κ)) hP
  have hX : ∀ ι : Fin k → Idx m d,
      (∏ j, MvPolynomial.X (ι j) : MvPolynomial (Idx m d) ℂ) =
        MvPolynomial.monomial (idxDegree ι) 1 := by
    intro ι
    rw [idxDegree, MvPolynomial.monomial_sum_one]
    rfl
  simp only [P, MvPolynomial.coeff_sum, hX, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero, AddMonoidAlgebra.coeff_zero] at hc
  -- on the terms that survive, `v ι = v κ`
  have hfib : ∀ ι : Fin k → Idx m d, idxDegree ι = idxDegree κ → v ι = v κ := by
    intro ι hι
    obtain ⟨σ, hσ⟩ := exists_perm_of_card_fiber_eq κ ι fun a => by
      rw [← idxDegree_apply, ← idxDegree_apply, hι]
    rw [hσ, hsym]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_congr rfl fun ι hι => by rw [hfib ι (Finset.mem_filter.mp hι).2],
    Finset.sum_const, nsmul_eq_mul] at hc
  have hcard : ((Finset.univ.filter fun ι : Fin k → Idx m d => idxDegree ι = idxDegree κ).card
      : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨κ, by simp⟩).ne'
  simpa using (mul_eq_zero.mp hc).resolve_left hcard

/-- `Symᵏ H` is the space of tensors invariant under every permutation of the `k` copies
(over `ℂ`, characteristic zero). -/
theorem mem_symSub_iff (k : ℕ) (v : Copies m d k) :
    v ∈ symSub m d k ↔ ∀ (σ : Equiv.Perm (Fin k)) (ι : Fin k → Idx m d), v (ι ∘ σ) = v ι := by
  -- the permutation-invariant tensors form a subspace containing every tensor power
  let S : Submodule ℂ (Copies m d k) :=
    { carrier := {w | ∀ (σ : Equiv.Perm (Fin k)) (ι : Fin k → Idx m d), w (ι ∘ σ) = w ι}
      add_mem' := by
        intro a b ha hb σ ι
        simp [ha σ ι, hb σ ι]
      zero_mem' := by simp
      smul_mem' := by
        intro c a ha σ ι
        simp [ha σ ι] }
  have hle : symSub m d k ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩ σ ι
    exact Equiv.prod_comp σ fun j => x (ι j)
  constructor
  · exact fun hv => hle hv
  · intro hv
    -- `v − P v` is invariant and orthogonal to all tensor powers, hence zero
    have hw : v - symProj m d k v ∈ S :=
      S.sub_mem hv (hle ((symSub m d k).starProjection_apply_mem v))
    have hperp : v - symProj m d k v ∈ (symSub m d k)ᗮ :=
      (symSub m d k).sub_starProjection_mem_orthogonal v
    have h0 := eq_zero_of_perm_invariant_of_inner_tpow _ hw fun x =>
      (Submodule.mem_orthogonal' _ _).mp hperp _ (tpow_mem_symSub k x)
    rw [sub_eq_zero.mp h0]
    exact (symSub m d k).starProjection_apply_mem v

/-- The projector `symProj` onto `Symᵏ H` fixes every tensor power. -/
theorem symProj_tpow (k : ℕ) (x : Space m d) : symProj m d k (tpow k x) = tpow k x :=
  (symSub m d k).starProjection_eq_self_iff.mpr (tpow_mem_symSub k x)

/-- `symProj` fixes exactly the vectors of `Symᵏ H`. -/
theorem symProj_eq_self_iff (k : ℕ) (v : Copies m d k) : symProj m d k v = v ↔ v ∈ symSub m d k :=
  (symSub m d k).starProjection_eq_self_iff

/-- `0 ≤ symProj ≤ 1`. -/
theorem symProj_nonneg_le_one (k : ℕ) : 0 ≤ symProj m d k ∧ symProj m d k ≤ 1 :=
  ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.IsPositive.of_isStarProjection isStarProjection_starProjection),
    by
      rw [← Submodule.starProjection_top']
      exact Submodule.starProjection_le_starProjection_iff.mpr le_top⟩

/-- The projector onto a subspace of `Symᵏ H` lies below `symProj`. -/
theorem starProjection_le_symProj (k : ℕ) {K : Submodule ℂ (Copies m d k)} (hK : K ≤ symSub m d k) :
    K.starProjection ≤ symProj m d k :=
  Submodule.starProjection_le_starProjection_iff.mpr hK

/-- The multiset of entries of an index tuple, as a point of `Sym (Idx m d) k`. -/
def idxSym {k : ℕ} (ι : Fin k → Idx m d) : Sym (Idx m d) k :=
  ⟨Multiset.map ι Finset.univ.val, by simp⟩

/-- Every multiset of size `k` is the multiset of entries of some index tuple. -/
theorem idxSym_surjective (k : ℕ) : Function.Surjective (idxSym (m := m) (d := d) (k := k)) := by
  intro s
  obtain ⟨l, hl⟩ := Quotient.exists_rep s.1
  have hlen : l.length = k := by
    rw [← s.2, ← hl]
    rfl
  subst hlen
  refine ⟨fun j => l.get j, Subtype.ext ?_⟩
  simp only [idxSym, Fin.univ_val_map, List.ofFn_get]
  exact hl

/-- Permuting the positions does not change the multiset of entries. -/
theorem idxSym_comp_perm {k : ℕ} (ι : Fin k → Idx m d) (σ : Equiv.Perm (Fin k)) :
    idxSym (ι ∘ σ) = idxSym ι := by
  refine Subtype.ext ?_
  simp only [idxSym]
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Index tuples with the same multiset of entries differ by a permutation of the positions. -/
theorem exists_perm_of_idxSym_eq {k : ℕ} {ι ι' : Fin k → Idx m d} (h : idxSym ι = idxSym ι') :
    ∃ σ : Equiv.Perm (Fin k), ι' = ι ∘ σ := by
  refine exists_perm_of_card_fiber_eq ι ι' fun a => ?_
  have hc := congrArg (fun s : Sym (Idx m d) k => Multiset.count a s.1) h
  simp only [idxSym, Multiset.count_map] at hc
  simpa [Finset.card, Finset.filter_val, eq_comm] using hc

/-- The coordinate description of `Symᵏ H`: a function on multisets of size `k`, read off along
the multiset of entries of each index tuple. -/
def symCoord (k : ℕ) : (Sym (Idx m d) k → ℂ) →ₗ[ℂ] Copies m d k :=
  (WithLp.linearEquiv 2 ℂ ((Fin k → Idx m d) → ℂ)).symm.toLinearMap ∘ₗ
    LinearMap.funLeft ℂ ℂ idxSym

/-- `symCoord f` at `ι` is `f` at the multiset of entries of `ι`. -/
theorem symCoord_apply (k : ℕ) (f : Sym (Idx m d) k → ℂ) (ι : Fin k → Idx m d) :
    symCoord k f ι = f (idxSym ι) := rfl

/-- `symCoord` is injective, since every multiset of size `k` occurs. -/
theorem symCoord_injective (k : ℕ) : Function.Injective (symCoord (m := m) (d := d) k) := by
  intro f g h
  exact LinearMap.funLeft_injective_of_surjective _ _ _ (idxSym_surjective k)
    ((WithLp.linearEquiv 2 ℂ ((Fin k → Idx m d) → ℂ)).symm.injective h)

/-- `Symᵏ H` is the range of `symCoord`. -/
theorem range_symCoord (k : ℕ) : LinearMap.range (symCoord (m := m) (d := d) k) = symSub m d k := by
  ext v
  constructor
  · rintro ⟨f, rfl⟩
    rw [mem_symSub_iff]
    intro σ ι
    simp only [symCoord_apply, idxSym_comp_perm]
  · intro hv
    rw [mem_symSub_iff] at hv
    refine ⟨fun s => v (Function.surjInv (idxSym_surjective k) s), ?_⟩
    ext ι
    rw [symCoord_apply]
    obtain ⟨σ, hσ⟩ := exists_perm_of_idxSym_eq (Function.surjInv_eq (idxSym_surjective k) (idxSym ι))
    conv_rhs => rw [hσ]
    exact (hv σ _).symm

/-- `dim Symᵏ H = (N + k − 1 choose k)` with `N = md² = dim H` (multisets of size `k` in the `N`
coordinates). -/
theorem finrank_symSub (m d k : ℕ) :
    Module.finrank ℂ (symSub m d k) = Nat.choose (m * d * d + k - 1) k := by
  classical
  rw [← range_symCoord, LinearMap.finrank_range_of_inj (symCoord_injective k),
    Module.finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose]
  simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]

/-- On the triangle, `dim Sym²(ℂ²⁷) = 378`. -/
theorem finrank_symSub_three_three_two : Module.finrank ℂ (symSub 3 3 2) = 378 := by
  rw [finrank_symSub]; rfl

/-- On the square, `dim Sym²(ℂ¹⁶) = 136`. -/
theorem finrank_symSub_four_two_two : Module.finrank ℂ (symSub 4 2 2) = 136 := by
  rw [finrank_symSub]; rfl

/-! ## Tensor powers of operators -/

/-- The `k`-th tensor power `A^{⊗k}` of an operator `A` on `H`, in coordinates:
`(A^{⊗k} v)_ι = ∑_κ (∏_j A(e_{κ j})_{ι j}) v_κ`, with `e_p` the coordinate basis of `H`. -/
def tmap (k : ℕ) (A : Space m d →ₗ[ℂ] Space m d) : Op m d k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun ι =>
        ∑ κ : Fin k → Idx m d, (∏ j, A (EuclideanSpace.single (κ j) 1) (ι j)) * v κ
      map_add' := by
        intro v w
        ext ι
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        ext ι
        simp [Finset.mul_sum, mul_left_comm] }

/-- Coordinates of `A^{⊗k} v`, unfolded. -/
theorem tmap_apply (k : ℕ) (A : Space m d →ₗ[ℂ] Space m d) (v : Copies m d k)
    (ι : Fin k → Idx m d) :
    tmap k A v ι = ∑ κ : Fin k → Idx m d, (∏ j, A (EuclideanSpace.single (κ j) 1) (ι j)) * v κ :=
  rfl

/-- The coordinates of `A y` in the coordinate basis `e_p` of `H`:
`(A y)_i = ∑_p (A e_p)_i y_p`. -/
theorem apply_eq_sum_single (A : Space m d →ₗ[ℂ] Space m d) (y : Space m d) (i : Idx m d) :
    A y i = ∑ p, A (EuclideanSpace.single p 1) i * y p := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Idx m d) ℂ).sum_repr y]
  simp [map_sum, map_smul, mul_comm]

/-- `A^{⊗k}` on a coordinate basis vector: `(A^{⊗k} e_κ)_ι = ∏_j (A e_{κ j})_{ι j}`. -/
theorem tmap_single_apply (k : ℕ) (A : Space m d →ₗ[ℂ] Space m d) (κ ι : Fin k → Idx m d) :
    tmap k A (EuclideanSpace.single κ 1) ι = ∏ j, A (EuclideanSpace.single (κ j) 1) (ι j) := by
  rw [tmap_apply]
  simp [PiLp.single_apply]

/-- Two operators on `k` copies agree if they agree on the coordinate basis. -/
theorem op_ext {k : ℕ} {T S : Op m d k}
    (h : ∀ κ : Fin k → Idx m d, T (EuclideanSpace.single κ 1) = S (EuclideanSpace.single κ 1)) :
    T = S := by
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun _ ℂ).toBasis.ext fun κ => ?_
  simpa using h κ

/-- `A^{⊗k} x^{⊗k} = (A x)^{⊗k}`. -/
theorem tmap_tpow (k : ℕ) (A : Space m d →ₗ[ℂ] Space m d) (x : Space m d) :
    tmap k A (tpow k x) = tpow k (A x) := by
  ext ι
  rw [tmap_apply]
  -- expand each factor `(A x)_{ι j}` and multiply out the product of sums
  simp only [tpow, apply_eq_sum_single A x]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.prod_mul_distrib]

/-- `(A B)^{⊗k} = A^{⊗k} B^{⊗k}`. -/
theorem tmap_comp (k : ℕ) (A B : Space m d →ₗ[ℂ] Space m d) :
    tmap k (A ∘ₗ B) = tmap k A ∘L tmap k B := by
  refine op_ext fun κ => ?_
  ext ι
  rw [ContinuousLinearMap.comp_apply, tmap_single_apply, tmap_apply]
  simp only [LinearMap.comp_apply, tmap_single_apply]
  have h : ∀ j, A (B (EuclideanSpace.single (κ j) 1)) (ι j) =
      ∑ p, A (EuclideanSpace.single p 1) (ι j) * B (EuclideanSpace.single (κ j) 1) p :=
    fun j => apply_eq_sum_single A _ _
  simp only [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.prod_mul_distrib]

/-- `1^{⊗k} = 1`. -/
theorem tmap_id (k : ℕ) : tmap k (LinearMap.id : Space m d →ₗ[ℂ] Space m d) = 1 := by
  refine op_ext fun κ => ?_
  ext ι
  rw [tmap_single_apply]
  simp only [LinearMap.id_apply, PiLp.single_apply, one_apply_eq_self]
  by_cases h : ι = κ
  · simp [h]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- Matrix entries of an adjoint on `k` copies: `(T† e_κ)_ι = conj (T e_ι)_κ`. -/
theorem adjoint_single_apply {k : ℕ} (T : Op m d k) (κ ι : Fin k → Idx m d) :
    ContinuousLinearMap.adjoint T (EuclideanSpace.single κ 1) ι =
      conj (T (EuclideanSpace.single ι 1) κ) := by
  have h₁ := EuclideanSpace.inner_single_left ι (1 : ℂ)
    (ContinuousLinearMap.adjoint T (EuclideanSpace.single κ 1))
  have h₂ := EuclideanSpace.inner_single_right κ (1 : ℂ) (T (EuclideanSpace.single ι 1))
  rw [ContinuousLinearMap.adjoint_inner_right] at h₁
  rw [h₁] at h₂
  simpa using h₂

/-- Matrix entries of an adjoint on `H`: `(A† e_q)_p = conj (A e_p)_q`. -/
theorem linearAdjoint_single_apply (A : Space m d →ₗ[ℂ] Space m d) (q p : Idx m d) :
    LinearMap.adjoint A (EuclideanSpace.single q 1) p = conj (A (EuclideanSpace.single p 1) q) := by
  have h₁ := EuclideanSpace.inner_single_left p (1 : ℂ)
    (LinearMap.adjoint A (EuclideanSpace.single q 1))
  have h₂ := EuclideanSpace.inner_single_right q (1 : ℂ) (A (EuclideanSpace.single p 1))
  rw [LinearMap.adjoint_inner_right] at h₁
  rw [h₁] at h₂
  simpa using h₂

/-- `(A^{⊗k})† = (A†)^{⊗k}`. -/
theorem adjoint_tmap (k : ℕ) (A : Space m d →ₗ[ℂ] Space m d) :
    ContinuousLinearMap.adjoint (tmap k A) = tmap k (LinearMap.adjoint A) := by
  refine op_ext fun κ => ?_
  ext ι
  rw [adjoint_single_apply, tmap_single_apply, tmap_single_apply, map_prod]
  simp only [linearAdjoint_single_apply]

/-- `A^{⊗k}` maps `Symᵏ H` into itself. -/
theorem tmap_mem_symSub (k : ℕ) (A : Space m d →ₗ[ℂ] Space m d) {v : Copies m d k}
    (hv : v ∈ symSub m d k) : tmap k A v ∈ symSub m d k := by
  -- `A^{⊗k}` maps the spanning tensor powers to tensor powers
  have h : symSub m d k ≤ (symSub m d k).comap (tmap k A).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    simpa [tmap_tpow] using tpow_mem_symSub k (A x)
  exact h hv

/-- The tensor power of a linear isometry is a linear isometry: `‖A^{⊗k} v‖ = ‖v‖`. -/
theorem norm_tmap_of_isometry (k : ℕ) (A : Space m d →ₗᵢ[ℂ] Space m d) (v : Copies m d k) :
    ‖tmap k A.toLinearMap v‖ = ‖v‖ := by
  -- `A† A = 1`, hence `(A^{⊗k})† A^{⊗k} = (A† A)^{⊗k} = 1`
  have hA : LinearMap.adjoint A.toLinearMap ∘ₗ A.toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.id_apply]
    exact A.inner_map_map y x
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mpr ?_ v
  rw [adjoint_tmap, ← tmap_comp, hA, tmap_id]

end QuantumLoops.Core
