/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Core.Copies

/-!
# The 27 entries of `q` as vectors of `Sym² ℂ²⁷`

Each entry of `q(X, Y, Z) = (adj X − YZ, adj Y − ZX, adj Z − XY)` is a sum of five monomials
`± x_a x_b` with `a ≠ b`: two from a `2 × 2` minor of one block and three from a product of the
other two blocks. This file lists them (`monoSign`, `monoLeft`, `monoRight`), builds the vector
`qVec p ∈ Sym² ℂ²⁷` that represents the entry `q_p`, and computes the Gram matrix of these vectors:
distinct entries share no monomial, so `⟪qVec p, qVec p'⟫ = (5/2) δ_{pp'}`. This is the identity
`QQ† = (5/2)·1`, the Gram identity of `thm:power`.

## Main results

* `qMap_apply_eq_sum`: `q_p(x) = ∑ₜ sₜ x_{aₜ} x_{bₜ}` over the five monomials of entry `p`.
* `represents_qVec`: `qVec p` represents the entry `q_p`.
* `inner_qVec_qVec`: `⟪qVec p, qVec p'⟫ = if p = p' then 5/2 else 0`.

## Conventions

Coordinates `p = (l, i, j)` of `ℂ²⁷` are block, row, column, with indices in `Fin 3` read
cyclically. Entry `(i, j)` of `adj M` is `M_{j+1,i+1} M_{j+2,i+2} − M_{j+1,i+2} M_{j+2,i+1}`, and
block `l` of `q` is `adj x_l − x_{l+1} x_{l+2}`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Triangle

/-- The basis tensor `e_a ⊗ e_b` of `(ℂ²⁷)^{⊗2}`. -/
def basisPair (a b : Idx 3 3) : Copies 3 3 2 := EuclideanSpace.single ![a, b] 1

/-- The signs of the five monomials of an entry of `q`. -/
def monoSign : Fin 5 → ℂ := ![1, -1, -1, -1, -1]

/-- The first variable of each monomial of entry `p = (l, i, j)` of `q`. -/
def monoLeft (p : Idx 3 3) : Fin 5 → Idx 3 3 :=
  ![(p.1, p.2.2 + 1, p.2.1 + 1), (p.1, p.2.2 + 1, p.2.1 + 2), (p.1 + 1, p.2.1, 0),
    (p.1 + 1, p.2.1, 1), (p.1 + 1, p.2.1, 2)]

/-- The second variable of each monomial of entry `p = (l, i, j)` of `q`. -/
def monoRight (p : Idx 3 3) : Fin 5 → Idx 3 3 :=
  ![(p.1, p.2.2 + 2, p.2.1 + 2), (p.1, p.2.2 + 2, p.2.1 + 1), (p.1 + 2, 0, p.2.2),
    (p.1 + 2, 1, p.2.2), (p.1 + 2, 2, p.2.2)]

/-- The vector of `Sym² ℂ²⁷` representing entry `p` of `q`:
`∑ₜ (sₜ/2)(e_{aₜ} ⊗ e_{bₜ} + e_{bₜ} ⊗ e_{aₜ})`. -/
def qVec (p : Idx 3 3) : Copies 3 3 2 :=
  ∑ t, (monoSign t / 2) • (basisPair (monoLeft p t) (monoRight p t) +
    basisPair (monoRight p t) (monoLeft p t))

/-- Entry `p` of `q` is the sum of its five signed monomials. -/
theorem qMap_apply_eq_sum (x : Space 3 3) (p : Idx 3 3) :
    qMap x p = ∑ t, monoSign t * x (monoLeft p t) * x (monoRight p t) := by
  obtain ⟨l, i, j⟩ := p
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [qMap, ofBlocks, block, Matrix.adjugate_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_five, monoSign, monoLeft, monoRight] <;> ring

/-- Two monomials of entries of `q` with the same ordered pair of variables are the same monomial
of the same entry. -/
theorem mono_eq_iff (p p' : Idx 3 3) (t t' : Fin 5) :
    (monoLeft p t = monoLeft p' t' ∧ monoRight p t = monoRight p' t') ↔ (p = p' ∧ t = t') := by
  constructor
  · obtain ⟨l, i, j⟩ := p
    obtain ⟨l', i', j'⟩ := p'
    fin_cases t <;> fin_cases t' <;> simp [monoLeft, monoRight] <;> omega
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- No monomial of an entry of `q` is the reversed pair of variables of another (or the same)
monomial. -/
theorem mono_ne_swap (p p' : Idx 3 3) (t t' : Fin 5) :
    ¬(monoLeft p t = monoRight p' t' ∧ monoRight p t = monoLeft p' t') := by
  obtain ⟨l, i, j⟩ := p
  obtain ⟨l', i', j'⟩ := p'
  fin_cases t <;> fin_cases t' <;> simp [monoLeft, monoRight] <;> omega

/-- Pairing with `e_a ⊗ e_b` reads off a coordinate. -/
theorem inner_basisPair_left (a b : Idx 3 3) (v : Copies 3 3 2) :
    ⟪basisPair a b, v⟫_ℂ = v ![a, b] := by
  simp [basisPair, EuclideanSpace.inner_single_left]

/-- `⟪e_a ⊗ e_b, x ⊗ x⟫ = x_a x_b`. -/
theorem inner_basisPair_tpow (a b : Idx 3 3) (x : Space 3 3) :
    ⟪basisPair a b, tpow 2 x⟫_ℂ = x a * x b := by
  rw [inner_basisPair_left]
  simp [tpow, Fin.prod_univ_two]

/-- The basis tensors are orthonormal. -/
theorem inner_basisPair_basisPair (a b c d : Idx 3 3) :
    ⟪basisPair a b, basisPair c d⟫_ℂ = if a = c ∧ b = d then 1 else 0 := by
  rw [inner_basisPair_left]
  simp only [basisPair, PiLp.single_apply, Core.vecTwo_eq_iff]

/-- `e_a ⊗ e_b + e_b ⊗ e_a = (e_a + e_b)^{⊗2} − e_a^{⊗2} − e_b^{⊗2}`. -/
theorem basisPair_add_swap (a b : Idx 3 3) :
    basisPair a b + basisPair b a =
      tpow 2 (EuclideanSpace.single a 1 + EuclideanSpace.single b 1) -
        tpow 2 (EuclideanSpace.single a 1) - tpow 2 (EuclideanSpace.single b 1) := by
  ext ι
  simp only [basisPair, tpow, PiLp.add_apply, PiLp.sub_apply, PiLp.single_apply,
    Fin.prod_univ_two, Core.eq_vecTwo_iff]
  split_ifs <;> norm_num <;> tauto

/-- The symmetrized basis tensor lies in `Sym² ℂ²⁷`. -/
theorem basisPair_add_swap_mem (a b : Idx 3 3) :
    basisPair a b + basisPair b a ∈ symSub 3 3 2 := by
  rw [basisPair_add_swap]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_ <;>
    exact Submodule.subset_span ⟨_, rfl⟩

/-- `qVec p` lies in `Sym² ℂ²⁷`. -/
theorem qVec_mem_symSub (p : Idx 3 3) : qVec p ∈ symSub 3 3 2 :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (basisPair_add_swap_mem _ _)

/-- `⟪qVec p, x ⊗ x⟫ = q_p(x)`. -/
theorem inner_qVec_tpow (p : Idx 3 3) (x : Space 3 3) : ⟪qVec p, tpow 2 x⟫_ℂ = qMap x p := by
  rw [qMap_apply_eq_sum, qVec, sum_inner]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [inner_smul_left, inner_add_left, inner_basisPair_tpow, inner_basisPair_tpow]
  have hs : (starRingEnd ℂ) (monoSign t / 2) = monoSign t / 2 := by
    fin_cases t <;> simp [monoSign, map_ofNat]
  rw [hs]; ring

/-- The rows of `Q`: `qVec p` represents the entry `q_p` of `q`. -/
theorem represents_qVec (p : Idx 3 3) : Represents (qVec p) (qEntries p) :=
  ⟨qVec_mem_symSub p, fun x => inner_qVec_tpow p x⟩

/-- The Gram identity of `thm:power` follows because distinct entries of `q` share no monomial, and each is a
sum of five monomials `± x_a x_b` with `a ≠ b`, so `⟪qVec p, qVec p'⟫ = (5/2) δ_{pp'}`. -/
theorem inner_qVec_qVec (p p' : Idx 3 3) :
    ⟪qVec p, qVec p'⟫_ℂ = if p = p' then 5 / 2 else 0 := by
  simp only [qVec, sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, inner_basisPair_basisPair, mono_eq_iff]
  have hsw : ∀ t t', (monoRight p t = monoLeft p' t' ∧ monoLeft p t = monoRight p' t') ↔ False :=
    fun t t' => ⟨fun h => mono_ne_swap p p' t t' ⟨h.2, h.1⟩, False.elim⟩
  have hsw' : ∀ t t', (monoLeft p t = monoRight p' t' ∧ monoRight p t = monoLeft p' t') ↔ False :=
    fun t t' => ⟨fun h => mono_ne_swap p p' t t' h, False.elim⟩
  have hrr : ∀ t t', (monoRight p t = monoRight p' t' ∧ monoLeft p t = monoLeft p' t') ↔
      (p = p' ∧ t = t') := fun t t' => by rw [and_comm, mono_eq_iff]
  simp only [hsw, hsw', hrr, ite_false, add_zero, zero_add]
  by_cases h : p = p'
  · subst h
    simp [Fin.sum_univ_five, monoSign, map_ofNat]
    norm_num
  · simp [h]

/-! ## The map `Q` and its adjoint -/

/-- `qVec p ≠ 0`. -/
theorem qVec_ne_zero (p : Idx 3 3) : qVec p ≠ 0 := by
  intro h
  have := inner_qVec_qVec p p
  rw [h, inner_zero_left] at this
  norm_num at this

/-- The 27 vectors `qVec p` are linearly independent (they are pairwise orthogonal and nonzero). -/
theorem linearIndependent_qVec : LinearIndependent ℂ qVec :=
  linearIndependent_of_ne_zero_of_inner_eq_zero qVec_ne_zero fun p p' h => by
    simp [inner_qVec_qVec, h]

/-- The span of the 27 vectors `qVec p` has dimension `27`. -/
theorem finrank_span_qVec : Module.finrank ℂ (Submodule.span ℂ (Set.range qVec)) = 27 := by
  rw [finrank_span_eq_card linearIndependent_qVec]
  rfl

/-- The linear map `Q : (ℂ²⁷)^{⊗2} → ℂ²⁷` of `def:routes:omega`, `(Q v)_p = ⟪qVec p, v⟫`. Its rows
are the vectors `qVec p`, and `Q (x ⊗ x) = q(x)` (`Qlin_tpow`), the product differences of the
paper with the opposite sign. -/
def Qlin : Copies 3 3 2 →ₗ[ℂ] Space 3 3 where
  toFun v := WithLp.toLp 2 fun p => ⟪qVec p, v⟫_ℂ
  map_add' v w := by ext p; simp [inner_add_right]
  map_smul' c v := by ext p; simp [inner_smul_right]

theorem Qlin_apply (v : Copies 3 3 2) (p : Idx 3 3) : Qlin v p = ⟪qVec p, v⟫_ℂ := rfl

/-- `Q (x ⊗ x) = q(x)`. -/
theorem Qlin_tpow (x : Space 3 3) : Qlin (tpow 2 x) = qMap x := by
  ext p; rw [Qlin_apply, inner_qVec_tpow]

/-- `x ⊙ y = ((x + y)^{⊗2} − x^{⊗2} − y^{⊗2})/2`. -/
theorem symTensor_eq (x y : Space 3 3) :
    symTensor x y = (1 / 2 : ℂ) • (tpow 2 (x + y) - tpow 2 x - tpow 2 y) := by
  ext ι
  simp only [symTensor, tpow, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul,
    Fin.prod_univ_two]
  ring

/-- `Q((x ⊗ y + y ⊗ x)/2) = (q(x + y) − q(x) − q(y))/2`. -/
theorem Qlin_symTensor (x y : Space 3 3) :
    Qlin (symTensor x y) = (1 / 2 : ℂ) • (qMap (x + y) - qMap x - qMap y) := by
  rw [symTensor_eq, map_smul, map_sub, map_sub, Qlin_tpow, Qlin_tpow, Qlin_tpow]

/-- The adjoint `Q† w = ∑ₚ wₚ qVec p`. -/
def Qadj : Space 3 3 →ₗ[ℂ] Copies 3 3 2 where
  toFun w := ∑ p, w p • qVec p
  map_add' w w' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]

theorem Qadj_apply (w : Space 3 3) : Qadj w = ∑ p, w p • qVec p := rfl

/-- `⟪Q† w, v⟫ = ⟪w, Q v⟫`. -/
theorem inner_Qadj_left (w : Space 3 3) (v : Copies 3 3 2) :
    ⟪Qadj w, v⟫_ℂ = ⟪w, Qlin v⟫_ℂ := by
  rw [Qadj_apply, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_smul_left, Qlin_apply, RCLike.inner_apply, mul_comm]

/-- `Qadj` is the adjoint of `Q`. -/
theorem adjoint_Qlin : LinearMap.adjoint Qlin = Qadj :=
  ((LinearMap.eq_adjoint_iff Qadj Qlin).2 inner_Qadj_left).symm

/-- `Q Q† w = (5/2) w`. -/
theorem Qlin_Qadj (w : Space 3 3) : Qlin (Qadj w) = (5 / 2 : ℂ) • w := by
  ext p
  rw [Qlin_apply, Qadj_apply, inner_sum, PiLp.smul_apply, smul_eq_mul]
  simp only [inner_smul_right, inner_qVec_qVec, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- The Gram identity of `thm:power` is `QQ† = (5/2)·1` on `ℂ²⁷`. -/
theorem Qlin_comp_adjoint :
    Qlin ∘ₗ LinearMap.adjoint Qlin = (5 / 2 : ℂ) • LinearMap.id := by
  ext1 w
  rw [LinearMap.comp_apply, adjoint_Qlin, Qlin_Qadj]
  rfl

/-- `Q†` is injective. -/
theorem Qadj_injective : Function.Injective Qadj := by
  intro w w' h
  have := congrArg Qlin h
  rw [Qlin_Qadj, Qlin_Qadj] at this
  exact smul_right_injective _ (by norm_num) this

/-- The range of `Q†` is the span of the 27 vectors `qVec p`. -/
theorem range_Qadj : LinearMap.range Qadj = Submodule.span ℂ (Set.range qVec) := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    rw [Qadj_apply]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨EuclideanSpace.single p 1, ?_⟩
    rw [Qadj_apply]
    simp [PiLp.single_apply]

end QuantumLoops.Triangle
