/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Square.SpaceSL2
public import QuantumLoops.Tools.Extend
public import QuantumLoops.Core.Forms
public import QuantumLoops.Core.Tests
public import QuantumLoops.Square.Forms
public import QuantumLoops.Square.Relation

/-!
# Quadratic forms vanishing on the reference states of the square (`thm:forms`)

On the square, `(m, d) = (4, 2)`, write `x = (A, B, C, D) ∈ M₂(ℂ)⁴`. The eleven quadratic forms of
`forms11` are the entries of `P = AB − adj(CD)` and `R = BC − adj(DA)` and the determinant
differences `ρ₁ = det A − det C`, `ρ₂ = det B − det D`, `ρ₀ = det A + det C − det B − det D`.

## Main results

* `QuantumLoops.Square.inner_tpow_refState_eq_zero_iff_forms11`: a quadratic form `x ↦ ⟪v, x ⊗ x⟫`
  vanishes at every reference state if and only if it is a linear combination of the eleven forms
  (vanishing direction of `thm:forms` (b)).
* `QuantumLoops.Square.unambSpace_four_two_two_eq`: `W_{4,2} = W₁₁`, that is
  `unambSpace 4 2 2 = formSpan forms11` (`thm:forms` (b); the dimension `11` is
  proved in `QuantumLoops.Square.Forms`).

## Proof

By extension to complex determinant-one frames (`QuantumLoops.Tools.Extend.inner_tpow_eq_zero_of_prod`) the form vanishes at
every quadruple of `SL₂(ℂ)` with product `1`. Writing the form through the bilinear forms
`blockForm v l l'` between blocks, the sign changes `(A, B, C, D) ↦ (±A, ±B, ±C, ±D)` with an even
number of signs (the centre of the frame group) separate the single-block, adjacent and opposite
terms, each of which then vanishes on the loops; `QuantumLoops.Square.SqSpace.single_eq`,
`adjacent_eq` and `opposite_eq_zero` identify them. The vector statement follows because a vector of
`Sym² H` is determined by its form (`QuantumLoops.Core.eq_of_inner_tpow`). The easy inclusion uses
that the eleven forms vanish on `Σ` (`forms11_refState`); representing vectors of the eleven forms are
produced here from those of the products of two coordinates (`hasRep_forms11`), without explicit
coefficients.

## Forms on one or two links

The forms are defined in the namespace `QuantumLoops.Square.SqSpace`: `blockForm`, `pairForm`,
`inner_tpow_eq_sum_blockForm`, `pieces_eq_zero` (the centre split), `coeff11` (the coefficients),
`inner_tpow_eq_sum_coeff11` (the core), `forms11_refState`, `hasRep_forms11`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops QuantumLoops.Core

namespace QuantumLoops.Square.SqSpace

/-! ## Blocks -/

/-! ## The bilinear forms between blocks -/

/-- The bilinear form between blocks `l` and `l'` carried by `v`:
`(Y, Z) ↦ ∑ conj(v_{(l,i,j),(l',k,m)}) Y_{ij} Z_{km}`. -/
def blockForm (v : Copies 4 2 2) (l l' : Fin 4) : M2 →ₗ[ℂ] M2 →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun Y Z => ∑ i, ∑ j, ∑ k, ∑ n, star (v ![(l, i, j), (l', k, n)]) * Y i j * Z k n)
    (fun Y Y' Z => by
      simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c Y Z => by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun Y Z Z' => by
      simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c Y Z => by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- The form of `v` through the bilinear forms between blocks:
`⟪v, x ⊗ x⟫ = ∑_{l,l'} blockForm v l l' (x_l, x_{l'})`. -/
theorem inner_tpow_eq_sum_blockForm (v : Copies 4 2 2) (x : Space 4 2) :
    ⟪v, tpow 2 x⟫_ℂ = ∑ l, ∑ l', blockForm v l l' (block x l) (block x l') := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, tpow, Fin.prod_univ_two]
  rw [← (piFinTwoEquiv fun _ => Idx 4 2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv_symm_apply, Fintype.sum_prod_type, blockForm, LinearMap.mk₂_apply,
    block]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun l' _ => ?_
  simp [Pi.star_apply]
  ring

/-- The form of a vector orthogonal to every reference state vanishes on `Σ` (by
extension to complex determinant-one frames), written through the block forms. -/
theorem sum_blockForm_eq_zero {v : Copies 4 2 2}
    (h : ∀ g : Frames 4 2, ⟪v, tpow 2 (refState g)⟫_ℂ = 0) {A B C D : M2}
    (hl : InLoop A B C D) :
    ∑ l, ∑ l', blockForm v l l' (![A, B, C, D] l) (![A, B, C, D] l') = 0 := by
  obtain ⟨hA, hB, hC, hD, hP⟩ := hl
  let X : Fin 4 → Matrix.SpecialLinearGroup (Fin 2) ℂ := ![⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩, ⟨D, hD⟩]
  have hX : (List.ofFn X).prod = 1 := by
    apply Subtype.ext
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    exact (by simpa [Matrix.mul_assoc] using hP : A * (B * (C * D)) = 1)
  have e := Tools.Extend.inner_tpow_eq_zero_of_prod v h 1 X hX
  have hXA : (fun l => (X l : M2)) = ![A, B, C, D] := by
    funext l; fin_cases l <;> rfl
  rw [one_smul, hXA, inner_tpow_eq_sum_blockForm] at e
  simpa using e

/-- The symmetrized bilinear form between blocks `l` and `l'`. -/
def pairForm (v : Copies 4 2 2) (l l' : Fin 4) : M2 →ₗ[ℂ] M2 →ₗ[ℂ] ℂ :=
  blockForm v l l' + (blockForm v l' l).flip

/-- The sixteen block terms, grouped: single blocks, adjacent pairs, opposite pairs. -/
theorem sum_blockForm_four (v : Copies 4 2 2) (A B C D : M2) :
    ∑ l, ∑ l', blockForm v l l' (![A, B, C, D] l) (![A, B, C, D] l') =
      (blockForm v 0 0 A A + blockForm v 1 1 B B + blockForm v 2 2 C C + blockForm v 3 3 D D) +
      (pairForm v 0 1 A B + pairForm v 2 3 C D) + (pairForm v 1 2 B C + pairForm v 3 0 D A) +
      (pairForm v 0 2 A C + pairForm v 1 3 B D) := by
  simp only [Fin.sum_univ_four, pairForm, LinearMap.add_apply, LinearMap.flip_apply]
  simp
  ring

/-- `Σ` is invariant under changing the signs of the last two blocks. -/
theorem InLoop.neg_neg_right {A B C D : M2} (h : InLoop A B C D) : InLoop A B (-C) (-D) := by
  obtain ⟨hA, hB, hC, hD, hP⟩ := h
  exact ⟨hA, hB, by simp [Matrix.det_neg, hC], by simp [Matrix.det_neg, hD], by simpa using hP⟩

/-- `Σ` is invariant under changing the signs of the middle two blocks. -/
theorem InLoop.neg_neg_mid {A B C D : M2} (h : InLoop A B C D) : InLoop A (-B) (-C) D := by
  obtain ⟨hA, hB, hC, hD, hP⟩ := h
  exact ⟨hA, by simp [Matrix.det_neg, hB], by simp [Matrix.det_neg, hC], hD, by simpa using hP⟩

/-- `Σ` is invariant under changing the signs of the second and fourth blocks. -/
theorem InLoop.neg_neg_alt {A B C D : M2} (h : InLoop A B C D) : InLoop A (-B) C (-D) := by
  obtain ⟨hA, hB, hC, hD, hP⟩ := h
  exact ⟨hA, by simp [Matrix.det_neg, hB], hC, by simp [Matrix.det_neg, hD], by simpa using hP⟩

/-- `Σ` is invariant under the cyclic rotation of the blocks. -/
theorem InLoop.rotate {A B C D : M2} (h : InLoop A B C D) : InLoop B C D A := by
  obtain ⟨hA, hB, hC, hD, hP⟩ := h
  refine ⟨hB, hC, hD, hA, ?_⟩
  have : A * (B * C * D) = 1 := by simpa only [Matrix.mul_assoc] using hP
  exact mul_eq_one_comm.mp this

/-- The centre splits the form: each of the four groups of terms vanishes on `Σ` separately. -/
theorem pieces_eq_zero {v : Copies 4 2 2}
    (h : ∀ g : Frames 4 2, ⟪v, tpow 2 (refState g)⟫_ℂ = 0) {A B C D : M2}
    (hl : InLoop A B C D) :
    blockForm v 0 0 A A + blockForm v 1 1 B B + blockForm v 2 2 C C + blockForm v 3 3 D D = 0 ∧
      pairForm v 0 1 A B + pairForm v 2 3 C D = 0 ∧
      pairForm v 1 2 B C + pairForm v 3 0 D A = 0 ∧
      pairForm v 0 2 A C + pairForm v 1 3 B D = 0 := by
  have e0 := sum_blockForm_eq_zero h hl
  have e1 := sum_blockForm_eq_zero h hl.neg_neg_right
  have e2 := sum_blockForm_eq_zero h hl.neg_neg_mid
  have e3 := sum_blockForm_eq_zero h hl.neg_neg_alt
  rw [sum_blockForm_four] at e0 e1 e2 e3
  simp only [map_neg, LinearMap.neg_apply, neg_neg] at e1 e2 e3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (e0 + e1 + e2 + e3) / 4
  · linear_combination (e0 + e1 - e2 - e3) / 4
  · linear_combination (e0 - e1 + e2 - e3) / 4
  · linear_combination (e0 - e1 - e2 + e3) / 4

/-- A linear form on `M₂(ℂ)` in terms of its values on matrix units. -/
theorem linear_expand (μ : M2 →ₗ[ℂ] ℂ) (Y : M2) :
    μ Y = ∑ i, ∑ j, Y i j * μ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- The coefficients of a form vanishing on the reference states, in the eleven forms. -/
def coeff11 (v : Copies 4 2 2) : Var11 → ℂ :=
  let c : Fin 4 → ℂ := fun l => blockForm v l l 1 1
  Sum.elim (Sum.elim (Sum.elim (fun ij => pairForm v 0 1 1 (Matrix.single ij.1 ij.2 1))
      (fun ij => pairForm v 1 2 1 (Matrix.single ij.1 ij.2 1)))
    ![(c 0 - c 2) / 2, (c 1 - c 3) / 2]) (fun _ => (c 0 + c 2) / 2)

/-- The square case of `thm:forms` (b): a form vanishing on the reference states is the combination
`coeff11 v` of the eleven forms. -/
theorem inner_tpow_eq_sum_coeff11 {v : Copies 4 2 2}
    (h : ∀ g : Frames 4 2, ⟪v, tpow 2 (refState g)⟫_ℂ = 0) (x : Space 4 2) :
    ⟪v, tpow 2 x⟫_ℂ = ∑ i, coeff11 v i * forms11 i x := by
  -- the four groups of terms, identified by the substitutions of `SpaceSL2`
  obtain ⟨hsingle, hsum⟩ := single_eq (fun l => blockForm v l l)
    fun A B C D hl => (pieces_eq_zero h hl).1
  have hP := adjacent_eq (pairForm v 0 1) (pairForm v 2 3)
    fun A B C D hl => (pieces_eq_zero h hl).2.1
  have hR := adjacent_eq (pairForm v 1 2) (pairForm v 3 0)
    fun A B C D hl => (pieces_eq_zero h hl.rotate.rotate.rotate).2.2.1
  obtain ⟨h02, h13⟩ := opposite_eq_zero (pairForm v 0 2) (pairForm v 1 3)
    fun A B C D hl => (pieces_eq_zero h hl).2.2.2
  have hx : ⟪v, tpow 2 x⟫_ℂ = ∑ l, ∑ l', blockForm v l l'
      (![block x 0, block x 1, block x 2, block x 3] l)
      (![block x 0, block x 1, block x 2, block x 3] l') := by
    rw [inner_tpow_eq_sum_blockForm]
    simp [Fin.sum_univ_four]
  rw [hx, sum_blockForm_four, hP, hR, h02, h13]
  simp only [Fin.sum_univ_four] at hsum
  rw [hsingle 0 (block x 0), hsingle 1 (block x 1), hsingle 2 (block x 2),
    hsingle 3 (block x 3)]
  rw [linear_expand (pairForm v 0 1 1), linear_expand (pairForm v 1 2 1)]
  simp only [coeff11, forms11, forms10, forms8, pForm, rForm, rho0, rho1, rho2,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    LinearMap.zero_apply]
  linear_combination ((block x 1).det + (block x 3).det) / 2 * hsum

/-! ## The eleven forms vanish on the reference states -/

/-- The eleven forms vanish on `Σ`. -/
theorem forms11_ofBlocks_eq_zero {A B C D : M2} (hl : InLoop A B C D) (i : Var11) :
    forms11 i (ofBlocks ![A, B, C, D]) = 0 := by
  have hl' := hl.rotate
  obtain ⟨hA, hB, hC, hD, hP⟩ := hl
  obtain ⟨-, -, -, -, hP'⟩ := hl'
  have hCD : (C * D).det = 1 := by rw [Matrix.det_mul, hC, hD, one_mul]
  have hDA : (D * A).det = 1 := by rw [Matrix.det_mul, hD, hA, one_mul]
  -- `AB = adj(CD)` and `BC = adj(DA)`
  have eP : A * B - (C * D).adjugate = 0 := by
    rw [sub_eq_zero]
    calc A * B = A * B * (C * D * (C * D).adjugate) := by
          rw [mul_adjugate_of_det_eq_one hCD, Matrix.mul_one]
      _ = A * B * C * D * (C * D).adjugate := by simp only [Matrix.mul_assoc]
      _ = (C * D).adjugate := by rw [hP, Matrix.one_mul]
  have eR : B * C - (D * A).adjugate = 0 := by
    rw [sub_eq_zero]
    calc B * C = B * C * (D * A * (D * A).adjugate) := by
          rw [mul_adjugate_of_det_eq_one hDA, Matrix.mul_one]
      _ = B * C * D * A * (D * A).adjugate := by simp only [Matrix.mul_assoc]
      _ = (D * A).adjugate := by rw [hP', Matrix.one_mul]
  rcases i with ((⟨i, j⟩ | ⟨i, j⟩) | k) | u
  · simp only [forms11, forms10, forms8, Sum.elim_inl, pForm, Core.block_ofBlocks]
    show (A * B - (C * D).adjugate) i j = 0
    rw [eP, Matrix.zero_apply]
  · simp only [forms11, forms10, forms8, Sum.elim_inl, Sum.elim_inr, rForm, Core.block_ofBlocks]
    show (B * C - (D * A).adjugate) i j = 0
    rw [eR, Matrix.zero_apply]
  · fin_cases k <;> simp [forms11, forms10, rho1, rho2, hA, hB, hC, hD]
  · simp [forms11, rho0, hA, hB, hC, hD]

/-! ## Representing vectors of the eleven forms -/

/-- A quadratic form has a representing vector in `Sym² H`. -/
def HasRep (f : Space 4 2 → ℂ) : Prop := ∃ w : Copies 4 2 2, Represents w f

/-- `HasRep` depends only on the values of the form. -/
theorem HasRep.congr {f g : Space 4 2 → ℂ} (hf : HasRep f) (h : ∀ x, f x = g x) : HasRep g := by
  obtain ⟨w, hw⟩ := hf
  exact ⟨w, hw.1, fun x => by rw [hw.2 x, h x]⟩

/-- Linear combinations of represented forms are represented. -/
theorem HasRep.lin {f g : Space 4 2 → ℂ} (hf : HasRep f) (hg : HasRep g) (a b : ℂ) :
    HasRep (fun x => a * f x + b * g x) := by
  obtain ⟨w, hw⟩ := hf
  obtain ⟨w', hw'⟩ := hg
  exact ⟨_, represents_add_smul hw hw' a b⟩

/-- The zero form is represented by `0`. -/
theorem hasRep_zero : HasRep (fun _ => 0) :=
  ⟨0, Submodule.zero_mem _, fun _ => inner_zero_left _⟩

/-- Finite sums of represented forms are represented. -/
theorem hasRep_sum {ι : Type} (s : Finset ι) (f : ι → Space 4 2 → ℂ)
    (hf : ∀ i ∈ s, HasRep (f i)) : HasRep (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasRep_zero
  | insert a s ha ih =>
    refine ((hf a (Finset.mem_insert_self a s)).lin
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) 1 1).congr fun x => ?_
    rw [Finset.sum_insert ha]; ring

/-- The product of two coordinates has a representing vector. -/
theorem hasRep_mul (p q : Idx 4 2) (a : ℂ) : HasRep (fun x => x p * x q * a) := by
  classical
  obtain ⟨w, hw⟩ := exists_represents (m := 4) (d := 2)
    (fun p' q' => if p' = p ∧ q' = q then a else 0)
  refine ⟨w, hw.1, fun x => ?_⟩
  rw [hw.2 x]
  simp [ite_and]
  ring

/-- A bilinear form between two blocks has a representing vector. -/
theorem hasRep_bilinear (β : M2 →ₗ[ℂ] M2 →ₗ[ℂ] ℂ) (l l' : Fin 4) :
    HasRep (fun x => β (block x l) (block x l')) := by
  refine (hasRep_sum Finset.univ _ fun i _ => hasRep_sum Finset.univ _ fun j _ =>
    hasRep_sum Finset.univ _ fun k _ => hasRep_sum Finset.univ _ fun n _ =>
      hasRep_mul (l, i, j) (l', k, n) (β (Matrix.single i j 1) (Matrix.single k n 1))).congr
    fun x => ?_
  rw [bilinear_expand β]
  rfl

/-- The entry `(i, j)` as a linear form. -/
def entryL (i j : Fin 2) : M2 →ₗ[ℂ] ℂ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Value of `entryL`. -/
@[simp] theorem entryL_apply (i j : Fin 2) (M : M2) : entryL i j M = M i j := rfl

/-- Every one of the eleven forms has a representing vector. -/
theorem hasRep_forms11 (i : Var11) : HasRep (forms11 i) := by
  -- `(Y, Z) ↦ (YZ)ᵢⱼ`, `(Y, Z) ↦ adj(YZ)ᵢⱼ` and `(Y, Z) ↦ (Y adj Z)₀₀`, so that `det Y` is the
  -- last at `(Y, Y)`
  let mulE : Fin 2 → Fin 2 → M2 →ₗ[ℂ] M2 →ₗ[ℂ] ℂ :=
    fun i j => (LinearMap.mul ℂ M2).compr₂ (entryL i j)
  let adjMulE : Fin 2 → Fin 2 → M2 →ₗ[ℂ] M2 →ₗ[ℂ] ℂ :=
    fun i j => (LinearMap.mul ℂ M2).compr₂ ((entryL i j).comp adj2)
  let detB : M2 →ₗ[ℂ] M2 →ₗ[ℂ] ℂ := ((LinearMap.mul ℂ M2).compl₂ adj2).compr₂ (entryL 0 0)
  have hdet : ∀ Y : M2, detB Y Y = Y.det := fun Y => by
    simp [detB, Matrix.mul_adjugate]
  have hdetRep : ∀ l, HasRep (fun x => (block x l).det) := fun l =>
    (hasRep_bilinear detB l l).congr fun x => hdet _
  rcases i with ((⟨i, j⟩ | ⟨i, j⟩) | k) | u
  · refine ((hasRep_bilinear (mulE i j) 0 1).lin (hasRep_bilinear (adjMulE i j) 2 3) 1 (-1)).congr
      fun x => ?_
    simp [forms11, forms10, forms8, pForm, mulE, adjMulE]
    ring
  · refine ((hasRep_bilinear (mulE i j) 1 2).lin (hasRep_bilinear (adjMulE i j) 3 0) 1 (-1)).congr
      fun x => ?_
    simp [forms11, forms10, forms8, rForm, mulE, adjMulE]
    ring
  · fin_cases k
    · exact ((hdetRep 0).lin (hdetRep 2) 1 (-1)).congr fun x => by
        simp [forms11, forms10, rho1]; ring
    · exact ((hdetRep 1).lin (hdetRep 3) 1 (-1)).congr fun x => by
        simp [forms11, forms10, rho2]; ring
  · exact ((((hdetRep 0).lin (hdetRep 2) 1 1).lin (hdetRep 1) 1 (-1)).lin (hdetRep 3) 1 (-1)).congr
      fun x => by simp [forms11, rho0]; ring

end QuantumLoops.Square.SqSpace

namespace QuantumLoops.Square

/-- Vanishing direction of `thm:forms` (b): the quadratic form `x ↦ ⟪v, x ⊗ x⟫` on `H_{4,2} = M₂(ℂ)⁴`
vanishes at every reference state if and only if it is a linear combination of the eleven forms
(the entries of `P` and `R`, `ρ₁`, `ρ₂`, `ρ₀`). -/
theorem inner_tpow_refState_eq_zero_iff_forms11 (v : Copies 4 2 2) :
    (∀ g : Frames 4 2, ⟪v, tpow 2 (refState g)⟫_ℂ = 0) ↔
      ∃ a : Var11 → ℂ, ∀ x : Space 4 2, ⟪v, tpow 2 x⟫_ℂ = ∑ i, a i * forms11 i x := by
  refine ⟨fun h => ⟨SqSpace.coeff11 v, SqSpace.inner_tpow_eq_sum_coeff11 h⟩, ?_⟩
  rintro ⟨a, ha⟩ g
  simp [ha, Square.forms11_refState]

/-- The spanning direction of `thm:forms` (b): every vector of `W_{4,2}` lies in the span of the
vectors representing the eleven forms. -/
theorem unambSpace_le_formSpan_forms11 : unambSpace 4 2 2 ≤ formSpan forms11 := by
  intro v hv
  obtain ⟨hsym, href⟩ := (mem_unambSpace_iff v).mp hv
  choose w hw using SqSpace.hasRep_forms11
  -- `v` and `∑ᵢ conj(aᵢ) wᵢ` lie in `Sym² H` and have the same form, so they are equal.
  let u : Copies 4 2 2 := ∑ i, star (SqSpace.coeff11 v i) • w i
  have hu : u ∈ formSpan forms11 :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hw i⟩)
  have hvu : v = u := eq_of_inner_tpow hsym (formSpan_le_symSub _ hu) fun x => by
    rw [SqSpace.inner_tpow_eq_sum_coeff11 href x, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, (hw i).2]
    simp
  exact hvu ▸ hu

/-- `thm:forms`: `W_{4,2} = W₁₁`. -/
theorem unambSpace_four_two_two_eq : unambSpace 4 2 2 = formSpan forms11 := by
  refine le_antisymm unambSpace_le_formSpan_forms11 ?_
  -- the easy inclusion: the eleven forms vanish on the reference states
  rw [formSpan, Submodule.span_le]
  rintro w ⟨i, hw⟩
  exact (mem_unambSpace_iff w).mpr ⟨hw.1, fun g => by rw [hw.2, Square.forms11_refState]⟩

end QuantumLoops.Square
