/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Count.Centre
public import QuantumLoops.Tools.Extend
public import QuantumLoops.Core.Forms
public import QuantumLoops.Core.Frames
public import QuantumLoops.Triangle.QMono
public import QuantumLoops.Triangle.QRev

/-!
# Quadratic forms vanishing on the reference states of the triangle (`thm:forms`)

On the triangle `(m, d) = (3, 3)` the quadratic forms on `H = M₃(ℂ)³` that vanish at every
reference state are exactly the linear combinations of the 27 entries of
`q(X, Y, Z) = (adj X − YZ, adj Y − ZX, adj Z − XY)`. In vector language:
`W⁽²⁾ = unambSpace 3 3 2` equals the span of the vectors representing the entries of `q`.

## Main results

* `QuantumLoops.Triangle.formSpan_le_unambSpace`: the entries of `q` vanish on the reference
  states (adjugate rule).
* `QuantumLoops.Triangle.unambSpace_le_formSpan`: every vanishing form is a combination of them.
* `QuantumLoops.Triangle.space_eq`: `unambSpace 3 3 2 = formSpan qEntries`, the set-equality part
  of `thm:forms` (linear independence of the entries is proved with the Gram matrix of
  `thm:power`, elsewhere).

## Proof

A vanishing vector is split by the central characters (`Tools.classProj`) into three
classes; class `l` lives on the coordinate pairs of blocks `(l, l)`, `(l+1, l+2)`, `(l+2, l+1)`.
For a vector `w` of class `l` the form is `α(x_l) + β(x_{l+1}, x_{l+2})` with `β` bilinear. Loop
points give `β(Y, Z) = β(I, YZ)` on `SL(3)`; linearity and the fact that a linear form vanishing on
`SU(3)` is zero extend this to all matrices, so `β(Y, Z) = μ(YZ)` with `μ = β(I, ·)`. Adding the
form `μ ∘ q_l` leaves a form depending on block `l` alone and vanishing on `SU(3)`, hence zero
(`Tools.Extend.inner_tpow_eq_zero_of_su`). The cyclic cases are covered by
carrying the block index `l` through the argument.

The representing vectors `qVec p` of the entries of `q` (five signed monomials each) are those of
`thm:power` (`QuantumLoops.Triangle.QMono`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Triangle

namespace FormSpace

open Challenge.EntangledLoops

/-! ## Blocks -/

/-- For `det A = 1` and `ABC = I`, `adj A = BC`. -/
theorem adjugate_eq_of_mul {A B C : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det = 1)
    (h : A * B * C = 1) : A.adjugate = B * C := by
  calc A.adjugate = A.adjugate * (A * (B * C)) := by rw [← Matrix.mul_assoc A B C, h, Matrix.mul_one]
    _ = B * C := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hA, one_smul, Matrix.one_mul]

/-- The adjugate rule on the triangle: `q` vanishes at `(V₀, V₁, V₂)` with `Vₗ ∈ SU(3)` and
`V₀V₁V₂ = I`. -/
theorem qMap_ofBlocks_eq_zero (V : Fin 3 → Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hV : (List.ofFn fun l => (V l : Matrix (Fin 3) (Fin 3) ℂ)).prod = 1) :
    qMap (ofBlocks fun l => (V l : Matrix (Fin 3) (Fin 3) ℂ)) = 0 := by
  have hdet : ∀ l, (V l : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := fun l => (V l).2.2
  simp [List.ofFn_succ] at hV
  have h0 : (V 0 : Matrix (Fin 3) (Fin 3) ℂ) * V 1 * V 2 = 1 := by rw [Matrix.mul_assoc, hV]
  have h1 : (V 1 : Matrix (Fin 3) (Fin 3) ℂ) * V 2 * V 0 = 1 := mul_eq_one_comm.mp hV
  have h2 : (V 2 : Matrix (Fin 3) (Fin 3) ℂ) * V 0 * V 1 = 1 := by
    rw [Matrix.mul_assoc]; exact mul_eq_one_comm.mp (by rw [← Matrix.mul_assoc] at hV; exact hV)
  apply Core.ext_block
  intro l
  rw [block_qMap]
  fin_cases l
  · simp [adjugate_eq_of_mul (hdet 0) h0]
  · simp [adjugate_eq_of_mul (hdet 1) h1]
  · simp [adjugate_eq_of_mul (hdet 2) h2]

/-! ## The vectors representing the entries of `q` -/

/-! ## Pair tensors and the bilinear form of a vector -/

/-- The tensor `x ⊗ y` in coordinates. -/
def pairT {m d : ℕ} (x y : Space m d) : Copies m d 2 := WithLp.toLp 2 fun ι => x (ι 0) * y (ι 1)

/-- `x^{⊗2} = x ⊗ x`. -/
theorem tpow_two_eq_pairT {m d : ℕ} (x : Space m d) : tpow 2 x = pairT x x := by
  ext ι
  simp [tpow, pairT, Fin.prod_univ_two]

/-- `⟪u, x ⊗ y⟫ = ∑_{p,q} conj(u_{pq}) x_p y_q`. -/
theorem inner_pairT {m d : ℕ} (u : Copies m d 2) (x y : Space m d) :
    ⟪u, pairT x y⟫_ℂ = ∑ p, ∑ q, star (u ![p, q]) * x p * y q := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, pairT]
  rw [← (piFinTwoEquiv fun _ => Idx m d).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [piFinTwoEquiv_symm_apply, Pi.star_apply]
  rw [mul_comm, mul_assoc]
  rfl

/-- The bilinear form `(x, y) ↦ ⟪w, x ⊗ y⟫` of a vector `w` of two copies. -/
def bil (w : Copies 3 3 2) : Space 3 3 →ₗ[ℂ] Space 3 3 →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => ⟪w, pairT x y⟫_ℂ)
    (fun x x' y => by
      rw [← inner_add_right]; congr 1; ext ι; simp [pairT, add_mul])
    (fun c x y => by
      rw [smul_eq_mul, ← inner_smul_right]; congr 1; ext ι; simp [pairT, mul_assoc])
    (fun x y y' => by
      rw [← inner_add_right]; congr 1; ext ι; simp [pairT, mul_add])
    (fun c x y => by
      rw [smul_eq_mul, ← inner_smul_right]; congr 1; ext ι; simp [pairT]; ring)

/-- The bilinear form of `w` evaluated: `⟪w, x ⊗ y⟫`. -/
theorem bil_apply (w : Copies 3 3 2) (x y : Space 3 3) : bil w x y = ⟪w, pairT x y⟫_ℂ := rfl

/-- The quadratic form of `w` is the diagonal of its bilinear form. -/
theorem inner_tpow_eq_bil (w : Copies 3 3 2) (x : Space 3 3) :
    ⟪w, tpow 2 x⟫_ℂ = bil w x x := by
  rw [bil_apply, tpow_two_eq_pairT]

/-! ## Block embeddings and the three classes -/

/-- The vector of `H` with block `l` equal to `A` and the other blocks zero. -/
def embed (l : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Space 3 3 where
  toFun A := ofBlocks fun l' => if l' = l then A else 0
  map_add' A B := by ext ⟨l', i, j⟩; by_cases h : l' = l <;> simp [ofBlocks, h]
  map_smul' c A := by ext ⟨l', i, j⟩; by_cases h : l' = l <;> simp [ofBlocks, h]

/-- Coordinates of `embed l A`: those of `A` in block `l`, zero elsewhere. -/
theorem embed_apply (l : Fin 3) (A : Matrix (Fin 3) (Fin 3) ℂ) (p : Idx 3 3) :
    embed l A p = if p.1 = l then A p.2.1 p.2.2 else 0 := by
  by_cases h : p.1 = l <;> simp [embed, ofBlocks, h]

/-- Block `l` of `embed l A` is `A`. -/
theorem block_embed_self (l : Fin 3) (A : Matrix (Fin 3) (Fin 3) ℂ) : block (embed l A) l = A := by
  ext i j; simp [block, embed_apply]

/-- The vector with blocks `A, B, C` at `l, l+1, l+2`. -/
def pt (l : Fin 3) (A B C : Matrix (Fin 3) (Fin 3) ℂ) : Space 3 3 :=
  embed l A + embed (l + 1) B + embed (l + 2) C

/-- Every vector is `pt l` of its own blocks `l`, `l+1`, `l+2`. -/
theorem pt_block (l : Fin 3) (x : Space 3 3) :
    pt l (block x l) (block x (l + 1)) (block x (l + 2)) = x := by
  ext ⟨l', i, j⟩
  fin_cases l <;> fin_cases l' <;> simp [pt, embed_apply, block]

/-- Class `l` of block pairs: `(l, l)`, `(l+1, l+2)`, `(l+2, l+1)`. -/
def InClass (l a b : Fin 3) : Prop :=
  (a = l ∧ b = l) ∨ (a = l + 1 ∧ b = l + 2) ∨ (a = l + 2 ∧ b = l + 1)

/-- Membership in a class is decidable. -/
instance (l a b : Fin 3) : Decidable (InClass l a b) := by unfold InClass; infer_instance

/-- A vector of two copies supported on the coordinate pairs of class `l`. -/
def IsClass (l : Fin 3) (w : Copies 3 3 2) : Prop :=
  ∀ ι : Fin 2 → Idx 3 3, w ι ≠ 0 → InClass l (ι 0).1 (ι 1).1

/-- Blocks outside the class do not pair. -/
theorem bil_embed_eq_zero {l : Fin 3} {w : Copies 3 3 2} (hw : IsClass l w) {a b : Fin 3}
    (hab : ¬ InClass l a b) (A C : Matrix (Fin 3) (Fin 3) ℂ) :
    bil w (embed a A) (embed b C) = 0 := by
  rw [bil_apply, inner_pairT]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  by_cases hp : p.1 = a
  · by_cases hq : q.1 = b
    · have hz : w ![p, q] = 0 := by
        by_contra hne
        have := hw ![p, q] hne
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
        rw [hp, hq] at this
        exact hab this
      simp [hz]
    · simp [embed_apply, hq]
  · simp [embed_apply, hp]

/-- The form of a class-`l` vector at `(A, B, C)` placed at `l, l+1, l+2`:
`α(A) + β(B, C)`. -/
theorem inner_tpow_pt {l : Fin 3} {w : Copies 3 3 2} (hw : IsClass l w)
    (A B C : Matrix (Fin 3) (Fin 3) ℂ) :
    ⟪w, tpow 2 (pt l A B C)⟫_ℂ = bil w (embed l A) (embed l A) +
      (bil w (embed (l + 1) B) (embed (l + 2) C) + bil w (embed (l + 2) C) (embed (l + 1) B)) := by
  have n1 : ¬ InClass l l (l + 1) := by fin_cases l <;> decide
  have n2 : ¬ InClass l l (l + 2) := by fin_cases l <;> decide
  have n3 : ¬ InClass l (l + 1) l := by fin_cases l <;> decide
  have n4 : ¬ InClass l (l + 1) (l + 1) := by fin_cases l <;> decide
  have n5 : ¬ InClass l (l + 2) l := by fin_cases l <;> decide
  have n6 : ¬ InClass l (l + 2) (l + 2) := by fin_cases l <;> decide
  rw [inner_tpow_eq_bil, pt]
  simp only [map_add, LinearMap.add_apply]
  rw [bil_embed_eq_zero hw n1, bil_embed_eq_zero hw n2, bil_embed_eq_zero hw n3,
    bil_embed_eq_zero hw n4, bil_embed_eq_zero hw n5, bil_embed_eq_zero hw n6]
  ring

/-! ## Loop points -/

/-- The triple of `SL(3)` matrices with `A, B, C` at `l, l+1, l+2`. -/
def triSL (l : Fin 3) (A B C : Matrix.SpecialLinearGroup (Fin 3) ℂ) :
    Fin 3 → Matrix.SpecialLinearGroup (Fin 3) ℂ :=
  fun l' => if l' = l then A else if l' = l + 1 then B else C

/-- If `ABC = I`, the triple placed at `l, l+1, l+2` has product `I` in link order. -/
theorem prod_triSL (l : Fin 3) {A B C : Matrix.SpecialLinearGroup (Fin 3) ℂ} (h : A * B * C = 1) :
    (List.ofFn (triSL l A B C)).prod = 1 := by
  fin_cases l <;> simp [triSL, List.ofFn_succ]
  · rw [← mul_assoc, h]
  · exact mul_eq_one_comm.mp h
  · rw [← mul_assoc]; exact mul_eq_one_comm.mp (by rw [← mul_assoc]; exact h)

/-- The vector with blocks `triSL l A B C` is `pt l A B C`. -/
theorem ofBlocks_triSL (l : Fin 3) (A B C : Matrix.SpecialLinearGroup (Fin 3) ℂ) :
    (ofBlocks fun l' => ((triSL l A B C l' : Matrix.SpecialLinearGroup (Fin 3) ℂ) :
      Matrix (Fin 3) (Fin 3) ℂ)) = pt l A B C := by
  ext ⟨l', i, j⟩
  fin_cases l <;> fin_cases l' <;> simp [triSL, pt, embed_apply, ofBlocks]

/-- A form vanishing on the reference states vanishes at `(A, B, C)` placed at `l, l+1, l+2`
whenever `A, B, C ∈ SL(3)` and `ABC = I` (extension to complex determinant-one frames). -/
theorem inner_pt_eq_zero {w : Copies 3 3 2} (hw : ∀ g : Frames 3 3, ⟪w, tpow 2 (refState g)⟫_ℂ = 0)
    (l : Fin 3) {A B C : Matrix.SpecialLinearGroup (Fin 3) ℂ} (h : A * B * C = 1) :
    ⟪w, tpow 2 (pt l A B C)⟫_ℂ = 0 := by
  have := Tools.Extend.inner_tpow_eq_zero_of_prod w hw 1 (triSL l A B C) (prod_triSL l h)
  rwa [one_smul, ofBlocks_triSL] at this

/-! ## A linear form vanishing on `SU(3)` -/

/-- A linear form on `M₃(ℂ)` vanishing on `SU(3)` is zero. -/
theorem linearMap_eq_zero_of_su (L : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ)
    (h : ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, L U = 0) : L = 0 := by
  have hL : ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
      L M = ∑ i, ∑ j, L (Matrix.single i j 1) * M i j := by
    intro M
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  have hc := Count.eq_zero_of_sum_mul_specialUnitary
    (c := fun i j => L (Matrix.single i j 1)) fun U hU => by rw [← hL, h U hU]
  ext M
  rw [hL]
  simp [show ∀ i j, L (Matrix.single i j 1) = 0 from fun i j => congrFun (congrFun hc i) j]

/-! ## One class -/

/-- The bilinear part `β(B, C)` of a class-`l` vector, on the blocks `l+1`, `l+2`. -/
def betaL (w : Copies 3 3 2) (l : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ :=
  (bil w).compl₁₂ (embed (l + 1)) (embed (l + 2)) +
    ((bil w).compl₁₂ (embed (l + 2)) (embed (l + 1))).flip

/-- `β(B, C)` evaluated through the bilinear form of `w`. -/
theorem betaL_apply (w : Copies 3 3 2) (l : Fin 3) (B C : Matrix (Fin 3) (Fin 3) ℂ) :
    betaL w l B C = bil w (embed (l + 1) B) (embed (l + 2) C) +
      bil w (embed (l + 2) C) (embed (l + 1) B) := rfl

/-- The vector representing `μ ∘ q_l` with `μ = β(I, ·)`. -/
def muVec (w : Copies 3 3 2) (l : Fin 3) : Copies 3 3 2 :=
  ∑ c : Fin 3 × Fin 3, star (betaL w l 1 (Matrix.single c.1 c.2 1)) • qVec (l, c.1, c.2)

/-- `⟪muVec w l, x ⊗ x⟫ = μ(q_l(x))` with `μ = β(I, ·)`. -/
theorem inner_muVec_tpow (w : Copies 3 3 2) (l : Fin 3) (x : Space 3 3) :
    ⟪muVec w l, tpow 2 x⟫_ℂ = betaL w l 1 (block (qMap x) l) := by
  rw [muVec, sum_inner]
  conv_rhs => rw [Matrix.matrix_eq_sum_single (block (qMap x) l)]
  simp only [inner_smul_left, inner_qVec_tpow, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (block (qMap x) l i j) =
      block (qMap x) l i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  simp [block]

/-- `μ ∘ q_l` is a combination of entries of `q`. -/
theorem muVec_mem_formSpan (w : Copies 3 3 2) (l : Fin 3) : muVec w l ∈ formSpan qEntries :=
  Submodule.sum_mem _ fun c _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, c.1, c.2), represents_qVec _⟩)

/-- `muVec w l` lies in `Sym² H`. -/
theorem muVec_mem_symSub (w : Copies 3 3 2) (l : Fin 3) : muVec w l ∈ symSub 3 3 2 :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (qVec_mem_symSub _)

/-- Block `l` read as a single `3 × 3` matrix: the restriction of a vector of two copies. -/
def restrict (u : Copies 3 3 2) (l : Fin 3) : Copies 1 3 2 :=
  WithLp.toLp 2 fun ι => u ![(l, (ι 0).2), (l, (ι 1).2)]

/-- The form of `restrict u l` at `A` is the form of `u` at `A` placed in block `l`. -/
theorem inner_restrict (u : Copies 3 3 2) (l : Fin 3) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    ⟪restrict u l, tpow 2 (ofBlocks fun _ => A)⟫_ℂ = ⟪u, tpow 2 (embed l A)⟫_ℂ := by
  rw [tpow_two_eq_pairT, tpow_two_eq_pairT, inner_pairT, inner_pairT]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_one, embed_apply]
  -- only the coordinates in block `l` contribute on the right
  conv_rhs => rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [Finset.sum_eq_single l (fun c _ hc => by simp [hc]) (by simp)]
  simp [restrict, ofBlocks]

/-- The neighboring-link case in the proof of `thm:forms` (b). A vector of `W⁽²⁾` supported on class `l`
is a combination of the vectors representing the entries of block `l` of `q`. -/
theorem mem_formSpan_of_isClass {l : Fin 3} {w : Copies 3 3 2} (hw : w ∈ unambSpace 3 3 2)
    (hc : IsClass l w) : w ∈ formSpan qEntries := by
  have href := Count.inner_tpow_refState_of_mem_unambSpace hw
  -- `β(Y, Z) = β(I, YZ)` for `Y, Z ∈ SL(3)`, from the loop points `((YZ)⁻¹, Y, Z)`, `((YZ)⁻¹, I, YZ)`
  have hSL : ∀ Y Z : Matrix.SpecialLinearGroup (Fin 3) ℂ,
      betaL w l Y Z = betaL w l 1 ((Y : Matrix (Fin 3) (Fin 3) ℂ) * Z) := by
    intro Y Z
    have e1 := inner_pt_eq_zero href l (A := (Y * Z)⁻¹) (B := Y) (C := Z) (by group)
    have e2 := inner_pt_eq_zero href l (A := (Y * Z)⁻¹) (B := 1) (C := Y * Z) (by group)
    rw [inner_tpow_pt hc] at e1 e2
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at e1 e2
    rw [betaL_apply, betaL_apply]
    linear_combination e1 - e2
  -- extend in `Y` for `Z ∈ SU(3)`: a linear form in `Y` vanishing on `SU(3)`
  have hZ : ∀ Z ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ Y,
      betaL w l Y Z = betaL w l 1 (Y * Z) := by
    intro Z hZ Y
    have hL := linearMap_eq_zero_of_su
      ((betaL w l).flip Z - (betaL w l 1).comp (LinearMap.mulRight ℂ Z)) fun U hU => by
        simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.comp_apply,
          LinearMap.mulRight_apply]
        rw [sub_eq_zero]
        exact hSL ⟨U, hU.2⟩ ⟨Z, hZ.2⟩
    have := LinearMap.congr_fun hL Y
    simpa [sub_eq_zero] using this
  -- extend in `Z` for every `Y`: `β(Y, Z) = μ(YZ)` with `μ = β(I, ·)`
  have hall : ∀ Y Z, betaL w l Y Z = betaL w l 1 (Y * Z) := by
    intro Y Z
    have hL := linearMap_eq_zero_of_su
      (betaL w l Y - (betaL w l 1).comp (LinearMap.mulLeft ℂ Y)) fun U hU => by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
        rw [sub_eq_zero]
        exact hZ U hU Y
    have := LinearMap.congr_fun hL Z
    simpa [sub_eq_zero] using this
  -- `α(U) + μ(adj U) = 0` on `SU(3)`, from the loop point `(U, I, U⁻¹)`
  have hα : ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ,
      bil w (embed l U) (embed l U) + betaL w l 1 U.adjugate = 0 := by
    intro U hU
    obtain ⟨V, rfl⟩ : ∃ V : Matrix.SpecialLinearGroup (Fin 3) ℂ, (V : Matrix (Fin 3) (Fin 3) ℂ) = U :=
      ⟨⟨U, (Matrix.mem_specialUnitaryGroup_iff.mp hU).2⟩, rfl⟩
    have e := inner_pt_eq_zero href l (A := V) (B := 1) (C := V⁻¹) (by rw [mul_one, mul_inv_cancel])
    rw [inner_tpow_pt hc, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.SpecialLinearGroup.coe_one] at e
    exact e
  -- the form of `w + μ ∘ q_l` depends on block `l` alone
  have hform : ∀ x, ⟪w + muVec w l, tpow 2 x⟫_ℂ =
      bil w (embed l (block x l)) (embed l (block x l)) + betaL w l 1 (block x l).adjugate := by
    intro x
    have hx := inner_tpow_pt hc (block x l) (block x (l + 1)) (block x (l + 2))
    rw [pt_block] at hx
    have hb := hall (block x (l + 1)) (block x (l + 2))
    rw [betaL_apply] at hb
    rw [inner_add_left, hx, hb, inner_muVec_tpow, block_qMap, map_sub]
    ring
  -- so it vanishes on `SU(3)` in block `l`, hence everywhere (extension to complex determinant-one frames)
  have hres : ∀ y : Space 1 3, ⟪restrict (w + muVec w l) l, tpow 2 y⟫_ℂ = 0 :=
    Tools.Extend.inner_tpow_eq_zero_of_su _ fun U hU => by
      rw [inner_restrict, hform, block_embed_self]
      exact hα U hU
  have hzero : ∀ x, ⟪w + muVec w l, tpow 2 x⟫_ℂ = 0 := by
    intro x
    rw [hform, ← block_embed_self l (block x l), ← hform, ← inner_restrict]
    exact hres _
  have hu : w + muVec w l = 0 :=
    Core.eq_zero_of_inner_tpow
      (Submodule.add_mem _ (Submodule.mem_inf.mp hw).1 (muVec_mem_symSub w l)) hzero
  rw [eq_neg_of_add_eq_zero_left hu]
  exact Submodule.neg_mem _ (muVec_mem_formSpan w l)

/-! ## The three classes -/

/-- The central key of class `l`, that of the link-count vector `2 e_l`. -/
def classKey (l : Fin 3) : Fin 3 → ZMod 3 := Tools.linkKey 3 (fun l' => if l' = l then 2 else 0)

/-- The link counts of a pair of coordinates. -/
theorem linkCount_two (ι : Fin 2 → Idx 3 3) (l : Fin 3) :
    Tools.linkCount ι l = (if (ι 0).1 = l then 1 else 0) + (if (ι 1).1 = l then 1 else 0) := by
  rw [Tools.linkCount, Finset.card_filter, Fin.sum_univ_two]

/-- A coordinate pair has the key of class `l` exactly when its blocks lie in class `l`. -/
theorem linkKey_linkCount_eq_iff (ι : Fin 2 → Idx 3 3) (l : Fin 3) :
    Tools.linkKey 3 (Tools.linkCount ι) = classKey l ↔ InClass l (ι 0).1 (ι 1).1 := by
  have h : Tools.linkCount ι =
      fun l' => (if (ι 0).1 = l' then 1 else 0) + (if (ι 1).1 = l' then 1 else 0) :=
    funext (linkCount_two ι)
  rw [h]
  generalize (ι 0).1 = a
  generalize (ι 1).1 = b
  fin_cases a <;> fin_cases b <;> fin_cases l <;> decide

/-- A class projection is supported on its class. -/
theorem isClass_classProj (l : Fin 3) (v : Copies 3 3 2) :
    IsClass l (Tools.classProj (classKey l) v) := by
  intro ι hι
  rw [← linkKey_linkCount_eq_iff]
  by_contra h
  exact hι (by simp [Tools.classProj, h])

/-- Each pair of blocks lies in exactly one class. -/
theorem ite_inClass_sum (a b : Fin 3) (z : ℂ) :
    (((if InClass 0 a b then z else 0) + if InClass 1 a b then z else 0) +
      if InClass 2 a b then z else 0) = z := by
  fin_cases a <;> fin_cases b <;> simp [InClass]

/-- Every coordinate pair lies in exactly one class, so the three class projections add up to the
identity. -/
theorem sum_classProj (v : Copies 3 3 2) :
    ∑ l : Fin 3, Tools.classProj (classKey l) v = v := by
  ext ι
  simp only [Tools.classProj, Fin.sum_univ_three, linkKey_linkCount_eq_iff]
  exact ite_inClass_sum _ _ _

end FormSpace

open Challenge.EntangledLoops FormSpace

/-- `thm:forms`, easy inclusion: every vector representing an entry of `q` lies in `W⁽²⁾`,
since the entries of `q` vanish at the reference states (adjugate rule). -/
theorem formSpan_le_unambSpace : formSpan qEntries ≤ unambSpace 3 3 2 := by
  rw [formSpan, Submodule.span_le]
  rintro w ⟨p, hw⟩
  refine Submodule.mem_inf.mpr ⟨hw.1, ?_⟩
  -- the form of `w` vanishes at the reference states
  have h0 : ∀ g : Frames 3 3, ⟪w, tpow 2 (refState g)⟫_ℂ = 0 := by
    refine (Core.inner_tpow_refState_eq_zero_iff 2 w).mpr fun V hV => ?_
    rw [hw.2, qEntries, qMap_ofBlocks_eq_zero V hV]
    rfl
  rw [Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨g, rfl⟩ := hu
    exact inner_eq_zero_symm.mp (h0 g)
  | zero => exact inner_zero_left _
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]

/-- `thm:forms`, hard inclusion: every vector of `W⁽²⁾` (a quadratic form vanishing at all
reference states) lies in the span of the vectors representing the entries of `q`. -/
theorem unambSpace_le_formSpan : unambSpace 3 3 2 ≤ formSpan qEntries := by
  intro v hv
  rw [← sum_classProj v]
  exact Submodule.sum_mem _ fun l _ =>
    mem_formSpan_of_isClass (Tools.classProj_mem_unambSpace _ hv) (isClass_classProj l v)

/-- `thm:forms`: the quadratic forms on `H = M₃(ℂ)³` vanishing at every reference state are
exactly the linear combinations of the 27 entries of `q`; in vectors, `W⁽²⁾` is the span of the
vectors representing the entries of `q`. -/
theorem space_eq : unambSpace 3 3 2 = formSpan qEntries :=
  le_antisymm unambSpace_le_formSpan formSpan_le_unambSpace

end QuantumLoops.Triangle
