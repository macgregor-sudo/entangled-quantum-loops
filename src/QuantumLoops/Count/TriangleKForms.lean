/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Core.Copies

/-!
# Polynomial forms on `H` as vectors of `k` copies

A function `f` on `H = M_d(ℂ)^m` is a *form of degree `k`* (`IsForm k f`) if
`f(x) = ⟪u, x^{⊗k}⟫` for some vector `u` of `k` copies. Forms are closed under sums, scalar
multiples and products (degrees add); coordinates are forms of degree one and constants forms of
degree zero. A determinant of a matrix whose column `c` has entries that are forms of degree
`deg c` is then a form of degree `∑ deg c` (Leibniz formula), which is the degree count of
`note:threshold`. Projecting `u` onto `Symᵏ H` does not change the form, so every form has
a representing vector in `Symᵏ H`.

## Main results

* `QuantumLoops.Count.TriangleK.IsForm`, with `isForm_coord`, `isForm_const`, `IsForm.add`,
  `IsForm.smul`, `IsForm.sub`, `IsForm.mul`, `IsForm.sum`, `IsForm.prod`, `IsForm.det`.
* `QuantumLoops.Count.TriangleK.IsForm.exists_symSub`: a representing vector in `Symᵏ H`.
* `QuantumLoops.Count.TriangleK.colSplit` and its laws: the matrix `[P A | Q B]` whose first `j`
  columns are those of `P` and the others those of `Q`; left multiplication acts on both parts,
  and scaling the parts multiplies the determinant by `a^j b^{n-j}`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Count.TriangleK

variable {m d : ℕ}

/-! ## Forms of degree `k` -/

/-- `f` is a form of degree `k` on `H`: `f(x) = ⟪u, x^{⊗k}⟫` for a vector `u` of `k` copies. -/
def IsForm (k : ℕ) (f : Space m d → ℂ) : Prop :=
  ∃ u : Copies m d k, ∀ x, f x = ⟪u, tpow k x⟫_ℂ

/-- A coordinate `x ↦ x_p` is a form of degree one. -/
theorem isForm_coord (p : Idx m d) : IsForm 1 (fun x : Space m d => x p) := by
  refine ⟨EuclideanSpace.single (fun _ => p) 1, fun x => ?_⟩
  simp [EuclideanSpace.inner_single_left, tpow]

/-- A constant is a form of degree zero. -/
theorem isForm_const (a : ℂ) : IsForm 0 (fun _ : Space m d => a) := by
  refine ⟨EuclideanSpace.single (Fin.elim0 : Fin 0 → Idx m d) (conj a), fun x => ?_⟩
  simp [EuclideanSpace.inner_single_left, tpow]

/-- Sums of forms of degree `k` are forms of degree `k`. -/
theorem IsForm.add {k : ℕ} {f g : Space m d → ℂ} (hf : IsForm k f) (hg : IsForm k g) :
    IsForm k (fun x => f x + g x) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨u', hu'⟩ := hg
  exact ⟨u + u', fun x => by simp only; rw [hu, hu', inner_add_left]⟩

/-- Scalar multiples of forms of degree `k` are forms of degree `k`. -/
theorem IsForm.smul {k : ℕ} {f : Space m d → ℂ} (hf : IsForm k f) (c : ℂ) :
    IsForm k (fun x => c * f x) := by
  obtain ⟨u, hu⟩ := hf
  exact ⟨conj c • u, fun x => by simp only; rw [hu, inner_smul_left, Complex.conj_conj]⟩

/-- Differences of forms of degree `k` are forms of degree `k`. -/
theorem IsForm.sub {k : ℕ} {f g : Space m d → ℂ} (hf : IsForm k f) (hg : IsForm k g) :
    IsForm k (fun x => f x - g x) := by
  have := hf.add (hg.smul (-1))
  simpa [sub_eq_add_neg] using this

/-- The zero function is a form of every degree. -/
theorem isForm_zero (k : ℕ) : IsForm k (fun _ : Space m d => (0 : ℂ)) :=
  ⟨0, fun x => by rw [inner_zero_left]⟩

/-- Changing the name of the degree. -/
theorem IsForm.of_eq {k k' : ℕ} {f : Space m d → ℂ} (hf : IsForm k f) (h : k = k') :
    IsForm k' f := h ▸ hf

/-- The product of forms of degrees `a` and `b` is a form of degree `a + b`: split the `a + b`
copies into the first `a` and the last `b`. -/
theorem IsForm.mul {a b : ℕ} {f g : Space m d → ℂ} (hf : IsForm a f) (hg : IsForm b g) :
    IsForm (a + b) (fun x => f x * g x) := by
  classical
  obtain ⟨u, hu⟩ := hf
  obtain ⟨u', hu'⟩ := hg
  refine ⟨WithLp.toLp 2 fun ι => u (fun j => ι (Fin.castAdd b j)) *
    u' (fun j => ι (Fin.natAdd a j)), fun x => ?_⟩
  simp only
  rw [hu, hu']
  simp only [PiLp.inner_apply, RCLike.inner_apply, tpow]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (Fin.appendEquiv a b).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, Fin.prod_univ_add,
    map_mul]
  ring

/-- A finite sum of forms of degree `k` is a form of degree `k`. -/
theorem IsForm.sum {ι : Type*} (s : Finset ι) {k : ℕ} (f : ι → Space m d → ℂ)
    (hf : ∀ i ∈ s, IsForm k (f i)) : IsForm k (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isForm_zero (m := m) (d := d) k
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A finite product of forms of degrees `deg i` is a form of degree `∑ deg i`. -/
theorem IsForm.prod {ι : Type*} (s : Finset ι) (deg : ι → ℕ) (f : ι → Space m d → ℂ)
    (hf : ∀ i ∈ s, IsForm (deg i) (f i)) :
    IsForm (∑ i ∈ s, deg i) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isForm_const (m := m) (d := d) 1
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Degree count of a determinant (Leibniz formula): if every entry of column `c` is a form of
degree `deg c`, the determinant is a form of degree `∑_c deg c`. -/
theorem IsForm.det {n : ℕ} (M : Space m d → Matrix (Fin n) (Fin n) ℂ) (deg : Fin n → ℕ)
    (hM : ∀ r c, IsForm (deg c) (fun x => M x r c)) :
    IsForm (∑ c, deg c) (fun x => (M x).det) := by
  simp only [Matrix.det_apply']
  refine IsForm.sum _ _ fun σ _ => ?_
  refine IsForm.smul ?_ _
  exact IsForm.prod _ deg _ fun c _ => hM (σ c) c

/-- Every form of degree `k` is represented by a vector of `Symᵏ H`. -/
theorem IsForm.exists_symSub {k : ℕ} {f : Space m d → ℂ} (hf : IsForm k f) :
    ∃ v ∈ symSub m d k, ∀ x, ⟪v, tpow k x⟫_ℂ = f x := by
  obtain ⟨u, hu⟩ := hf
  refine ⟨(symSub m d k).starProjection u, Submodule.starProjection_apply_mem _ _, fun x => ?_⟩
  rw [hu, Submodule.inner_starProjection_left_eq_right,
    (Submodule.starProjection_eq_self_iff).mpr (Core.tpow_mem_symSub k x)]

/-! ## Entries of blocks and of block products -/

/-- An entry of a block is a form of degree one. -/
theorem isForm_block (l : Fin m) (r c : Fin d) :
    IsForm 1 (fun x : Space m d => block x l r c) :=
  isForm_coord (l, r, c)

/-- An entry of a product of two blocks is a form of degree two. -/
theorem isForm_block_mul (l l' : Fin m) (r c : Fin d) :
    IsForm 2 (fun x : Space m d => (block x l * block x l') r c) := by
  simp only [Matrix.mul_apply]
  exact IsForm.sum _ _ fun s _ => (isForm_block l r s).mul (isForm_block l' s c)

/-! ## Matrices split by columns -/

/-- `[P | Q]` at `j`: the first `j` columns are those of `P`, the others those of `Q`. With `A`,
`B` the first `j` and the last `n - j` columns of the identity, this is `[P A | Q B]`. -/
def colSplit {n : ℕ} (j : ℕ) (P Q : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r c => if (c : ℕ) < j then P r c else Q r c

/-- Entries of `[P | Q]`. -/
theorem colSplit_apply {n : ℕ} (j : ℕ) (P Q : Matrix (Fin n) (Fin n) ℂ) (r c : Fin n) :
    colSplit j P Q r c = if (c : ℕ) < j then P r c else Q r c := rfl

/-- `N [P | Q] = [N P | N Q]`. -/
theorem mul_colSplit {n : ℕ} (j : ℕ) (N P Q : Matrix (Fin n) (Fin n) ℂ) :
    N * colSplit j P Q = colSplit j (N * P) (N * Q) := by
  ext r c
  simp only [Matrix.mul_apply, colSplit_apply]
  split_ifs <;> rfl

/-- `[I | I] = I`. -/
theorem colSplit_one_one {n : ℕ} (j : ℕ) : colSplit j (1 : Matrix (Fin n) (Fin n) ℂ) 1 = 1 := by
  ext r c
  simp only [colSplit_apply]
  split_ifs <;> rfl

/-- Scaling the two parts: `[a P | b Q] = [P | Q] diag(a, …, a, b, …, b)`. -/
theorem colSplit_smul {n : ℕ} (j : ℕ) (a b : ℂ) (P Q : Matrix (Fin n) (Fin n) ℂ) :
    colSplit j (a • P) (b • Q) =
      colSplit j P Q * Matrix.diagonal (fun c : Fin n => if (c : ℕ) < j then a else b) := by
  ext r c
  simp only [Matrix.mul_diagonal, colSplit_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- `∏_{c < n} (if c < j then a else b) = a^j b^{n-j}` for `j ≤ n`. -/
theorem prod_ite_lt {n j : ℕ} (hj : j ≤ n) (a b : ℂ) :
    ∏ c : Fin n, (if (c : ℕ) < j then a else b) = a ^ j * b ^ (n - j) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < j then a else b) n,
    ← Finset.prod_range_mul_prod_Ico _ hj]
  congr 1
  · rw [Finset.prod_congr (g := fun _ => a) rfl fun i hi => by simp [Finset.mem_range.mp hi], Finset.prod_const,
      Finset.card_range]
  · rw [Finset.prod_congr (g := fun _ => b) rfl fun i hi => by simp [not_lt.mpr (Finset.mem_Ico.mp hi).1],
      Finset.prod_const, Nat.card_Ico]

/-- Column scaling: `det [a P | b Q] = a^j b^{n-j} det [P | Q]` for `j ≤ n`. -/
theorem det_colSplit_smul {n j : ℕ} (hj : j ≤ n) (a b : ℂ) (P Q : Matrix (Fin n) (Fin n) ℂ) :
    (colSplit j (a • P) (b • Q)).det = a ^ j * b ^ (n - j) * (colSplit j P Q).det := by
  rw [colSplit_smul, Matrix.det_mul, Matrix.det_diagonal, prod_ite_lt hj, mul_comm]

/-- Scaling the first part: `det [a P | Q] = a^j det [P | Q]` for `j ≤ n`. -/
theorem det_colSplit_smul_left {n j : ℕ} (hj : j ≤ n) (a : ℂ) (P Q : Matrix (Fin n) (Fin n) ℂ) :
    (colSplit j (a • P) Q).det = a ^ j * (colSplit j P Q).det := by
  simpa using det_colSplit_smul hj a 1 P Q

/-- Scaling the second part: `det [P | b Q] = b^{n-j} det [P | Q]` for `j ≤ n`. -/
theorem det_colSplit_smul_right {n j : ℕ} (hj : j ≤ n) (b : ℂ) (P Q : Matrix (Fin n) (Fin n) ℂ) :
    (colSplit j P (b • Q)).det = b ^ (n - j) * (colSplit j P Q).det := by
  simpa using det_colSplit_smul hj 1 b P Q

end QuantumLoops.Count.TriangleK
