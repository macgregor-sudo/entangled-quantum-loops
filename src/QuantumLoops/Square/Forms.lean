/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Loops.Criterion

/-!
# The projectors `Π₈ ≤ Π₁₀ ≤ Π₁₁` of the square

On `H_{4,2} = M₂(ℂ)⁴`, with `x = (A, B, C, D)`, the statement file defines eleven quadratic forms:
the entries of `P = AB − adj(CD)` and `R = BC − adj(DA)`, `ρ₁ = det A − det C`,
`ρ₂ = det B − det D` and `ρ₀ = det A + det C − det B − det D`, and the projectors `Π₈`, `Π₁₀`, `Π₁₁`
onto the spans of the vectors of `Sym² H_{4,2}` representing the first eight, ten and all eleven
of them. These are the projectors for the square's optimal two-copy tests and its ten-form subspace.

## Main results

* `represents_formVec`: explicit representing vectors `formVec v` of the eleven forms, built from
  the symmetrized basis tensors `pairVec a b`, which represent the monomials `x_a x_b`.
* `inner_formVec_formVec`: their Gram matrix. The ten vectors of `Π₁₀` are pairwise orthogonal of
  squared norm `2`; the vector of `ρ₀` has squared norm `4` and is orthogonal to them.
* `finrank_formSpan_forms11` (`= 11`), `finrank_formSpan_forms10` (`= 10`),
  `finrank_formSpan_forms8` (`= 8`); `Pi8_le_Pi10`, `Pi10_le_Pi11`.
* `detectionProbability_Pi10` (`eq:square:r10`), `detectionProbability_Pi8`,
  `detectionProbability_Pi11`.
* `formSpan_forms11_le_unambSpace`, `isUnambiguous_of_le_Pi11`: the eleven forms vanish on the
  reference states, so every `0 ≤ E ≤ Π₁₁` is unambiguous.
* `detectionProbability_revState_of_le`: every `Π₈ ≤ E ≤ Π₁₁` has detection probability `1/8` on
  every reversed state, and `Π₁₁ − Π₈` has detection probability `0` there (`thm:optimal`).
* `detectionProbability_loopState_of_le`: on the state with special unitary links `V`, of any
  holonomy, every `Π₈ ≤ E ≤ Π₁₁` has detection probability `(1 − W)/16`, with `W` the Wilson value
  (`prop:wilson`).
* `isUnambiguous_Pi10`, `power_Pi10`, `one_eighth_le_pStar`, `pStar_pos`: `Π₁₀` is unambiguous of
  power `1/8`, so `p*(4, 2) ≥ 1/8 > 0`.

## Conventions

Links and blocks are indexed `0, 1, 2, 3` (`A, B, C, D`). For a `2 × 2`
matrix `N`, `adj N` has entry `(i, j)` equal to `± N_{1−j, 1−i}`, with sign `+` on the diagonal.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops QuantumLoops.Core

namespace QuantumLoops.Square

/-! ## Representing vectors -/

/-- The symmetrized basis tensor `(e_a ⊗ e_b + e_b ⊗ e_a)/2` of `Sym² H_{4,2}`; it represents the
monomial `x_a x_b`. -/
def pairVec (a b : Idx 4 2) : Copies 4 2 2 :=
  (1 / 2 : ℂ) • (EuclideanSpace.single ![a, b] 1 + EuclideanSpace.single ![b, a] 1)

/-- The vector representing entry `(i, j)` of the product of blocks `l` and `l'`:
`∑ₖ x_{(l,i,k)} x_{(l',k,j)}`. -/
def prodVec (l l' : Fin 4) (i j : Fin 2) : Copies 4 2 2 :=
  ∑ k : Fin 2, pairVec (l, i, k) (l', k, j)

/-- The sign of entry `(i, j)` of a `2 × 2` adjugate: `+1` on the diagonal, `−1` off it. -/
def adjSign (i j : Fin 2) : ℂ := if i = j then 1 else -1

/-- The vector representing `det` of block `l`. -/
def detVec (l : Fin 4) : Copies 4 2 2 := pairVec (l, 0, 0) (l, 1, 1) - pairVec (l, 0, 1) (l, 1, 0)

/-- The vector representing entry `(i, j)` of `P = AB − adj(CD)`. -/
def pVec (i j : Fin 2) : Copies 4 2 2 := prodVec 0 1 i j - adjSign i j • prodVec 2 3 j.rev i.rev

/-- The vector representing entry `(i, j)` of `R = BC − adj(DA)`. -/
def rVec (i j : Fin 2) : Copies 4 2 2 := prodVec 1 2 i j - adjSign i j • prodVec 3 0 j.rev i.rev

/-- The representing vectors of the eleven forms, indexed as `forms11`. -/
def formVec : Var11 → Copies 4 2 2 :=
  Sum.elim
    (Sum.elim (Sum.elim (fun ij => pVec ij.1 ij.2) (fun ij => rVec ij.1 ij.2))
      ![detVec 0 - detVec 2, detVec 1 - detVec 3])
    (fun _ => detVec 0 + detVec 2 - detVec 1 - detVec 3)

/-- The squared norms of the representing vectors: `2` for the ten forms of `Π₁₀`, `4` for `ρ₀`. -/
def formNormSq : Var11 → ℝ := Sum.elim (fun _ => 2) (fun _ => 4)

/-! ### Symmetrized basis tensors -/

/-- `e_a ⊗ e_b + e_b ⊗ e_a = (e_a + e_b)^{⊗2} − e_a^{⊗2} − e_b^{⊗2}`, so it lies in `Sym²`. -/
theorem pairVec_mem_symSub (a b : Idx 4 2) : pairVec a b ∈ symSub 4 2 2 := by
  have h : (EuclideanSpace.single ![a, b] (1 : ℂ) + EuclideanSpace.single ![b, a] 1 :
      Copies 4 2 2) =
      tpow 2 (EuclideanSpace.single a 1 + EuclideanSpace.single b 1) -
        tpow 2 (EuclideanSpace.single a 1) - tpow 2 (EuclideanSpace.single b 1) := by
    ext ι
    simp only [tpow, PiLp.add_apply, PiLp.sub_apply, PiLp.single_apply, Fin.prod_univ_two,
      Core.eq_vecTwo_iff]
    split_ifs <;> norm_num <;> tauto
  rw [pairVec, h]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) <;>
    exact tpow_mem_symSub 2 _

/-- `⟪pairVec a b, x ⊗ x⟫ = x_a x_b`. -/
theorem inner_pairVec_tpow (a b : Idx 4 2) (x : Space 4 2) :
    ⟪pairVec a b, tpow 2 x⟫_ℂ = x a * x b := by
  simp only [pairVec, inner_smul_left, inner_add_left, EuclideanSpace.inner_single_left, tpow,
    Fin.prod_univ_two, map_one, one_mul]
  simp [map_ofNat]
  ring

/-- The Gram matrix of the symmetrized basis tensors. -/
theorem inner_pairVec_pairVec (a b c d : Idx 4 2) :
    ⟪pairVec a b, pairVec c d⟫_ℂ =
      ((if a = c ∧ b = d then 1 else 0) + (if a = d ∧ b = c then 1 else 0)) / 2 := by
  simp only [pairVec, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply,
    Core.vecTwo_eq_iff]
  have hc : (starRingEnd ℂ) (1 / 2) = 1 / 2 := by simp [map_ofNat]
  rw [hc]
  have e1 : (b = c ∧ a = d) ↔ (a = d ∧ b = c) := and_comm
  have e2 : (b = d ∧ a = c) ↔ (a = c ∧ b = d) := and_comm
  simp only [e1, e2]
  ring

/-- Symmetrized basis tensors with different unordered pairs are orthogonal. -/
theorem inner_pairVec_pairVec_eq_zero {a b c d : Idx 4 2} (h1 : ¬(a = c ∧ b = d))
    (h2 : ¬(a = d ∧ b = c)) : ⟪pairVec a b, pairVec c d⟫_ℂ = 0 := by
  rw [inner_pairVec_pairVec, ite_eq_right h1, ite_eq_right h2]; simp

/-! ### Products, determinants and adjugates -/

/-- `⟪prodVec l l' i j, x ⊗ x⟫ = (X_l X_{l'})_{ij}`. -/
theorem inner_prodVec_tpow (l l' : Fin 4) (i j : Fin 2) (x : Space 4 2) :
    ⟪prodVec l l' i j, tpow 2 x⟫_ℂ = (block x l * block x l') i j := by
  simp only [prodVec, sum_inner, inner_pairVec_tpow, Matrix.mul_apply, block]

/-- The product vectors lie in `Sym²`. -/
theorem prodVec_mem_symSub (l l' : Fin 4) (i j : Fin 2) : prodVec l l' i j ∈ symSub 4 2 2 :=
  Submodule.sum_mem _ fun _ _ => pairVec_mem_symSub _ _

/-- `⟪detVec l, x ⊗ x⟫ = det X_l`. -/
theorem inner_detVec_tpow (l : Fin 4) (x : Space 4 2) :
    ⟪detVec l, tpow 2 x⟫_ℂ = (block x l).det := by
  simp [detVec, inner_sub_left, inner_pairVec_tpow, Matrix.det_fin_two, block]

/-- The determinant vectors lie in `Sym²`. -/
theorem detVec_mem_symSub (l : Fin 4) : detVec l ∈ symSub 4 2 2 :=
  Submodule.sub_mem _ (pairVec_mem_symSub _ _) (pairVec_mem_symSub _ _)

/-- Entry `(i, j)` of the adjugate of a `2 × 2` matrix: `adj(N)_{ij} = ± N_{1−j, 1−i}`. -/
theorem adjugate_fin_two_apply' (N : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    N.adjugate i j = adjSign i j * N j.rev i.rev := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, adjSign]

/-- The adjugate signs are real. -/
theorem conj_adjSign (i j : Fin 2) : (starRingEnd ℂ) (adjSign i j) = adjSign i j := by
  unfold adjSign; split_ifs <;> simp

/-- `pVec i j` represents entry `(i, j)` of `P`. -/
theorem represents_pVec (i j : Fin 2) : Represents (pVec i j) (fun x => pForm x i j) := by
  refine ⟨Submodule.sub_mem _ (prodVec_mem_symSub _ _ _ _)
    (Submodule.smul_mem _ _ (prodVec_mem_symSub _ _ _ _)), fun x => ?_⟩
  rw [pVec, inner_sub_left, inner_smul_left, inner_prodVec_tpow, inner_prodVec_tpow,
    conj_adjSign]
  simp only [pForm, Matrix.sub_apply, adjugate_fin_two_apply']

/-- `rVec i j` represents entry `(i, j)` of `R`. -/
theorem represents_rVec (i j : Fin 2) : Represents (rVec i j) (fun x => rForm x i j) := by
  refine ⟨Submodule.sub_mem _ (prodVec_mem_symSub _ _ _ _)
    (Submodule.smul_mem _ _ (prodVec_mem_symSub _ _ _ _)), fun x => ?_⟩
  rw [rVec, inner_sub_left, inner_smul_left, inner_prodVec_tpow, inner_prodVec_tpow,
    conj_adjSign]
  simp only [rForm, Matrix.sub_apply, adjugate_fin_two_apply']

/-- `formVec v` represents the form `forms11 v`. -/
theorem represents_formVec (v : Var11) : Represents (formVec v) (forms11 v) := by
  rcases v with ((⟨i, j⟩ | ⟨i, j⟩) | a) | u
  · exact represents_pVec i j
  · exact represents_rVec i j
  · fin_cases a
    · refine ⟨Submodule.sub_mem _ (detVec_mem_symSub _) (detVec_mem_symSub _), fun x => ?_⟩
      simp [formVec, forms11, forms10, rho1, inner_sub_left, inner_detVec_tpow]
    · refine ⟨Submodule.sub_mem _ (detVec_mem_symSub _) (detVec_mem_symSub _), fun x => ?_⟩
      simp [formVec, forms11, forms10, rho2, inner_sub_left, inner_detVec_tpow]
  · refine ⟨Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (detVec_mem_symSub _)
      (detVec_mem_symSub _)) (detVec_mem_symSub _)) (detVec_mem_symSub _), fun x => ?_⟩
    simp [formVec, forms11, rho0, inner_sub_left, inner_add_left, inner_detVec_tpow]

/-- The restriction to the ten forms of `Π₁₀`. -/
theorem represents_formVec10 (v : Var10) : Represents (formVec (Sum.inl v)) (forms10 v) :=
  represents_formVec (Sum.inl v)

/-- The restriction to the eight entries of `P` and `R`. -/
theorem represents_formVec8 (v : Var8) : Represents (formVec (Sum.inl (Sum.inl v))) (forms8 v) :=
  represents_formVec (Sum.inl (Sum.inl v))

/-! ### Gram matrix -/

/-- Products of two different ordered pairs of blocks, neither the reverse of the other, give
orthogonal vectors; equal pairs give `1` at equal entries. -/
theorem inner_prodVec_prodVec {l₁ l₁' l₂ l₂' : Fin 4} (hs : ¬(l₁ = l₂' ∧ l₁' = l₂))
    (i j i' j' : Fin 2) :
    ⟪prodVec l₁ l₁' i j, prodVec l₂ l₂' i' j'⟫_ℂ =
      if l₁ = l₂ ∧ l₁' = l₂' ∧ i = i' ∧ j = j' then 1 else 0 := by
  have hsw : ∀ k k' : Fin 2, ¬((l₁, i, k) = (l₂', k', j') ∧ (l₁', k, j) = (l₂, i', k')) := by
    rintro k k' ⟨h1, h2⟩
    exact hs ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
  by_cases h : l₁ = l₂ ∧ l₁' = l₂' ∧ i = i' ∧ j = j'
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp only [prodVec, Fin.sum_univ_two, inner_add_left, inner_add_right, inner_pairVec_pairVec,
      hsw, ite_false, add_zero]
    simp
    norm_num
  · have hf : ∀ k k' : Fin 2, ¬((l₁, i, k) = (l₂, i', k') ∧ (l₁', k, j) = (l₂', k', j')) := by
      rintro k k' ⟨h1, h2⟩
      simp only [Prod.mk.injEq] at h1 h2
      exact h ⟨h1.1, h2.1, h1.2.1, h2.2.2⟩
    rw [ite_eq_right h]
    simp only [prodVec, Fin.sum_univ_two, inner_add_left, inner_add_right, inner_pairVec_pairVec,
      hsw, hf, ite_false, add_zero]
    norm_num

/-- A product of two different blocks is orthogonal to a monomial inside one block. -/
theorem inner_prodVec_pairVec {l l' n : Fin 4} (h : l ≠ l') (i j a b c e : Fin 2) :
    ⟪prodVec l l' i j, pairVec (n, a, b) (n, c, e)⟫_ℂ = 0 := by
  simp only [prodVec, sum_inner]
  refine Finset.sum_eq_zero fun k _ => inner_pairVec_pairVec_eq_zero ?_ ?_
  · rintro ⟨h1, h2⟩
    exact h ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
  · rintro ⟨h1, h2⟩
    exact h ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)

/-- A product of two different blocks is orthogonal to every determinant vector. -/
theorem inner_prodVec_detVec {l l' : Fin 4} (h : l ≠ l') (i j : Fin 2) (n : Fin 4) :
    ⟪prodVec l l' i j, detVec n⟫_ℂ = 0 := by
  rw [detVec, inner_sub_right, inner_prodVec_pairVec h, inner_prodVec_pairVec h, sub_zero]

/-- The determinant vectors are orthonormal. -/
theorem inner_detVec_detVec (l l' : Fin 4) :
    ⟪detVec l, detVec l'⟫_ℂ = if l = l' then 1 else 0 := by
  by_cases h : l = l'
  · subst h
    simp only [detVec, inner_sub_left, inner_sub_right, inner_pairVec_pairVec]
    simp
    norm_num
  · simp [detVec, inner_sub_left, inner_sub_right, inner_pairVec_pairVec, h]

/-- The vectors of the entries of `P` are orthogonal of squared norm `2`. -/
theorem inner_pVec_pVec (i j i' j' : Fin 2) :
    ⟪pVec i j, pVec i' j'⟫_ℂ = if i = i' ∧ j = j' then 2 else 0 := by
  simp only [pVec, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_adjSign, inner_prodVec_prodVec (l₁ := 0) (l₁' := 1) (l₂ := 0) (l₂' := 1) (by decide),
    inner_prodVec_prodVec (l₁ := 0) (l₁' := 1) (l₂ := 2) (l₂' := 3) (by decide),
    inner_prodVec_prodVec (l₁ := 2) (l₁' := 3) (l₂ := 0) (l₂' := 1) (by decide),
    inner_prodVec_prodVec (l₁ := 2) (l₁' := 3) (l₂ := 2) (l₂' := 3) (by decide)]
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> simp [adjSign] <;> norm_num

/-- The vectors of the entries of `R` are orthogonal of squared norm `2`. -/
theorem inner_rVec_rVec (i j i' j' : Fin 2) :
    ⟪rVec i j, rVec i' j'⟫_ℂ = if i = i' ∧ j = j' then 2 else 0 := by
  simp only [rVec, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_adjSign, inner_prodVec_prodVec (l₁ := 1) (l₁' := 2) (l₂ := 1) (l₂' := 2) (by decide),
    inner_prodVec_prodVec (l₁ := 1) (l₁' := 2) (l₂ := 3) (l₂' := 0) (by decide),
    inner_prodVec_prodVec (l₁ := 3) (l₁' := 0) (l₂ := 1) (l₂' := 2) (by decide),
    inner_prodVec_prodVec (l₁ := 3) (l₁' := 0) (l₂ := 3) (l₂' := 0) (by decide)]
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> simp [adjSign] <;> norm_num

/-- Entries of `P` and of `R` share no monomial: their vectors are orthogonal. -/
theorem inner_pVec_rVec (i j i' j' : Fin 2) : ⟪pVec i j, rVec i' j'⟫_ℂ = 0 := by
  simp only [pVec, rVec, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_prodVec_prodVec (l₁ := 0) (l₁' := 1) (l₂ := 1) (l₂' := 2) (by decide),
    inner_prodVec_prodVec (l₁ := 0) (l₁' := 1) (l₂ := 3) (l₂' := 0) (by decide),
    inner_prodVec_prodVec (l₁ := 2) (l₁' := 3) (l₂ := 1) (l₂' := 2) (by decide),
    inner_prodVec_prodVec (l₁ := 2) (l₁' := 3) (l₂ := 3) (l₂' := 0) (by decide)]
  simp

/-- Entries of `R` and of `P` share no monomial: their vectors are orthogonal. -/
theorem inner_rVec_pVec (i j i' j' : Fin 2) : ⟪rVec i j, pVec i' j'⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_pVec_rVec, map_zero]

/-- Entries of `P` are orthogonal to the determinants. -/
theorem inner_pVec_detVec (i j : Fin 2) (n : Fin 4) : ⟪pVec i j, detVec n⟫_ℂ = 0 := by
  rw [pVec, inner_sub_left, inner_smul_left, inner_prodVec_detVec (by decide),
    inner_prodVec_detVec (by decide)]
  simp

/-- Entries of `R` are orthogonal to the determinants. -/
theorem inner_rVec_detVec (i j : Fin 2) (n : Fin 4) : ⟪rVec i j, detVec n⟫_ℂ = 0 := by
  rw [rVec, inner_sub_left, inner_smul_left, inner_prodVec_detVec (by decide),
    inner_prodVec_detVec (by decide)]
  simp

/-- The determinants are orthogonal to the entries of `P`. -/
theorem inner_detVec_pVec (i j : Fin 2) (n : Fin 4) : ⟪detVec n, pVec i j⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_pVec_detVec, map_zero]

/-- The determinants are orthogonal to the entries of `R`. -/
theorem inner_detVec_rVec (i j : Fin 2) (n : Fin 4) : ⟪detVec n, rVec i j⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_rVec_detVec, map_zero]

/-- The eleven representing vectors are used in `thm:power` and `prop:octonions`. They are pairwise
orthogonal, of squared norm `2` for the entries of `P`, `R` and for `ρ₁`, `ρ₂`, and `4` for `ρ₀`. -/
theorem inner_formVec_formVec (v w : Var11) :
    ⟪formVec v, formVec w⟫_ℂ = if v = w then (formNormSq v : ℂ) else 0 := by
  rcases v with ((⟨i, j⟩ | ⟨i, j⟩) | a) | u <;> rcases w with ((⟨i', j'⟩ | ⟨i', j'⟩) | b) | u' <;>
    (try fin_cases a) <;> (try fin_cases b) <;>
    simp only [formVec, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, inner_pVec_pVec, inner_rVec_rVec, inner_pVec_rVec,
      inner_rVec_pVec, inner_pVec_detVec, inner_rVec_detVec, inner_detVec_pVec,
      inner_detVec_rVec, inner_detVec_detVec] <;>
    simp [formNormSq] <;> norm_num

/-- The representing vectors are nonzero. -/
theorem formVec_ne_zero (v : Var11) : formVec v ≠ 0 := by
  intro h
  have h' := inner_formVec_formVec v v
  rw [h, inner_zero_left, ite_eq_left rfl] at h'
  rcases v with _ | _ <;> simp [formNormSq] at h'

/-- The eleven representing vectors are linearly independent. -/
theorem linearIndependent_formVec : LinearIndependent ℂ formVec :=
  linearIndependent_of_ne_zero_of_inner_eq_zero formVec_ne_zero fun v w h => by
    show ⟪formVec v, formVec w⟫_ℂ = 0
    rw [inner_formVec_formVec, ite_eq_right h]

/-! ## The three spans and projectors -/

/-- `W₁₁`, the span of the vectors of the eleven forms. -/
theorem formSpan_forms11_eq : formSpan forms11 = Submodule.span ℂ (Set.range formVec) := by
  exact formSpan_eq_span forms11 formVec represents_formVec

/-- `W₁₀`, the span of the vectors of the ten forms. -/
theorem formSpan_forms10_eq :
    formSpan forms10 = Submodule.span ℂ (Set.range fun v : Var10 => formVec (Sum.inl v)) := by
  exact formSpan_eq_span forms10 _ represents_formVec10

/-- `W₈`, the span of the vectors of the entries of `P` and `R`. -/
theorem formSpan_forms8_eq :
    formSpan forms8 =
      Submodule.span ℂ (Set.range fun v : Var8 => formVec (Sum.inl (Sum.inl v))) := by
  exact formSpan_eq_span forms8 _ represents_formVec8

/-- `dim W₁₁ = 11` (`thm:forms`). -/
theorem finrank_formSpan_forms11 : Module.finrank ℂ (formSpan forms11) = 11 := by
  rw [finrank_formSpan forms11 formVec represents_formVec linearIndependent_formVec]
  rfl

/-- `dim W₁₀ = 10`. -/
theorem finrank_formSpan_forms10 : Module.finrank ℂ (formSpan forms10) = 10 := by
  rw [finrank_formSpan forms10 _ represents_formVec10
    (linearIndependent_formVec.comp _ Sum.inl_injective)]
  rfl

/-- `dim W₈ = 8`. -/
theorem finrank_formSpan_forms8 : Module.finrank ℂ (formSpan forms8) = 8 := by
  rw [finrank_formSpan forms8 _ represents_formVec8
    (linearIndependent_formVec.comp _ (Sum.inl_injective.comp Sum.inl_injective))]
  rfl

/-- `W₈ ⊆ W₁₀`. -/
theorem formSpan_forms8_le_forms10 : formSpan forms8 ≤ formSpan forms10 := by
  rw [formSpan_forms8_eq, formSpan_forms10_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨Sum.inl v, rfl⟩

/-- `W₁₀ ⊆ W₁₁`. -/
theorem formSpan_forms10_le_forms11 : formSpan forms10 ≤ formSpan forms11 := by
  rw [formSpan_forms10_eq, formSpan_forms11_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨Sum.inl v, rfl⟩

/-- The squared norms are positive. -/
theorem formNormSq_pos (v : Var11) : 0 < formNormSq v := by
  rcases v with _ | _ <;> norm_num [formNormSq]

/-- The Gram matrix of the ten vectors of `Π₁₀`: `2` times the identity. -/
theorem inner_formVec10 (v w : Var10) :
    ⟪formVec (Sum.inl v), formVec (Sum.inl w)⟫_ℂ = if v = w then ((2 : ℝ) : ℂ) else 0 := by
  rw [inner_formVec_formVec]; simp [formNormSq]

/-- The Gram matrix of the eight vectors of `Π₈`: `2` times the identity. -/
theorem inner_formVec8 (v w : Var8) :
    ⟪formVec (Sum.inl (Sum.inl v)), formVec (Sum.inl (Sum.inl w))⟫_ℂ =
      if v = w then (((fun _ => 2) v : ℝ) : ℂ) else 0 := by
  rw [inner_formVec_formVec]; simp [formNormSq]

/-- Orthogonal projectors are monotone in the subspace. -/
theorem starProjection_mono_of_le {K L : Submodule ℂ (Copies 4 2 2)} (h : K ≤ L) :
    K.starProjection ≤ L.starProjection := by
  have h0 : 0 ≤ K.starProjection := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.IsPositive.of_isStarProjection isStarProjection_starProjection)
  have h1 : K.starProjection ≤ 1 := by
    have := (ContinuousLinearMap.IsPositive.of_isStarProjection
      (isStarProjection_starProjection (U := Kᗮ)))
    rw [ContinuousLinearMap.le_def]
    rw [Submodule.starProjection_orthogonal] at this
    exact this
  exact QuantumLoops.Tools.le_starProjection_of_apply_orthogonal L h0 h1 fun v hv =>
    QuantumLoops.Tools.starProjection_apply_eq_zero_of_mem_orthogonal K
      (Submodule.orthogonal_le h hv)

/-- `Π₈ ≤ Π₁₀`. -/
theorem Pi8_le_Pi10 : Pi8 ≤ Pi10 := by
  exact starProjection_mono_of_le formSpan_forms8_le_forms10

/-- `Π₁₀ ≤ Π₁₁`. -/
theorem Pi10_le_Pi11 : Pi10 ≤ Pi11 := by
  exact starProjection_mono_of_le formSpan_forms10_le_forms11

/-- `Π₈ ≤ Π₁₁`. -/
theorem Pi8_le_Pi11 : Pi8 ≤ Pi11 := by
  exact Pi8_le_Pi10.trans Pi10_le_Pi11

/-- `Π₈` is a test. -/
theorem isTest_Pi8 : IsTest Pi8 := isTest_formProj forms8

/-- `Π₁₀` is a test. -/
theorem isTest_Pi10 : IsTest Pi10 := isTest_formProj forms10

/-- `Π₁₁` is a test. -/
theorem isTest_Pi11 : IsTest Pi11 := isTest_formProj forms11

/-- `Π₁₁` in terms of its representing vectors: `Π₁₁ z = ∑ᵥ (⟪wᵥ, z⟫/‖wᵥ‖²) wᵥ`. -/
theorem Pi11_apply (z : Copies 4 2 2) :
    Pi11 z = ∑ v, (⟪formVec v, z⟫_ℂ / (formNormSq v : ℂ)) • formVec v := by
  exact formProj_apply_eq_sum forms11 formVec represents_formVec formNormSq formNormSq_pos
    inner_formVec_formVec z

/-- `Π₈` in terms of its representing vectors: `Π₈ z = ∑ᵥ (⟪wᵥ, z⟫/2) wᵥ`. -/
theorem Pi8_apply (z : Copies 4 2 2) :
    Pi8 z = ∑ v : Var8, (⟪formVec (Sum.inl (Sum.inl v)), z⟫_ℂ / 2) • formVec (Sum.inl (Sum.inl v)) := by
  exact formProj_apply_eq_sum forms8 _ represents_formVec8 (fun _ => 2) (fun _ => by norm_num)
    inner_formVec8 z

/-! ## Detection probabilities (`eq:square:r10`) -/

/-- `eq:square:r10`: `⟨x ⊗ x, Π₁₀ x ⊗ x⟩ = (|P|² + |R|² + |ρ₁|² + |ρ₂|²)/2`, Frobenius norms. -/
theorem detectionProbability_Pi10 (x : Space 4 2) :
    detectionProbability Pi10 x =
      (frob (pForm x) + frob (rForm x) + ‖rho1 x‖ ^ 2 + ‖rho2 x‖ ^ 2) / 2 := by
  rw [Pi10, detectionProbability_formProj_const forms10 _ represents_formVec10 2 (by norm_num)
    inner_formVec10 x]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, forms10, forms8,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, frob]
  ring

/-- `Π₈` keeps `(|P|² + |R|²)/2`. -/
theorem detectionProbability_Pi8 (x : Space 4 2) :
    detectionProbability Pi8 x = (frob (pForm x) + frob (rForm x)) / 2 := by
  rw [Pi8, detectionProbability_formProj_const forms8 _ represents_formVec8 2 (by norm_num)
    inner_formVec8 x]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, forms8,
    Sum.elim_inl, Sum.elim_inr, frob]
  ring

/-- `Π₁₁` adds `|ρ₀|²/4` to the detection probability of `Π₁₀`. -/
theorem detectionProbability_Pi11 (x : Space 4 2) :
    detectionProbability Pi11 x =
      (frob (pForm x) + frob (rForm x) + ‖rho1 x‖ ^ 2 + ‖rho2 x‖ ^ 2) / 2 + ‖rho0 x‖ ^ 2 / 4 := by
  rw [Pi11, detectionProbability_formProj forms11 formVec represents_formVec formNormSq
    formNormSq_pos inner_formVec_formVec x]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, forms11, forms10,
    forms8, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, frob,
    formNormSq, Fintype.univ_unit, Finset.sum_singleton]
  ring

/-! ## The forms on states with special unitary links -/

/-- On `SU(2)` the adjugate is the inverse: `adj U = U⁻¹ = U†`. -/
theorem adjugate_coe_su (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (U : Matrix (Fin 2) (Fin 2) ℂ).adjugate =
      ((U⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hdet : (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := U.2.2
  have h1 : (U : Matrix (Fin 2) (Fin 2) ℂ).adjugate * U = 1 := by
    rw [Matrix.adjugate_mul, hdet, one_smul]
  have h2 : (U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2.1
  calc (U : Matrix (Fin 2) (Fin 2) ℂ).adjugate
      = (U : Matrix (Fin 2) (Fin 2) ℂ).adjugate * (U * star (U : Matrix (Fin 2) (Fin 2) ℂ)) := by
        rw [h2, Matrix.mul_one]
    _ = star (U : Matrix (Fin 2) (Fin 2) ℂ) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    _ = _ := rfl

/-- A scalar multiple of `ofBlocks B` has the scaled blocks. -/
theorem smul_ofBlocks_eq (c : ℂ) (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    c • ofBlocks B = ofBlocks fun l => c • B l := by
  ext ⟨l, i, j⟩
  simp [ofBlocks]

/-- `P` at blocks `a_l X_l` with `X_l ∈ SU(2)`: `a₀a₁ X₀X₁ − a₂a₃ (X₂X₃)⁻¹`. -/
theorem pForm_ofBlocks_smul (a : Fin 4 → ℂ) (X : Fin 4 → Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    pForm (ofBlocks fun l => a l • (X l : Matrix (Fin 2) (Fin 2) ℂ)) =
      (a 0 * a 1) • ((X 0 : Matrix (Fin 2) (Fin 2) ℂ) * X 1) -
        (a 2 * a 3) • (((X 2 * X 3)⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [pForm, Core.block_ofBlocks, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.adjugate_smul, Fintype.card_fin]
  rw [show ((X 2 : Matrix (Fin 2) (Fin 2) ℂ) * X 3) = ((X 2 * X 3 : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
    from rfl, adjugate_coe_su]
  norm_num [mul_comm]

/-- `R` at blocks `a_l X_l` with `X_l ∈ SU(2)`: `a₁a₂ X₁X₂ − a₃a₀ (X₃X₀)⁻¹`. -/
theorem rForm_ofBlocks_smul (a : Fin 4 → ℂ) (X : Fin 4 → Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rForm (ofBlocks fun l => a l • (X l : Matrix (Fin 2) (Fin 2) ℂ)) =
      (a 1 * a 2) • ((X 1 : Matrix (Fin 2) (Fin 2) ℂ) * X 2) -
        (a 3 * a 0) • (((X 3 * X 0)⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [rForm, Core.block_ofBlocks, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.adjugate_smul, Fintype.card_fin]
  rw [show ((X 3 : Matrix (Fin 2) (Fin 2) ℂ) * X 0) = ((X 3 * X 0 : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
    from rfl, adjugate_coe_su]
  norm_num [mul_comm]

/-- The determinant of a block `a_l X_l` with `X_l ∈ SU(2)` is `a_l²`. -/
theorem det_block_ofBlocks_smul (a : Fin 4 → ℂ) (X : Fin 4 → Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (l : Fin 4) :
    (block (ofBlocks fun l => a l • (X l : Matrix (Fin 2) (Fin 2) ℂ)) l).det = a l ^ 2 := by
  have h : (X l : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := (X l).2.2
  rw [Core.block_ofBlocks, Matrix.det_smul, Fintype.card_fin, h, mul_one]

/-- The squared Frobenius norm scales by `|r|²`. -/
theorem frob_smul (r : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : frob (r • M) = ‖r‖ ^ 2 * frob M := by
  simp [frob, mul_pow]
  ring

/-- `|M|² = Re tr(M† M)`. -/
theorem frob_eq_re_trace (M : Matrix (Fin 2) (Fin 2) ℂ) : frob M = (star M * M).trace.re := by
  simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- A special unitary `2 × 2` matrix has `|U|² = 2`. -/
theorem frob_su (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    frob (U : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
  rw [frob_eq_re_trace, Matrix.mem_unitaryGroup_iff'.mp U.2.1]
  simp

/-- `Re tr U⁻¹ = Re tr U` on `SU(2)`. -/
theorem re_trace_inv_su (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ((U⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace.re =
      (U : Matrix (Fin 2) (Fin 2) ℂ).trace.re := by
  change (star (U : Matrix (Fin 2) (Fin 2) ℂ)).trace.re = _
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp

/-- `|Y − Z|² = 4 − 2 Re tr(Y⁻¹ Z)` for `Y, Z ∈ SU(2)`. -/
theorem frob_sub_su (Y Z : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    frob ((Y : Matrix (Fin 2) (Fin 2) ℂ) - (Z : Matrix (Fin 2) (Fin 2) ℂ)) =
      4 - 2 * ((Y⁻¹ * Z : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ).trace.re := by
  have hY : star (Y : Matrix (Fin 2) (Fin 2) ℂ) * Y = 1 := Matrix.mem_unitaryGroup_iff'.mp Y.2.1
  have hZ : star (Z : Matrix (Fin 2) (Fin 2) ℂ) * Z = 1 := Matrix.mem_unitaryGroup_iff'.mp Z.2.1
  have hswap : ((Z⁻¹ * Y : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (((Y⁻¹ * Z)⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [mul_inv_rev, inv_inv]
  have hYZ : star (Y : Matrix (Fin 2) (Fin 2) ℂ) * Z =
      ((Y⁻¹ * Z : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  have hZY : star (Z : Matrix (Fin 2) (Fin 2) ℂ) * Y =
      ((Z⁻¹ * Y : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [frob_eq_re_trace, star_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hY, hZ, hYZ,
    hZY, hswap, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re,
    Complex.sub_re, Complex.sub_re, re_trace_inv_su]
  simp
  ring

/-- The normalization `1/√8` of the states of the square with special unitary links. -/
def loopScale : ℂ := ((Real.sqrt ((4 : ℕ) * (2 : ℕ)) : ℝ) : ℂ)⁻¹

/-- `(1/√8)² = 1/8`. -/
theorem loopScale_mul_self : loopScale * loopScale = 1 / 8 := by
  rw [loopScale, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  norm_num

/-- The link `U_l U_{l+1}†` as an element of `SU(2)`. -/
def linkSU (g : Frames 4 2) (l : Fin 4) : Matrix.specialUnitaryGroup (Fin 2) ℂ := g l * (g (finRotate 4 l))⁻¹

/-- The link block is the coercion of `linkSU`. -/
theorem link_eq_linkSU (g : Frames 4 2) (l : Fin 4) : link g l = (linkSU g l : Matrix (Fin 2) (Fin 2) ℂ) := rfl

/-- The cyclic successor on four links. -/
theorem finRotate_four_zero : finRotate 4 0 = 1 := by decide
/-- The cyclic successor on four links. -/
theorem finRotate_four_one : finRotate 4 1 = 2 := by decide
/-- The cyclic successor on four links. -/
theorem finRotate_four_two : finRotate 4 2 = 3 := by decide
/-- The cyclic successor on four links. -/
theorem finRotate_four_three : finRotate 4 3 = 0 := by decide

/-- On the square, `(V₂V₃)⁻¹ = V₀V₁` for the links of a frame. -/
theorem linkSU_inv_two_three (g : Frames 4 2) :
    (linkSU g 2 * linkSU g 3)⁻¹ = linkSU g 0 * linkSU g 1 := by
  simp only [linkSU, finRotate_four_zero, finRotate_four_one, finRotate_four_two,
    finRotate_four_three]
  group

/-- On the square, `(V₃V₀)⁻¹ = V₁V₂` for the links of a frame. -/
theorem linkSU_inv_three_zero (g : Frames 4 2) :
    (linkSU g 3 * linkSU g 0)⁻¹ = linkSU g 1 * linkSU g 2 := by
  simp only [linkSU, finRotate_four_zero, finRotate_four_one, finRotate_four_two,
    finRotate_four_three]
  group

/-- The reference state in blocks: `ψ₀(g) = (V₀, V₁, V₂, V₃)/√8`. -/
theorem refState_eq (g : Frames 4 2) :
    refState g = ofBlocks fun l => loopScale • (linkSU g l : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [refState, smul_ofBlocks_eq]; rfl

/-- The reversed state in blocks: block `i` of the reference state changes sign. -/
theorem revState_eq (i : Fin 4) (g : Frames 4 2) :
    revState i g =
      ofBlocks fun l => (loopScale * if l = i then -1 else 1) • (linkSU g l : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [revState, smul_ofBlocks_eq]
  congr 1
  funext l
  split_ifs <;> simp [link_eq_linkSU, loopScale]

/-- The state with special unitary links `V`, in blocks. -/
theorem loopState_eq (V : Fin 4 → Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    loopState V = ofBlocks fun l => loopScale • (V l : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [loopState, smul_ofBlocks_eq]; rfl

/-- `tr(AB) = tr(BA)` in `SU(2)`. -/
theorem trace_coe_mul_comm (A B : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ((A * B : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      ((B * A : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_comm]

/-- The detection probability of a difference of operators. -/
theorem detectionProbability_sub (A B : Op 4 2 2) (x : Space 4 2) :
    detectionProbability (A - B) x = detectionProbability A x - detectionProbability B x := by
  simp [detectionProbability, inner_sub_right]

/-- Detection probabilities are monotone in the Loewner order. -/
theorem detectionProbability_mono {A B : Op 4 2 2} (h : A ≤ B) (x : Space 4 2) :
    detectionProbability A x ≤ detectionProbability B x :=
  QuantumLoops.Tools.re_inner_le_of_le h _

/-! ## Reference states -/

/-- The eleven forms vanish on every reference state (`thm:forms`, first step). -/
theorem forms11_refState (v : Var11) (g : Frames 4 2) : forms11 v (refState g) = 0 := by
  have hP : pForm (refState g) = 0 := by
    rw [refState_eq, pForm_ofBlocks_smul, linkSU_inv_two_three, Submonoid.coe_mul, sub_self]
  have hR : rForm (refState g) = 0 := by
    rw [refState_eq, rForm_ofBlocks_smul, linkSU_inv_three_zero, Submonoid.coe_mul, sub_self]
  have hd : ∀ l, (block (refState g) l).det = loopScale ^ 2 := fun l => by
    rw [refState_eq, det_block_ofBlocks_smul]
  rcases v with ((⟨i, j⟩ | ⟨i, j⟩) | a) | u
  · simp [forms11, forms10, forms8, hP]
  · simp [forms11, forms10, forms8, hR]
  · fin_cases a <;> simp [forms11, forms10, rho1, rho2, hd]
  · simp [forms11, rho0, hd]

/-- `W₁₁ ⊆ W⁽²⁾(4, 2)`: the easy inclusion of `thm:forms`. -/
theorem formSpan_forms11_le_unambSpace : formSpan forms11 ≤ unambSpace 4 2 2 := by
  rw [formSpan_forms11_eq, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  rw [SetLike.mem_coe, mem_unambSpace_iff]
  exact ⟨(represents_formVec v).1, fun g => by rw [(represents_formVec v).2, forms11_refState]⟩

/-- Every operator `0 ≤ E ≤ Π₁₁` is an unambiguous test. -/
theorem isUnambiguous_of_le_Pi11 {E : Op 4 2 2} (h0 : 0 ≤ E) (h1 : E ≤ Pi11) :
    IsUnambiguous E := by
  refine (QuantumLoops.Loops.isUnambiguous_iff E).mpr ⟨h0, h1.trans ?_⟩
  exact starProjection_mono_of_le formSpan_forms11_le_unambSpace

/-- `Π₁₁` is unambiguous. -/
theorem isUnambiguous_Pi11 : IsUnambiguous Pi11 := isUnambiguous_of_le_Pi11 isTest_Pi11.1 le_rfl

/-! ## Reversed states (`thm:optimal`) -/

/-- On the reversed state `revState i g`, `P = ∓ ¼ (U₀U₁†)(U₁U₂†)`, with sign `−` when the reversed
link `i` is `0` or `1`. -/
theorem pForm_revState (i : Fin 4) (g : Frames 4 2) :
    pForm (revState i g) =
      ((if i = 0 ∨ i = 1 then -1 else 1) / 4 : ℂ) • (link g 0 * link g 1) := by
  rw [revState_eq, pForm_ofBlocks_smul, linkSU_inv_two_three, ← Submonoid.coe_mul, ← sub_smul]
  congr 1
  fin_cases i <;> simp <;>
    first
    | linear_combination (-2 : ℂ) * loopScale_mul_self
    | linear_combination (2 : ℂ) * loopScale_mul_self

/-- On the reversed state `revState i g`, `R = ∓ ¼ (U₁U₂†)(U₂U₃†)`, with sign `−` when the reversed
link `i` is `1` or `2`. -/
theorem rForm_revState (i : Fin 4) (g : Frames 4 2) :
    rForm (revState i g) =
      ((if i = 1 ∨ i = 2 then -1 else 1) / 4 : ℂ) • (link g 1 * link g 2) := by
  rw [revState_eq, rForm_ofBlocks_smul, linkSU_inv_three_zero, ← Submonoid.coe_mul,
    ← sub_smul]
  congr 1
  fin_cases i <;> simp <;>
    first
    | linear_combination (-2 : ℂ) * loopScale_mul_self
    | linear_combination (2 : ℂ) * loopScale_mul_self

/-- `ρ₁` vanishes on the reversed states. -/
theorem rho1_revState (i : Fin 4) (g : Frames 4 2) : rho1 (revState i g) = 0 := by
  simp only [rho1, revState_eq, det_block_ofBlocks_smul]
  fin_cases i <;> simp

/-- `ρ₂` vanishes on the reversed states. -/
theorem rho2_revState (i : Fin 4) (g : Frames 4 2) : rho2 (revState i g) = 0 := by
  simp only [rho2, revState_eq, det_block_ofBlocks_smul]
  fin_cases i <;> simp

/-- `ρ₀` vanishes on the reversed states. -/
theorem rho0_revState (i : Fin 4) (g : Frames 4 2) : rho0 (revState i g) = 0 := by
  simp only [rho0, revState_eq, det_block_ofBlocks_smul]
  fin_cases i <;> simp

/-- `Π₈` has detection probability `1/8` on every reversed state. -/
theorem detectionProbability_Pi8_revState (i : Fin 4) (g : Frames 4 2) :
    detectionProbability Pi8 (revState i g) = 1 / 8 := by
  rw [detectionProbability_Pi8, pForm_revState, rForm_revState, frob_smul, frob_smul,
    link_eq_linkSU, link_eq_linkSU, link_eq_linkSU, ← Submonoid.coe_mul, ← Submonoid.coe_mul,
    frob_su, frob_su]
  fin_cases i <;> norm_num

/-- `Π₁₁` has detection probability `1/8` on every reversed state. -/
theorem detectionProbability_Pi11_revState (i : Fin 4) (g : Frames 4 2) :
    detectionProbability Pi11 (revState i g) = 1 / 8 := by
  rw [detectionProbability_Pi11, rho1_revState, rho2_revState, rho0_revState]
  have h := detectionProbability_Pi8_revState i g
  rw [detectionProbability_Pi8] at h
  simp only [norm_zero]
  linarith

/-- `thm:optimal`: `Π₁₁ − Π₈` has detection probability zero on every reversed state. -/
theorem detectionProbability_Pi11_sub_Pi8_revState (i : Fin 4) (g : Frames 4 2) :
    detectionProbability (Pi11 - Pi8) (revState i g) = 0 := by
  rw [detectionProbability_sub, detectionProbability_Pi11_revState,
    detectionProbability_Pi8_revState, sub_self]

/-- `thm:optimal` (b): every `Π₈ ≤ E ≤ Π₁₁` has detection probability exactly
`1/8` on every reversed state. -/
theorem detectionProbability_revState_of_le {E : Op 4 2 2} (h1 : Pi8 ≤ E) (h2 : E ≤ Pi11)
    (i : Fin 4) (g : Frames 4 2) : detectionProbability E (revState i g) = 1 / 8 := by
  refine le_antisymm ?_ ?_
  · rw [← detectionProbability_Pi11_revState i g]; exact detectionProbability_mono h2 _
  · rw [← detectionProbability_Pi8_revState i g]; exact detectionProbability_mono h1 _

/-! ## Holonomy (`prop:wilson`) -/

/-- `prop:wilson`: for special unitary links `V₀, …, V₃` with any holonomy, every
`Π₈ ≤ E ≤ Π₁₁` has detection probability `(1 − W)/16` on the state with these links, where
`W = Re tr(V₀V₁V₂V₃)/2` is the Wilson value. -/
theorem detectionProbability_loopState_of_le (V : Fin 4 → Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {E : Op 4 2 2} (h1 : Pi8 ≤ E) (h2 : E ≤ Pi11) :
    detectionProbability E (loopState V) = 1 / 16 * (1 - wilson V) := by
  set t : ℝ := ((V 0 * V 1 * V 2 * V 3 : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace.re with ht
  have hw : wilson V = t / 2 := by
    simp [wilson, ht, List.ofFn_succ, Matrix.mul_assoc]
  have hcc : ‖loopScale * loopScale‖ ^ 2 = 1 / 64 := by
    rw [loopScale_mul_self]; norm_num
  have hP : frob (pForm (loopState V)) = 1 / 64 * (4 - 2 * t) := by
    rw [loopState_eq, pForm_ofBlocks_smul, ← Submonoid.coe_mul, ← smul_sub, frob_smul, hcc,
      frob_sub_su, ← mul_inv_rev, re_trace_inv_su, Submonoid.coe_mul, Matrix.trace_mul_comm,
      ← Submonoid.coe_mul]
    simp only [ht, mul_assoc]
  have hR : frob (rForm (loopState V)) = 1 / 64 * (4 - 2 * t) := by
    rw [loopState_eq, rForm_ofBlocks_smul, ← Submonoid.coe_mul, ← smul_sub, frob_smul, hcc,
      frob_sub_su, ← mul_inv_rev, re_trace_inv_su,
      show V 3 * V 0 * (V 1 * V 2) = V 3 * (V 0 * V 1 * V 2) by group, trace_coe_mul_comm]
  have hd : ∀ l, (block (loopState V) l).det = loopScale ^ 2 := fun l => by
    rw [loopState_eq, det_block_ofBlocks_smul]
  have h8 : detectionProbability Pi8 (loopState V) = 1 / 16 * (1 - wilson V) := by
    rw [detectionProbability_Pi8, hP, hR, hw]; ring
  have h11 : detectionProbability Pi11 (loopState V) = 1 / 16 * (1 - wilson V) := by
    rw [detectionProbability_Pi11, hP, hR, hw]
    simp [rho1, rho2, rho0, hd]
    ring
  refine le_antisymm ?_ ?_
  · rw [← h11]; exact detectionProbability_mono h2 _
  · rw [← h8]; exact detectionProbability_mono h1 _

/-! ## A test of power `1/8` -/

/-- `Π₁₀` is an unambiguous test. -/
theorem isUnambiguous_Pi10 : IsUnambiguous Pi10 :=
  isUnambiguous_of_le_Pi11 isTest_Pi10.1 Pi10_le_Pi11

/-- `Π₁₀` has power `1/8`. -/
theorem power_Pi10 : power Pi10 = 1 / 8 :=
  power_eq_of_forall (by norm_num) fun g i =>
    detectionProbability_revState_of_le Pi8_le_Pi10 Pi10_le_Pi11 i g

/-- `p*(4, 2) ≥ 1/8`, attained by `Π₁₀` (`thm:power`). -/
theorem one_eighth_le_pStar : 1 / 8 ≤ pStar 4 2 2 :=
  power_Pi10 ▸ le_pStar isUnambiguous_Pi10

/-- `p*(4, 2) > 0`: the square has a two-copy test of positive power. -/
theorem pStar_pos : 0 < pStar 4 2 2 :=
  lt_of_lt_of_le (by norm_num) one_eighth_le_pStar

end QuantumLoops.Square
