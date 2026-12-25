/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EntangledLoops.Definitions

/-!
# Forms on `M₂(ℂ)` that vanish on special linear loops

This file holds the matrix algebra behind `thm:forms`. Write `Σ` for the set of special linear
loops on the square, the quadruples
`(A, B, C, D)` of `2 × 2` complex matrices of determinant one with `ABCD = 1` (`InLoop`). The
proposition splits a quadratic form vanishing on `Σ` by the center into a part quadratic in single
blocks, two parts bilinear in adjacent blocks and one part bilinear in opposite blocks. Each part is
settled here by substitutions of points of `Σ`:

* `adjacent_eq`: if `β(A, B) + β'(C, D)` vanishes on `Σ`, it equals `β(1, AB − adj(CD))`;
* `opposite_eq_zero`: if `β(A, C) + β'(B, D)` vanishes on `Σ`, then `β = β' = 0`;
* `single_eq`: if `∑ₗ qₗ(Xₗ, Xₗ)` vanishes on `Σ`, then `qₗ(Y, Y) = qₗ(1, 1) det Y` with
  `∑ₗ qₗ(1, 1) = 0`.

The tools are `span_det_eq_one` (matrices of determinant one span `M₂(ℂ)`), its consequences for
linear and bilinear forms, and `quadratic_eq_det_of_hom`: a quadratic form `q` on `M₂(ℂ)` with
`q(XY) = q(X) + q(Y) − q(1)` on `SL₂(ℂ)` is `q(1) det`.

## Proof

In the single-block case the homomorphism `h = q − q(1)` on `SL₂(ℂ)` vanishes on unipotent
matrices because conjugation by `K = diag(i, −i)` inverts them; `h` then vanishes on
the products `U(t)L(s)` and `L(s)U(t)` of an upper and a lower unipotent, and these determine a
quadratic form. In the two-link cases a bilinear form vanishing on
`SL₂(ℂ) × SL₂(ℂ)` is zero because `SL₂(ℂ)` spans `M₂(ℂ)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Square.SqSpace

/-- `2 × 2` complex matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- `Σ`: four matrices of determinant one whose product `ABCD` is the identity. -/
def InLoop (A B C D : M2) : Prop :=
  A.det = 1 ∧ B.det = 1 ∧ C.det = 1 ∧ D.det = 1 ∧ A * B * C * D = 1

/-! ## Determinant-one matrices span `M₂(ℂ)` -/

/-- The matrices of determinant one span `M₂(ℂ)`. -/
theorem span_det_eq_one : Submodule.span ℂ {X : M2 | X.det = 1} = ⊤ := by
  set S := Submodule.span ℂ {X : M2 | X.det = 1}
  have mem : ∀ X : M2, X.det = 1 → X ∈ S := fun X hX => Submodule.subset_span hX
  -- `1`, `K = diag(i, −i)` and the two elementary unipotents have determinant one.
  have h1 : (1 : M2) ∈ S := mem _ (by simp)
  have hK : !![Complex.I, 0; 0, -Complex.I] ∈ S :=
    mem _ (by simp [Matrix.det_fin_two_of])
  have hU : !![(1 : ℂ), 1; 0, 1] ∈ S := mem _ (by simp [Matrix.det_fin_two_of])
  have hL : !![(1 : ℂ), 0; 1, 1] ∈ S := mem _ (by simp [Matrix.det_fin_two_of])
  -- Hence every matrix unit lies in the span.
  have hs : ∀ i j : Fin 2, Matrix.single i j (1 : ℂ) ∈ S := by
    intro i j
    match i, j with
    | 0, 0 =>
      have e : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) =
          (1 / 2 : ℂ) • (1 : M2) - (Complex.I / 2) • !![Complex.I, 0; 0, -Complex.I] := by
        ext a b; fin_cases a <;> fin_cases b <;> norm_num [Complex.ext_iff]
      rw [e]; exact S.sub_mem (S.smul_mem _ h1) (S.smul_mem _ hK)
    | 0, 1 =>
      have e : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) = !![(1 : ℂ), 1; 0, 1] - 1 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp
      rw [e]; exact S.sub_mem hU h1
    | 1, 0 =>
      have e : Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) = !![(1 : ℂ), 0; 1, 1] - 1 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp
      rw [e]; exact S.sub_mem hL h1
    | 1, 1 =>
      have e : Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) =
          (1 / 2 : ℂ) • (1 : M2) + (Complex.I / 2) • !![Complex.I, 0; 0, -Complex.I] := by
        ext a b; fin_cases a <;> fin_cases b <;> norm_num [Complex.ext_iff]
      rw [e]; exact S.add_mem (S.smul_mem _ h1) (S.smul_mem _ hK)
  rw [Submodule.eq_top_iff']
  intro M
  rw [Matrix.matrix_eq_sum_single M]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  have e : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e]
  exact S.smul_mem _ (hs i j)

/-- A linear form on `M₂(ℂ)` vanishing on `SL₂(ℂ)` is zero. -/
theorem linear_eq_zero_of_det_eq_one (μ : M2 →ₗ[ℂ] ℂ) (h : ∀ X : M2, X.det = 1 → μ X = 0) :
    μ = 0 :=
  LinearMap.ext_on span_det_eq_one fun X hX => by simpa using h X hX

/-- A bilinear form on `M₂(ℂ)` vanishing on `SL₂(ℂ) × SL₂(ℂ)` is zero. -/
theorem bilinear_eq_zero_of_det_eq_one (β : M2 →ₗ[ℂ] M2 →ₗ[ℂ] ℂ)
    (h : ∀ X Y : M2, X.det = 1 → Y.det = 1 → β X Y = 0) : β = 0 :=
  LinearMap.ext_on span_det_eq_one fun X hX =>
    linear_eq_zero_of_det_eq_one (β X) fun Y hY => h X Y hX hY

/-! ## The adjugate of a `2 × 2` matrix -/

/-- On `SL₂`, the adjugate is a right inverse. -/
theorem mul_adjugate_of_det_eq_one {X : M2} (hX : X.det = 1) : X * X.adjugate = 1 := by
  rw [Matrix.mul_adjugate, hX, one_smul]

/-- On `SL₂`, the adjugate is a left inverse. -/
theorem adjugate_mul_of_det_eq_one {X : M2} (hX : X.det = 1) : X.adjugate * X = 1 := by
  rw [Matrix.adjugate_mul, hX, one_smul]

/-- `det (adj X) = det X` for `2 × 2` matrices. -/
theorem det_adjugate_two (X : M2) : X.adjugate.det = X.det := by
  simp [Matrix.det_adjugate]

/-- A bilinear form on `M₂(ℂ)` in terms of its values on matrix units. -/
theorem bilinear_expand (β : M2 →ₗ[ℂ] M2 →ₗ[ℂ] ℂ) (Y Z : M2) :
    β Y Z = ∑ i, ∑ j, ∑ k, ∑ l,
      Y i j * Z k l * β (Matrix.single i j 1) (Matrix.single k l 1) := by
  have hs : ∀ M : M2, M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℂ) := fun M => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp [Matrix.smul_single]
  conv_lhs => rw [hs Y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [hs Z]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- `adj (adj X) = X` for `2 × 2` matrices. -/
theorem adjugate_adjugate_two (X : M2) : X.adjugate.adjugate = X := by
  rw [Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The adjugate of `2 × 2` matrices, `adj X = (tr X) 1 − X`, as a linear map. -/
def adj2 : M2 →ₗ[ℂ] M2 where
  toFun X := X.adjugate
  map_add' X Y := by
    rw [Matrix.adjugate_fin_two, Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c X := by
    rw [Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem adj2_apply (X : M2) : adj2 X = X.adjugate := rfl

/-! ## The three kinds of terms -/

/-- Adjacent blocks: if `β(A, B) + β'(C, D)` vanishes on `Σ`, then it equals `β(1, P)` with
`P = AB − adj(CD)`, for all matrices `A, B, C, D`. -/
theorem adjacent_eq (β β' : M2 →ₗ[ℂ] M2 →ₗ[ℂ] ℂ)
    (h : ∀ A B C D : M2, InLoop A B C D → β A B + β' C D = 0) (A B C D : M2) :
    β A B + β' C D = β 1 (A * B - (C * D).adjugate) := by
  -- `β(X, Y) = β(1, XY)`: compare `(X, Y, 1, adj(XY))` with `(1, XY, 1, adj(XY))`.
  have hβ : ∀ X Y : M2, β X Y = β 1 (X * Y) := by
    have h0 := bilinear_eq_zero_of_det_eq_one (β - (LinearMap.mul ℂ M2).compr₂ (β 1))
      fun X Y hX hY => by
        have hXY : (X * Y).det = 1 := by rw [Matrix.det_mul, hX, hY, one_mul]
        have e1 := h X Y 1 (X * Y).adjugate ⟨hX, hY, Matrix.det_one,
          by rw [det_adjugate_two, hXY], by rw [mul_one, mul_adjugate_of_det_eq_one hXY]⟩
        have e2 := h 1 (X * Y) 1 (X * Y).adjugate ⟨Matrix.det_one, hXY, Matrix.det_one,
          by rw [det_adjugate_two, hXY],
          by rw [one_mul, mul_one, mul_adjugate_of_det_eq_one hXY]⟩
        simp only [LinearMap.sub_apply, LinearMap.compr₂_apply, LinearMap.mul_apply']
        linear_combination e1 - e2
    intro X Y
    have := congrArg (fun f => f X Y) h0
    simpa [sub_eq_zero] using this
  -- `β'(X, Y) = β'(1, XY)`: compare `(adj(XY), 1, X, Y)` with `(adj(XY), 1, 1, XY)`.
  have hβ' : ∀ X Y : M2, β' X Y = β' 1 (X * Y) := by
    have h0 := bilinear_eq_zero_of_det_eq_one (β' - (LinearMap.mul ℂ M2).compr₂ (β' 1))
      fun X Y hX hY => by
        have hXY : (X * Y).det = 1 := by rw [Matrix.det_mul, hX, hY, one_mul]
        have e1 := h (X * Y).adjugate 1 X Y ⟨by rw [det_adjugate_two, hXY], Matrix.det_one,
          hX, hY, by rw [mul_one, Matrix.mul_assoc, adjugate_mul_of_det_eq_one hXY]⟩
        have e2 := h (X * Y).adjugate 1 1 (X * Y) ⟨by rw [det_adjugate_two, hXY],
          Matrix.det_one, Matrix.det_one, hXY,
          by rw [mul_one, mul_one, adjugate_mul_of_det_eq_one hXY]⟩
        simp only [LinearMap.sub_apply, LinearMap.compr₂_apply, LinearMap.mul_apply']
        linear_combination e1 - e2
    intro X Y
    have := congrArg (fun f => f X Y) h0
    simpa [sub_eq_zero] using this
  -- `β'(1, adj N) = −β(1, N)`, from the points `(M, 1, adj M, 1)`.
  have hadj : ∀ N : M2, β' 1 N.adjugate = -β 1 N := by
    have h0 := linear_eq_zero_of_det_eq_one (β 1 + (β' 1).comp adj2) fun M hM => by
      have e := h M 1 M.adjugate 1 ⟨hM, Matrix.det_one, by rw [det_adjugate_two, hM],
        Matrix.det_one, by rw [mul_one, mul_one, mul_adjugate_of_det_eq_one hM]⟩
      rw [hβ M 1, hβ' M.adjugate 1, mul_one, mul_one] at e
      simpa using e
    intro N
    have := congrArg (fun f => f N) h0
    simp only [LinearMap.add_apply, LinearMap.comp_apply, adj2_apply, LinearMap.zero_apply] at this
    linear_combination this
  rw [hβ A B, hβ' C D, map_sub]
  have := hadj (C * D).adjugate
  rw [adjugate_adjugate_two] at this
  rw [this]; ring

/-- Opposite blocks: if `β(A, C) + β'(B, D)` vanishes on `Σ`, then `β = 0` and `β' = 0`. -/
theorem opposite_eq_zero (β β' : M2 →ₗ[ℂ] M2 →ₗ[ℂ] ℂ)
    (h : ∀ A B C D : M2, InLoop A B C D → β A C + β' B D = 0) : β = 0 ∧ β' = 0 := by
  -- `K = diag(i, −i)` and `ε = ((0, 1), (−1, 0))`: `K² = −1` and `KεK = ε`.
  set K : M2 := !![Complex.I, 0; 0, -Complex.I] with hKdef
  set ε : M2 := !![0, 1; -1, 0] with hεdef
  have hdK : K.det = 1 := by simp [K, Matrix.det_fin_two_of]
  have hdε : ε.det = 1 := by simp [ε, Matrix.det_fin_two_of]
  have hKK : K * K = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two]
  have hKεK : K * ε * K = ε := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, ε, Matrix.mul_apply, Fin.sum_univ_two]
  have hK2 : ∀ M : M2, K * (K * M) = -M := fun M => by
    rw [← Matrix.mul_assoc, hKK, Matrix.neg_mul, Matrix.one_mul]
  have hKεK' : ∀ M : M2, K * (ε * (K * M)) = ε * M := fun M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hKεK]
  -- `β'(B, D) = 0` on `SL₂ × SL₂`: moving `K` across the middle block leaves the first block fixed.
  have hβ'0 : β' = 0 := by
    refine bilinear_eq_zero_of_det_eq_one β' fun B D hB hD => ?_
    have hBD : (B * D).det = 1 := by rw [Matrix.det_mul, hB, hD, one_mul]
    have hBεD : (B * ε * D).det = 1 := by rw [Matrix.det_mul, Matrix.det_mul, hB, hD, hdε]; ring
    have hBK : (B * K).det = 1 := by rw [Matrix.det_mul, hB, hdK, one_mul]
    have hKD : (K * D).det = 1 := by rw [Matrix.det_mul, hD, hdK, one_mul]
    have hnKD : (-(K * D)).det = 1 := by rw [Matrix.det_neg, hKD]; simp
    -- with `C = 1`: the points `(adj(BD), B, 1, D)` and `(adj(BD), BK, 1, −KD)`
    have e1 := h (B * D).adjugate B 1 D ⟨by rw [det_adjugate_two, hBD], hB, Matrix.det_one, hD,
      by rw [Matrix.mul_one, Matrix.mul_assoc, adjugate_mul_of_det_eq_one hBD]⟩
    have e2 := h (B * D).adjugate (B * K) 1 (-(K * D)) ⟨by rw [det_adjugate_two, hBD], hBK,
      Matrix.det_one, hnKD, by
        simp only [Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_neg, hK2, neg_neg]
        exact adjugate_mul_of_det_eq_one hBD⟩
    -- with `C = ε`: the points `(adj(BεD), B, ε, D)` and `(adj(BεD), BK, ε, KD)`
    have e3 := h (B * ε * D).adjugate B ε D ⟨by rw [det_adjugate_two, hBεD], hB, hdε, hD,
      by rw [Matrix.mul_assoc _ B ε, Matrix.mul_assoc, adjugate_mul_of_det_eq_one hBεD]⟩
    have e4 := h (B * ε * D).adjugate (B * K) ε (K * D) ⟨by rw [det_adjugate_two, hBεD], hBK,
      hdε, hKD, by
        simp only [Matrix.mul_assoc, hKεK']
        rw [← Matrix.mul_assoc B]; exact adjugate_mul_of_det_eq_one hBεD⟩
    rw [map_neg] at e2
    linear_combination (e1 - e2 + e3 - e4) / 2
  refine ⟨?_, hβ'0⟩
  -- then `β(A, C) = 0` from the points `(A, 1, C, adj(AC))`.
  refine bilinear_eq_zero_of_det_eq_one β fun A C hA hC => ?_
  have hAC : (A * C).det = 1 := by rw [Matrix.det_mul, hA, hC, one_mul]
  have e := h A 1 C (A * C).adjugate ⟨hA, Matrix.det_one, hC, by rw [det_adjugate_two, hAC],
    by rw [Matrix.mul_one, mul_adjugate_of_det_eq_one hAC]⟩
  simpa [hβ'0] using e

/-- A quadratic form `q(Y) = q(Y, Y)` on `M₂(ℂ)` with `q(XY) = q(X) + q(Y) − q(1)` for
`X, Y ∈ SL₂(ℂ)` is `q(1) det`. -/
theorem quadratic_eq_det_of_hom (q : M2 →ₗ[ℂ] M2 →ₗ[ℂ] ℂ)
    (h : ∀ X Y : M2, X.det = 1 → Y.det = 1 → q (X * Y) (X * Y) = q X X + q Y Y - q 1 1)
    (Y : M2) : q Y Y = q 1 1 * Y.det := by
  set K : M2 := !![Complex.I, 0; 0, -Complex.I] with hKdef
  set K' : M2 := !![-Complex.I, 0; 0, Complex.I] with hK'def
  have hdK : K.det = 1 := by simp [K, Matrix.det_fin_two_of]
  have hdK' : K'.det = 1 := by simp [K', Matrix.det_fin_two_of]
  have hKK' : K * K' = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, K', Matrix.mul_apply, Fin.sum_univ_two]
  -- A matrix `N` of determinant one that `K` conjugates into its inverse has `q(N) = q(1)`:
  -- `q(N⁻¹) = q(KNK⁻¹) = q(K) + q(N) + q(K⁻¹) − 2q(1) = q(N)` and `q(N) + q(N⁻¹) = 2q(1)`.
  have hinv : ∀ N N' : M2, N.det = 1 → N'.det = 1 → K * (N * K') = N' → N * N' = 1 →
      q N N = q 1 1 := by
    intro N N' hN hN' hc hNN'
    have hNK' : (N * K').det = 1 := by rw [Matrix.det_mul, hN, hdK', one_mul]
    have e1 := h K (N * K') hdK hNK'
    have e2 := h N K' hN hdK'
    have e3 := h K K' hdK hdK'
    have e4 := h N N' hN hN'
    rw [hc] at e1; rw [hKK'] at e3; rw [hNN'] at e4
    linear_combination (-e1 - e2 + e3 - e4) / 2
  -- The unipotents `U(t)` and `L(s)`.
  have hU : ∀ t : ℂ, q !![1, t; 0, 1] !![1, t; 0, 1] = q 1 1 := fun t =>
    hinv _ !![1, -t; 0, 1] (by simp [Matrix.det_fin_two_of]) (by simp [Matrix.det_fin_two_of])
      (by
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [K, K', Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hL : ∀ s : ℂ, q !![1, 0; s, 1] !![1, 0; s, 1] = q 1 1 := fun s =>
    hinv _ !![1, 0; -s, 1] (by simp [Matrix.det_fin_two_of]) (by simp [Matrix.det_fin_two_of])
      (by
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [K, K', Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  -- Hence `q(U(t)L(s)) = q(L(s)U(t)) = q(1)`.
  have hW : ∀ t s : ℂ, q !![1 + t * s, t; s, 1] !![1 + t * s, t; s, 1] = q 1 1 := by
    intro t s
    have e := h !![1, t; 0, 1] !![1, 0; s, 1] (by simp [Matrix.det_fin_two_of])
      (by simp [Matrix.det_fin_two_of])
    rw [hU, hL, Matrix.mul_fin_two] at e
    simpa using e
  have hV : ∀ t s : ℂ, q !![1, t; s, s * t + 1] !![1, t; s, s * t + 1] = q 1 1 := by
    intro t s
    have e := h !![1, 0; s, 1] !![1, t; 0, 1] (by simp [Matrix.det_fin_two_of])
      (by simp [Matrix.det_fin_two_of])
    rw [hU, hL, Matrix.mul_fin_two] at e
    simpa using e
  -- These values determine the quadratic form (coefficients found by linear algebra).
  have e0 := hW (-1) (-1)
  have e1 := hV (-1) (-1)
  have e2 := hW (-1) 1
  have e3 := hV (-1) 1
  have e4 := hW (-1) 2
  have e6 := hW 1 (-1)
  have e7 := hV 1 (-1)
  have e8 := hW 1 1
  have e12 := hW 2 (-1)
  set c : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
    fun i j k l => q (Matrix.single i j 1) (Matrix.single k l 1) with hc
  have hq : ∀ Z : M2, q Z Z = ∑ i, ∑ j, ∑ k, ∑ l, Z i j * Z k l * c i j k l :=
    fun Z => bilinear_expand q Z Z
  rw [Matrix.det_fin_two]
  simp only [hq, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.one_apply_eq] at e0 e1 e2 e3 e4 e6 e7 e8 e12 ⊢
  norm_num at e0 e1 e2 e3 e4 e6 e7 e8 e12 ⊢
  linear_combination (-5*(Y 0 0)^2/12 - (Y 0 0)*(Y 0 1)/4 - (Y 0 0)*(Y 1 0)/4 + 5*(Y 0 0)*(Y 1 1)/6 + (Y 0 1)^2/3 + (Y 0 1)*(Y 1 0)/4 + (Y 0 1)*(Y 1 1)/4 + (Y 1 0)^2/3 + (Y 1 0)*(Y 1 1)/4 - 5*(Y 1 1)^2/12) * e0 + ((Y 0 0)^2/3 + (Y 0 0)*(Y 0 1)/6 + (Y 0 0)*(Y 1 0)/6 - 2*(Y 0 0)*(Y 1 1)/3 - (Y 0 1)^2/6 - (Y 0 1)*(Y 1 1)/3 - (Y 1 0)^2/6 - (Y 1 0)*(Y 1 1)/3 + (Y 1 1)^2/3) * e1 + (-5*(Y 0 0)^2/4 - (Y 0 0)*(Y 0 1)/4 - (Y 0 0)*(Y 1 0)/4 + 2*(Y 0 0)*(Y 1 1) + (Y 0 1)^2 + (Y 0 1)*(Y 1 0)/4 + (Y 0 1)*(Y 1 1)/4 + (Y 1 0)^2/2 + 3*(Y 1 0)*(Y 1 1)/4 - 3*(Y 1 1)^2/4) * e2 + ((Y 0 0)^2/2 + (Y 0 0)*(Y 1 0)/2 - (Y 0 0)*(Y 1 1)/2 - (Y 0 1)^2/2 - (Y 0 1)*(Y 1 0)/2 - (Y 0 1)*(Y 1 1)/2 - (Y 1 0)*(Y 1 1)/2) * e3 + ((Y 0 0)^2/3 - 2*(Y 0 0)*(Y 1 1)/3 - (Y 0 1)^2/3 + (Y 1 1)^2/3) * e4 + (-5*(Y 0 0)^2/4 - (Y 0 0)*(Y 0 1)/4 - (Y 0 0)*(Y 1 0)/4 + 2*(Y 0 0)*(Y 1 1) + (Y 0 1)^2/2 + (Y 0 1)*(Y 1 0)/4 + 3*(Y 0 1)*(Y 1 1)/4 + (Y 1 0)^2 + (Y 1 0)*(Y 1 1)/4 - 3*(Y 1 1)^2/4) * e6 + ((Y 0 0)^2/2 + (Y 0 0)*(Y 0 1)/2 - (Y 0 0)*(Y 1 1)/2 - (Y 0 1)*(Y 1 0)/2 - (Y 0 1)*(Y 1 1)/2 - (Y 1 0)^2/2 - (Y 1 0)*(Y 1 1)/2) * e7 + (-(Y 0 0)^2/12 + (Y 0 0)*(Y 0 1)/12 + (Y 0 0)*(Y 1 0)/12 + (Y 0 0)*(Y 1 1)/6 + (Y 0 1)^2/6 + (Y 0 1)*(Y 1 0)/4 + (Y 0 1)*(Y 1 1)/12 + (Y 1 0)^2/6 + (Y 1 0)*(Y 1 1)/12 - (Y 1 1)^2/12) * e8 + ((Y 0 0)^2/3 - 2*(Y 0 0)*(Y 1 1)/3 - (Y 1 0)^2/3 + (Y 1 1)^2/3) * e12

/-- Single blocks: if `∑ₗ qₗ(Xₗ, Xₗ)` vanishes on `Σ`, then every `qₗ(Y, Y)` is `qₗ(1, 1) det Y`
and the `qₗ(1, 1)` sum to zero. -/
theorem single_eq (q : Fin 4 → M2 →ₗ[ℂ] M2 →ₗ[ℂ] ℂ)
    (h : ∀ A B C D : M2, InLoop A B C D → q 0 A A + q 1 B B + q 2 C C + q 3 D D = 0) :
    (∀ l Y, q l Y Y = q l 1 1 * Y.det) ∧ ∑ l, q l 1 1 = 0 := by
  -- The first block, for any four forms.
  have first : ∀ q₀ q₁ q₂ q₃ : M2 →ₗ[ℂ] M2 →ₗ[ℂ] ℂ,
      (∀ A B C D : M2, InLoop A B C D → q₀ A A + q₁ B B + q₂ C C + q₃ D D = 0) →
      ∀ Y, q₀ Y Y = q₀ 1 1 * Y.det := by
    intro q₀ q₁ q₂ q₃ hq
    refine quadratic_eq_det_of_hom q₀ fun X Y hX hY => ?_
    -- the points `(XY, adj Y, adj X, 1)`, `(Y, adj Y, 1, 1)`, `(X, 1, adj X, 1)`, `(1, 1, 1, 1)`
    have hXY : (X * Y).det = 1 := by rw [Matrix.det_mul, hX, hY, one_mul]
    have e3 := hq (X * Y) Y.adjugate X.adjugate 1 ⟨hXY, by rw [det_adjugate_two, hY],
      by rw [det_adjugate_two, hX], Matrix.det_one, by
        rw [Matrix.mul_one, Matrix.mul_assoc X Y, mul_adjugate_of_det_eq_one hY, Matrix.mul_one,
          mul_adjugate_of_det_eq_one hX]⟩
    have e1 := hq Y Y.adjugate 1 1 ⟨hY, by rw [det_adjugate_two, hY], Matrix.det_one,
      Matrix.det_one, by rw [Matrix.mul_one, Matrix.mul_one, mul_adjugate_of_det_eq_one hY]⟩
    have e2 := hq X 1 X.adjugate 1 ⟨hX, Matrix.det_one, by rw [det_adjugate_two, hX],
      Matrix.det_one, by rw [Matrix.mul_one, Matrix.mul_one, mul_adjugate_of_det_eq_one hX]⟩
    have e4 := hq 1 1 1 1 ⟨Matrix.det_one, Matrix.det_one, Matrix.det_one, Matrix.det_one,
      by simp⟩
    linear_combination e3 - e1 - e2 + e4
  -- `Σ` is invariant under the cyclic rotation of the blocks.
  have rot : ∀ A B C D : M2, InLoop A B C D → InLoop B C D A := by
    rintro A B C D ⟨hA, hB, hC, hD, hP⟩
    refine ⟨hB, hC, hD, hA, ?_⟩
    have : A * (B * C * D) = 1 := by simpa only [Matrix.mul_assoc] using hP
    exact mul_eq_one_comm.mp this
  refine ⟨fun l Y => ?_, ?_⟩
  · fin_cases l
    · exact first (q 0) (q 1) (q 2) (q 3) h Y
    · refine first (q 1) (q 2) (q 3) (q 0) (fun A B C D hl => ?_) Y
      have := h D A B C (rot _ _ _ _ (rot _ _ _ _ (rot _ _ _ _ hl)))
      linear_combination this
    · refine first (q 2) (q 3) (q 0) (q 1) (fun A B C D hl => ?_) Y
      have := h C D A B (rot _ _ _ _ (rot _ _ _ _ hl))
      linear_combination this
    · refine first (q 3) (q 0) (q 1) (q 2) (fun A B C D hl => ?_) Y
      have := h B C D A (rot _ _ _ _ hl)
      linear_combination this
  · have := h 1 1 1 1 ⟨Matrix.det_one, Matrix.det_one, Matrix.det_one, Matrix.det_one, by simp⟩
    simpa [Fin.sum_univ_four] using this

end QuantumLoops.Square.SqSpace
