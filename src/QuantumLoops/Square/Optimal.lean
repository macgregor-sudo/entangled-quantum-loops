/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Square.Forms
public import QuantumLoops.Square.Relation
public import QuantumLoops.Square.Spinors
public import QuantumLoops.Square.Space
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The optimal tests on the square

The optimal tests in `thm:optimal` (b), consequences of the relation in `thm:relation`, and detection
probabilities on Bryant's representatives.

## Main results

* `unambProj_eq_Pi11`: `Π_W = Π₁₁`, from `thm:forms` (`unambSpace_four_two_two_eq`).
* `pStar_eq_one_eighth`: `p*(4, 2) = 1/8` (`thm:power`).
* `power_eq_one_eighth_iff`: an unambiguous test has power `1/8` iff `Π₈ ≤ E ≤ Π₁₁`
  (`thm:optimal`).
* `reversalSpan_eq_formSpan_forms8`: the projected reversed states span `W₈`.
* `relTensor_mem_range_map_iff`: `W₁₀` is the smallest
  subspace `U` with the relation, as a tensor over `W₁₁`, in `U ⊗ U`.
* `tmap_comp_Pi10_comm`: `Π₁₀` commutes with `V ⊗ V`
  for every unitary `V` with `(V ⊗ V) W₁₁ = W₁₁`.
* `detectionProbability_Pi10_of_spinor`: `r₁₀ = (1/8) cos² 2θ` on Bryant's representatives
  (`eq:prep:bryant`).

## Proof

For `thm:optimal` (b), the reversal of link `0` of the reference state with frame `(U₀, I, I, U₃)`
has `(P, R) = (−U₀/4, U₃†/4)`, and `SU(2)` spans `M₂(ℂ)` (`span_specialUnitaryGroup_fin_two`).
For equivariance, use the relation in `thm:relation` as the bilinear form
`β(s, t) = ∑ Γ_{vw} ⟪w_v, s⟫ ⟪w_w, t⟫` on `Sym² H`. Uniqueness of the relation implies that `β` is carried by `V ⊗ V` to a
multiple of itself; contracting with `w_{ρ₀}`, on which `β` vanishes, shows that `V ⊗ V` keeps
`W₁₀ = W₁₁ ∩ w_{ρ₀}⊥`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix TensorProduct

open Challenge.EntangledLoops QuantumLoops.Core

namespace QuantumLoops.Square

/-! ## `thm:optimal` -/

/-- By `thm:forms` (b), `Π_W = Π₁₁` on the square. -/
theorem unambProj_eq_Pi11 :
    (unambSpace 4 2 2).starProjection = Pi11 :=
  Submodule.starProjection_inj.mpr unambSpace_four_two_two_eq

/-- On a reversed state the three determinant differences `ρ₀, ρ₁, ρ₂` vanish, so
`Π₁₁ (revState i g)^{⊗2} = Π₈ (revState i g)^{⊗2}`. -/
theorem Pi11_tpow_revState (i : Fin 4) (g : Frames 4 2) :
    Pi11 (tpow 2 (revState i g)) = Pi8 (tpow 2 (revState i g)) := by
  rw [Pi11_apply, Pi8_apply]
  simp only [Fintype.sum_sum_type, (represents_formVec _).2, Fin.sum_univ_two,
    Finset.univ_unique, Finset.sum_singleton]
  simp [forms11, forms10, rho1_revState, rho2_revState, rho0_revState, formNormSq]

/-- `Π₈ x^{⊗2}` in terms of the values of the eight forms: `∑ᵥ (fᵥ(x)/2) wᵥ`. -/
theorem Pi8_tpow (x : Space 4 2) :
    Pi8 (tpow 2 x) = ∑ v : Var8, (forms8 v x / 2) • formVec (Sum.inl (Sum.inl v)) := by
  rw [Pi8_apply]
  simp only [(represents_formVec8 _).2]

/-- The linear map `(X, Y) ↦ ∑ X_{ij} w_{P_{ij}} + ∑ Y_{ij} w_{R_{ij}}` onto `W₈`. -/
def pairToW8 : (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ] Copies 4 2 2 where
  toFun XY := ∑ ij : Fin 2 × Fin 2, XY.1 ij.1 ij.2 • formVec (Sum.inl (Sum.inl (Sum.inl ij))) +
    ∑ ij : Fin 2 × Fin 2, XY.2 ij.1 ij.2 • formVec (Sum.inl (Sum.inl (Sum.inr ij)))
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum, RingHom.id_apply, smul_add]

/-- `Π₈ x^{⊗2} = pairToW8 (P/2, R/2)`. -/
theorem Pi8_tpow_eq_pairToW8 (x : Space 4 2) :
    Pi8 (tpow 2 x) = pairToW8 ((1 / 2 : ℂ) • (pForm x, rForm x)) := by
  rw [Pi8_tpow]
  simp only [pairToW8, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_sum_type, forms8,
    Sum.elim_inl, Sum.elim_inr, Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun ij _ => by rw [div_eq_inv_mul]; norm_num

/-- `-U` lies in `SU(2)`. -/
def negSU (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨-(U : Matrix (Fin 2) (Fin 2) ℂ), by
    have hU := U.2
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff] at hU ⊢
    refine ⟨?_, ?_⟩
    · rw [star_neg, neg_mul_neg]; exact hU.1
    · rw [Matrix.det_neg]; simp [hU.2]⟩

/-- An element of `SU(2)` given by an explicit matrix. -/
def mkSU (M : Matrix (Fin 2) (Fin 2) ℂ) (h1 : M * star M = 1) (h2 : M.det = 1) :
    Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨M, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr h1, h2⟩⟩

/-- `SU(2)` spans `M₂(ℂ)`: the matrix units are combinations of `I`, `iσ₁`, `iσ₂`, `iσ₃`. -/
theorem span_specialUnitaryGroup_fin_two :
    Submodule.span ℂ (Set.range ((↑) : Matrix.specialUnitaryGroup (Fin 2) ℂ →
      Matrix (Fin 2) (Fin 2) ℂ)) = ⊤ := by
  set S := Submodule.span ℂ (Set.range ((↑) : Matrix.specialUnitaryGroup (Fin 2) ℂ →
    Matrix (Fin 2) (Fin 2) ℂ))
  have mem : ∀ U : Matrix.specialUnitaryGroup (Fin 2) ℂ, (U : Matrix (Fin 2) (Fin 2) ℂ) ∈ S :=
    fun U => Submodule.subset_span ⟨U, rfl⟩
  -- `iσ₃`, `iσ₂`, `iσ₁`
  have h3 : !![Complex.I, 0; 0, -Complex.I] ∈ S := mem (mkSU _ (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
    (by simp [Matrix.det_fin_two]))
  have h2 : !![0, 1; -1, 0] ∈ S := mem (mkSU (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
    (by simp [Matrix.det_fin_two]))
  have h1 : !![0, Complex.I; Complex.I, 0] ∈ S := mem (mkSU _ (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
    (by simp [Matrix.det_fin_two]))
  have h0 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ S := mem 1
  have hsingle : ∀ i j : Fin 2, Matrix.single i j (1 : ℂ) ∈ S := by
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) =
          (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
            Complex.I • !![Complex.I, 0; 0, -Complex.I]) := by
        ext i j; fin_cases i <;> fin_cases j
        all_goals simp
        ring_nf
      rw [this]; exact S.smul_mem _ (S.sub_mem h0 (S.smul_mem _ h3))
    · have : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) =
          (1 / 2 : ℂ) • (!![0, 1; -1, 0] - Complex.I • !![0, Complex.I; Complex.I, 0]) := by
        ext i j; fin_cases i <;> fin_cases j
        all_goals simp
        ring_nf
      rw [this]; exact S.smul_mem _ (S.sub_mem h2 (S.smul_mem _ h1))
    · have : Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) =
          (-1 / 2 : ℂ) • (!![0, 1; -1, 0] + Complex.I • !![0, Complex.I; Complex.I, 0]) := by
        ext i j; fin_cases i <;> fin_cases j
        all_goals simp
        ring_nf
      rw [this]; exact S.smul_mem _ (S.add_mem h2 (S.smul_mem _ h1))
    · have : Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) =
          (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
            Complex.I • !![Complex.I, 0; 0, -Complex.I]) := by
        ext i j; fin_cases i <;> fin_cases j
        all_goals simp
        ring_nf
      rw [this]; exact S.smul_mem _ (S.add_mem h0 (S.smul_mem _ h3))
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => by
    rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]]
    exact S.smul_mem _ (hsingle i j)

/-- `thm:optimal`, proof: the projected reversed states span `L = W₈`. -/
theorem reversalSpan_eq_formSpan_forms8 :
    Loops.reversalSpan 4 2 2 = formSpan forms8 := by
  have hgen : ∀ (g : Frames 4 2) (i : Fin 4),
      (unambSpace 4 2 2).starProjection (tpow 2 (revState i g)) = Pi8 (tpow 2 (revState i g)) :=
    fun g i => by rw [unambProj_eq_Pi11, Pi11_tpow_revState]
  apply le_antisymm
  · -- each projected reversed state lies in `W₈`
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨g, i⟩, rfl⟩
    show (unambSpace 4 2 2).starProjection (tpow 2 (revState i g)) ∈ formSpan forms8
    rw [hgen]
    exact (formSpan forms8).starProjection_apply_mem _
  · -- With `U₁ = U₂ = I`, reversing link `0` gives `(P, R) = (−U₀/4, U₃†/4)`, and `U₀`, `U₃` are
    -- independent in `SU(2)`, which spans `M₂(ℂ)`.
    set C := (Loops.reversalSpan 4 2 2).comap pairToW8
    have hpt : ∀ U₀ U₃ : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        ((-1 / 8 : ℂ) • (U₀ : Matrix (Fin 2) (Fin 2) ℂ),
          (1 / 8 : ℂ) • star (U₃ : Matrix (Fin 2) (Fin 2) ℂ)) ∈ C := by
      intro U₀ U₃
      set g : Frames 4 2 := ![U₀, 1, 1, U₃]
      have hmem : (unambSpace 4 2 2).starProjection (tpow 2 (revState 0 g)) ∈
          Loops.reversalSpan 4 2 2 := Submodule.subset_span ⟨(g, 0), rfl⟩
      rw [hgen, Pi8_tpow_eq_pairToW8, pForm_revState, rForm_revState] at hmem
      have h01 : link g 0 * link g 1 = (U₀ : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp [g, link]
      have h12 : link g 1 * link g 2 = star (U₃ : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp [g, link]
      rw [h01, h12] at hmem
      show pairToW8 _ ∈ Loops.reversalSpan 4 2 2
      convert hmem using 2
      ext <;> simp [Matrix.smul_apply] <;> ring
    -- `(U, 0)` and `(0, U)` lie in `C`
    have hl : ∀ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        ((U : Matrix (Fin 2) (Fin 2) ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ C := by
      intro U
      have h := C.smul_mem (4 : ℂ) (C.sub_mem (hpt (negSU U) 1) (hpt U 1))
      convert h using 1
      ext
      all_goals simp [negSU, Matrix.smul_apply]
      ring
    have hr : ∀ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        ((0 : Matrix (Fin 2) (Fin 2) ℂ), (U : Matrix (Fin 2) (Fin 2) ℂ)) ∈ C := by
      intro U
      have h := C.smul_mem (4 : ℂ) (C.sub_mem (hpt 1 (star U)) (hpt 1 (negSU (star U))))
      convert h using 1
      ext
      all_goals simp [negSU, Matrix.smul_apply]
      ring
    have hC : C = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨X, Y⟩ -
      have hX : X ∈ C.comap (LinearMap.inl ℂ _ (Matrix (Fin 2) (Fin 2) ℂ)) := by
        have : Submodule.span ℂ (Set.range ((↑) : Matrix.specialUnitaryGroup (Fin 2) ℂ →
            Matrix (Fin 2) (Fin 2) ℂ)) ≤ C.comap (LinearMap.inl ℂ _ _) :=
          Submodule.span_le.mpr (by rintro _ ⟨U, rfl⟩; exact hl U)
        exact this (span_specialUnitaryGroup_fin_two ▸ Submodule.mem_top)
      have hY : Y ∈ C.comap (LinearMap.inr ℂ (Matrix (Fin 2) (Fin 2) ℂ) _) := by
        have : Submodule.span ℂ (Set.range ((↑) : Matrix.specialUnitaryGroup (Fin 2) ℂ →
            Matrix (Fin 2) (Fin 2) ℂ)) ≤ C.comap (LinearMap.inr ℂ _ _) :=
          Submodule.span_le.mpr (by rintro _ ⟨U, rfl⟩; exact hr U)
        exact this (span_specialUnitaryGroup_fin_two ▸ Submodule.mem_top)
      have := C.add_mem hX hY
      simpa using this
    rw [formSpan_forms8_eq, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    have hmem : ∀ XY, pairToW8 XY ∈ Loops.reversalSpan 4 2 2 := fun XY =>
      (show XY ∈ C from hC ▸ Submodule.mem_top)
    rcases v with ij | ij
    · have := hmem (Matrix.single ij.1 ij.2 1, 0)
      convert this using 1
      simp only [pairToW8, LinearMap.coe_mk, AddHom.coe_mk, Matrix.zero_apply, zero_smul,
        Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single ij (fun b _ hb => by
        rw [Matrix.single_apply,
          ite_eq_right_iff.mpr fun h => absurd (Prod.ext h.1.symm h.2.symm) hb,
          zero_smul]) (by simp)]
      simp
    · have := hmem (0, Matrix.single ij.1 ij.2 1)
      convert this using 1
      simp only [pairToW8, LinearMap.coe_mk, AddHom.coe_mk, Matrix.zero_apply, zero_smul,
        Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single ij (fun b _ hb => by
        rw [Matrix.single_apply,
          ite_eq_right_iff.mpr fun h => absurd (Prod.ext h.1.symm h.2.symm) hb,
          zero_smul]) (by simp)]
      simp

/-- `thm:power`: `p*(4, 2) = 1/8`. -/
theorem pStar_eq_one_eighth :
    pStar 4 2 2 = 1 / 8 := by
  -- `p* = r(Π_W, revState 0 1) = r(Π₁₁, revState 0 1) = 1/8` (`lem:tests` (b)).
  rw [Loops.pStar_eq (by norm_num), unambProj_eq_Pi11]
  exact detectionProbability_Pi11_revState _ _

/-- `thm:optimal`: an unambiguous test has power `1/8` iff `Π₈ ≤ E ≤ Π₁₁`. -/
theorem power_eq_one_eighth_iff (E : Op 4 2 2)
    (hE : IsUnambiguous E) : power E = 1 / 8 ↔ Pi8 ≤ E ∧ E ≤ Pi11 := by
  -- `lem:tests` with `L = W₈` and `W = W₁₁`.
  have h := Loops.optimum_iff (by norm_num) E hE
  rwa [pStar_eq_one_eighth, unambProj_eq_Pi11,
    Submodule.starProjection_inj.mpr (reversalSpan_eq_formSpan_forms8)] at h

/-! ## `thm:relation` -/

/-- The symmetric coefficient matrix of `Γ₀ = det y − det z − η₁η₂`. -/
def relCoeff : Var11 → Var11 → ℂ
  | .inl (.inl (.inl (i, j))), .inl (.inl (.inl (k, l))) =>
      if k = i.rev ∧ l = j.rev then adjSign i j / 2 else 0
  | .inl (.inl (.inr (i, j))), .inl (.inl (.inr (k, l))) =>
      if k = i.rev ∧ l = j.rev then -adjSign i j / 2 else 0
  | .inl (.inr a), .inl (.inr b) => if a = b then 0 else -1 / 2
  | _, _ => 0

/-- `relCoeff` is the symmetric matrix of `Γ₀`: `Γ₀(X) = ∑ relCoeff v w X_v X_w`. -/
theorem eval_Gamma0_eq_sum_relCoeff (X : Var11 → ℂ) :
    MvPolynomial.eval X Gamma0 = ∑ v, ∑ w, relCoeff v w * X v * X w := by
  simp only [Gamma0, map_sub, map_mul, MvPolynomial.eval_X, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, relCoeff,
    adjSign]
  simp
  ring

/-- `relCoeff` is symmetric. -/
theorem relCoeff_symm (v w : Var11) : relCoeff v w = relCoeff w v := by
  rcases v with ((⟨i, j⟩ | ⟨i, j⟩) | a) | u <;> rcases w with ((⟨k, l⟩ | ⟨k, l⟩) | b) | u' <;>
    simp only [relCoeff]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [adjSign]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [adjSign]
  · fin_cases a <;> fin_cases b <;> simp

/-- The relation `Γ₀` as an element of `Sym² W₁₁ ⊆ W₁₁ ⊗ W₁₁`, each variable replaced by the
vector of its form. -/
def relTensor : Copies 4 2 2 ⊗[ℂ] Copies 4 2 2 :=
  ∑ v, ∑ w, relCoeff v w • (formVec v ⊗ₜ[ℂ] formVec w)

/-- `Γ₀` does not involve `ρ₀` (first slot). -/
theorem relCoeff_inr_left (u : Unit) (w : Var11) : relCoeff (Sum.inr u) w = 0 := by
  rcases w with ((_ | _) | _) | _ <;> rfl

/-- `Γ₀` does not involve `ρ₀` (second slot). -/
theorem relCoeff_inr_right (v : Var11) (u : Unit) : relCoeff v (Sum.inr u) = 0 := by
  rcases v with ((_ | _) | _) | _ <;> rfl

/-- The variable paired with `v` in `Γ₀`: `y_{ij} ↔ y_{1−i,1−j}`, `z_{ij} ↔ z_{1−i,1−j}`,
`η₁ ↔ η₂`. -/
def relPartner : Var10 → Var10
  | .inl (.inl (i, j)) => .inl (.inl (i.rev, j.rev))
  | .inl (.inr (i, j)) => .inl (.inr (i.rev, j.rev))
  | .inr a => .inr a.rev

/-- Pairing is an involution. -/
theorem relPartner_relPartner (v : Var10) : relPartner (relPartner v) = v := by
  rcases v with (⟨i, j⟩ | ⟨i, j⟩) | a <;> simp [relPartner]

/-- The coefficient of `X_v X_{partner v}` in the symmetric matrix of `Γ₀`. -/
def relSign : Var10 → ℂ
  | .inl (.inl (i, j)) => adjSign i j / 2
  | .inl (.inr (i, j)) => -adjSign i j / 2
  | .inr _ => -1 / 2

/-- These coefficients are nonzero. -/
theorem relSign_ne_zero (v : Var10) : relSign v ≠ 0 := by
  rcases v with (⟨i, j⟩ | ⟨i, j⟩) | a <;> simp only [relSign, adjSign] <;> (try split_ifs) <;>
    norm_num

/-- Row `v` of the relation: `∑_w Γ_{vw} w_w ∈ W₁₁`. -/
def relRow (v : Var10) : Copies 4 2 2 := ∑ w, relCoeff (Sum.inl v) w • formVec w

/-- Each row of the relation is a nonzero multiple of the vector of the partner form. -/
theorem relRow_eq (v : Var10) :
    relRow v = relSign v • formVec (Sum.inl (relPartner v)) := by
  rcases v with (⟨i, j⟩ | ⟨i, j⟩) | a <;>
  · first
    | (fin_cases i <;> fin_cases j)
    | fin_cases a
    all_goals
      simp [relRow, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, relCoeff,
        relPartner, relSign, adjSign]

/-- Contraction of the first tensor factor with `⟪a, ·⟫`: `s ⊗ t ↦ ⟪a, s⟫ t`. -/
def contract (a : Copies 4 2 2) : Copies 4 2 2 ⊗[ℂ] Copies 4 2 2 →ₗ[ℂ] Copies 4 2 2 :=
  TensorProduct.lift ((LinearMap.lsmul ℂ (Copies 4 2 2)).comp (innerₛₗ ℂ a))

theorem contract_tmul (a s t : Copies 4 2 2) : contract a (s ⊗ₜ[ℂ] t) = ⟪a, s⟫_ℂ • t := by
  simp [contract]

/-- Contracting a tensor of `U ⊗ U` lands in `U`. -/
theorem contract_map_subtype_mem (U : Submodule ℂ (Copies 4 2 2)) (a : Copies 4 2 2)
    (z : U ⊗[ℂ] U) : contract a (TensorProduct.map U.subtype U.subtype z) ∈ U := by
  induction z using TensorProduct.inductionOn with
  | tmul s t => rw [TensorProduct.map_tmul, contract_tmul]; exact U.smul_mem _ t.2
  | add x y hx hy => rw [map_add, map_add]; exact U.add_mem hx hy

/-- Contracting the relation with `w_v` gives `‖w_v‖²` times row `v`. -/
theorem contract_relTensor (v : Var10) :
    contract (formVec (Sum.inl v)) relTensor = (formNormSq (Sum.inl v) : ℂ) • relRow v := by
  simp only [relTensor, map_sum, map_smul, contract_tmul, inner_formVec_formVec, ite_smul,
    zero_smul, smul_ite, smul_zero, relRow, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  rw [smul_smul, mul_comm, ← smul_smul]

/-- The relation in `thm:relation` lies in `U ⊗ U` iff `W₁₀ ⊆ U`; so
`W₁₀` is the smallest such subspace. Stated for every subspace `U`, not only `U ⊆ W₁₁`. -/
theorem relTensor_mem_range_map_iff (U : Submodule ℂ (Copies 4 2 2)) :
    relTensor ∈ LinearMap.range (TensorProduct.map U.subtype U.subtype) ↔
      formSpan forms10 ≤ U := by
  constructor
  · -- Contract the first factor with `⟪w_v, ·⟫`: the rows of the relation lie in `U`.
    rintro ⟨z, hz⟩
    have hrow : ∀ v : Var10, relRow v ∈ U := by
      intro v
      have h := contract_map_subtype_mem U (formVec (Sum.inl v)) z
      rw [hz, contract_relTensor] at h
      exact (U.smul_mem_iff (by exact_mod_cast (formNormSq_pos _).ne')).mp h
    rw [formSpan_forms10_eq, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    have h := hrow (relPartner u)
    rw [relRow_eq, relPartner_relPartner] at h
    exact (U.smul_mem_iff (relSign_ne_zero _)).mp h
  · -- Every nonzero term of the relation involves only the ten forms other than `ρ₀`.
    intro hU
    refine Submodule.sum_mem _ fun v _ => Submodule.sum_mem _ fun w _ => ?_
    rcases v with v | u
    · rcases w with w | u
      · have hv : formVec (Sum.inl v) ∈ U := hU (formSpan_forms10_eq ▸
          Submodule.subset_span ⟨v, rfl⟩)
        have hw : formVec (Sum.inl w) ∈ U := hU (formSpan_forms10_eq ▸
          Submodule.subset_span ⟨w, rfl⟩)
        exact Submodule.smul_mem _ _ ⟨⟨_, hv⟩ ⊗ₜ[ℂ] ⟨_, hw⟩, by simp⟩
      · rw [relCoeff_inr_right, zero_smul]; exact Submodule.zero_mem _
    · rw [relCoeff_inr_left, zero_smul]; exact Submodule.zero_mem _

/-! ### Equivariance of `Π₁₀` -/

/-- The bilinear form of the relation on `Sym² H`: `β(s, t) = ∑ Γ_{vw} ⟪w_v, s⟫ ⟪w_w, t⟫`, so that
`β(x ⊗ x, x ⊗ x) = Γ₀(forms(x))`. -/
def relForm (s t : Copies 4 2 2) : ℂ :=
  ∑ v, ∑ w, relCoeff v w * ⟪formVec v, s⟫_ℂ * ⟪formVec w, t⟫_ℂ

theorem relForm_tpow (x : Space 4 2) : relForm (tpow 2 x) (tpow 2 x) = 0 := by
  have h := eval_Gamma0_forms11 x
  rw [eval_Gamma0_eq_sum_relCoeff] at h
  simpa [relForm, (represents_formVec _).2] using h

theorem relForm_symm (s t : Copies 4 2 2) : relForm s t = relForm t s := by
  unfold relForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [relCoeff_symm]; ring

/-- Polarization of `β`. -/
theorem relForm_add_add (s t : Copies 4 2 2) :
    relForm (s + t) (s + t) = relForm s s + 2 * relForm s t + relForm t t := by
  have h := relForm_symm t s
  unfold relForm at h ⊢
  simp only [inner_add_right, mul_add, add_mul, Finset.sum_add_distrib] at h ⊢
  rw [h]; ring

/-- `⟪e, s⟫ = ∑ᵤ conj(⟪wᵤ, e⟫/‖wᵤ‖²) ⟪wᵤ, s⟫` for `e ∈ W₁₁`. -/
theorem inner_eq_sum_of_mem {e : Copies 4 2 2} (he : e ∈ formSpan forms11) (s : Copies 4 2 2) :
    ⟪e, s⟫_ℂ = ∑ u, star (⟪formVec u, e⟫_ℂ / (formNormSq u : ℂ)) * ⟪formVec u, s⟫_ℂ := by
  have hP : Pi11 e = e := (formSpan forms11).starProjection_eq_self_iff.mpr he
  conv_lhs => rw [← hP, Pi11_apply]
  simp only [sum_inner, inner_smul_left]
  rfl

/-- The adjoint of `V ⊗ V` is `V⁻¹ ⊗ V⁻¹`. -/
theorem adjoint_tmap_two (V : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2) :
    ContinuousLinearMap.adjoint (tmap 2 V.toLinearMap) = tmap 2 V.symm.toLinearMap := by
  rw [adjoint_tmap, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]

/-- `(V ⊗ V)(V⁻¹ ⊗ V⁻¹) = 1` and `(V⁻¹ ⊗ V⁻¹)(V ⊗ V) = 1`. -/
theorem tmap_two_symm_apply (V : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2) (s : Copies 4 2 2) :
    tmap 2 V.toLinearMap (tmap 2 V.symm.toLinearMap s) = s ∧
      tmap 2 V.symm.toLinearMap (tmap 2 V.toLinearMap s) = s := by
  have h := Core.tmap_mem_unitary 2 V
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_tmap_two] at h
  exact ⟨congrArg (· s) h.2, congrArg (· s) h.1⟩

/-- If `V ⊗ V` maps `W₁₁` onto itself, so does `V⁻¹ ⊗ V⁻¹`. -/
theorem map_tmap_two_symm (V : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2)
    (hV : (formSpan forms11).map (tmap 2 V.toLinearMap).toLinearMap = formSpan forms11) :
    (formSpan forms11).map (tmap 2 V.symm.toLinearMap).toLinearMap = formSpan forms11 := by
  apply le_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    rw [← hV] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    show tmap 2 V.symm.toLinearMap (tmap 2 V.toLinearMap z) ∈ _
    rw [(tmap_two_symm_apply V z).2]
    exact hz
  · intro w hw
    refine ⟨tmap 2 V.toLinearMap w, hV ▸ ⟨w, hw, rfl⟩, (tmap_two_symm_apply V w).2⟩

/-- A linear form in the eleven variables. -/
def linForm (c : Var11 → ℂ) : MvPolynomial Var11 ℂ :=
  ∑ u, MvPolynomial.C (c u) * MvPolynomial.X u

theorem totalDegree_linForm_le (c : Var11 → ℂ) : (linForm c).totalDegree ≤ 1 :=
  MvPolynomial.totalDegree_finsetSum_le fun u _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])

theorem eval_linForm (c X : Var11 → ℂ) : MvPolynomial.eval X (linForm c) = ∑ u, c u * X u := by
  simp [linForm]

/-- By uniqueness in `thm:relation`, if `V ⊗ V` maps `W₁₁` onto itself, the relation is
carried to a multiple of itself, `β((V⊗V)s, (V⊗V)s) = c β(s, s)`
(`eq_smul_Gamma0_of_eval_forms11`). -/
theorem exists_relForm_tmap (V : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2)
    (hV : (formSpan forms11).map (tmap 2 V.toLinearMap).toLinearMap = formSpan forms11) :
    ∃ c : ℂ, ∀ s, relForm (tmap 2 V.toLinearMap s) (tmap 2 V.toLinearMap s) = c * relForm s s := by
  set A := tmap 2 V.toLinearMap
  set B := tmap 2 V.symm.toLinearMap
  have hB : ∀ v, B (formVec v) ∈ formSpan forms11 := fun v => by
    rw [← map_tmap_two_symm V hV]
    exact ⟨formVec v, formSpan_forms11_eq ▸ Submodule.subset_span ⟨v, rfl⟩, rfl⟩
  -- `⟪w_v, A s⟫ = ⟪B w_v, s⟫` is a linear form in the coordinates `⟪w_u, s⟫`
  set b : Var11 → Var11 → ℂ := fun v u => star (⟪formVec u, B (formVec v)⟫_ℂ / (formNormSq u : ℂ))
  have hlin : ∀ v s, ⟪formVec v, A s⟫_ℂ = ∑ u, b v u * ⟪formVec u, s⟫_ℂ := fun v s => by
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_tmap_two]
    exact inner_eq_sum_of_mem (hB v) s
  set Γ' : MvPolynomial Var11 ℂ :=
    ∑ v, ∑ w, MvPolynomial.C (relCoeff v w) * linForm (b v) * linForm (b w)
  have hevalΓ : ∀ s, MvPolynomial.eval (fun u => ⟪formVec u, s⟫_ℂ) Γ' = relForm (A s) (A s) :=
    fun s => by simp [Γ', relForm, eval_linForm, hlin]
  have hdeg : Γ'.totalDegree ≤ 2 :=
    MvPolynomial.totalDegree_finsetSum_le fun v _ => MvPolynomial.totalDegree_finsetSum_le
      fun w _ => (MvPolynomial.totalDegree_mul _ _).trans (by
        have h1 := (MvPolynomial.totalDegree_mul (MvPolynomial.C (relCoeff v w)) (linForm (b v)))
        rw [MvPolynomial.totalDegree_C] at h1
        have := totalDegree_linForm_le (b v)
        have := totalDegree_linForm_le (b w)
        omega)
  obtain ⟨c, hc⟩ := eq_smul_Gamma0_of_eval_forms11 Γ' hdeg fun x => by
    have h := hevalΓ (tpow 2 x)
    simp only [(represents_formVec _).2] at h
    rw [h, tmap_tpow]
    exact relForm_tpow _
  refine ⟨c, fun s => ?_⟩
  rw [← hevalΓ, hc, MvPolynomial.smul_eval, eval_Gamma0_eq_sum_relCoeff, relForm]

/-- The coefficients of `Γ₀` are real. -/
theorem conj_relCoeff (v w : Var11) : conj (relCoeff v w) = relCoeff v w := by
  rcases v with ((⟨i, j⟩ | ⟨i, j⟩) | a) | u <;> rcases w with ((⟨k, l⟩ | ⟨k, l⟩) | b) | u' <;>
    simp only [relCoeff, map_zero] <;> (try fin_cases i) <;> (try fin_cases j) <;>
    (try fin_cases k) <;> (try fin_cases l) <;> (try fin_cases a) <;> (try fin_cases b) <;>
    simp [adjSign, map_ofNat]

/-- `β(s, w_p) = ‖w_p‖² conj(Γ_{p,p'}) ⟪w_{p'}, s⟫`, with `p'` the partner of `p`. -/
theorem relForm_formVec (s : Copies 4 2 2) (p : Var10) :
    relForm s (formVec (Sum.inl p)) =
      (formNormSq (Sum.inl p) : ℂ) *
        (conj (relSign p) * ⟪formVec (Sum.inl (relPartner p)), s⟫_ℂ) := by
  have hrow := congrArg (fun t => ⟪t, s⟫_ℂ) (relRow_eq p)
  simp only [relRow, sum_inner, inner_smul_left] at hrow
  rw [← hrow, relForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [inner_formVec_formVec, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [relCoeff_symm]
  have hr := conj_relCoeff (Sum.inl p) v
  rw [hr]; ring

/-- If `V ⊗ V` maps `W₁₁` onto itself, the image of `w_{ρ₀}` is orthogonal to `W₁₀`. -/
theorem inner_formVec_tmap_rho0 (V : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2)
    (hV : (formSpan forms11).map (tmap 2 V.toLinearMap).toLinearMap = formSpan forms11)
    (q : Var10) :
    ⟪formVec (Sum.inl q), tmap 2 V.toLinearMap (formVec (Sum.inr ()))⟫_ℂ = 0 := by
  set A := tmap 2 V.toLinearMap
  obtain ⟨c, hc⟩ := exists_relForm_tmap V hV
  -- polarized: `β(A s, A t) = c β(s, t)`
  have hpol : ∀ s t, relForm (A s) (A t) = c * relForm s t := fun s t => by
    have h := hc (s + t)
    rw [map_add, relForm_add_add, relForm_add_add, hc s, hc t] at h
    linear_combination h / 2
  -- `β(w_{ρ₀}, ·) = 0`
  have h0 : ∀ t, relForm (formVec (Sum.inr ())) t = 0 := fun t => by
    simp [relForm, inner_formVec_formVec, relCoeff_inr_left]
  -- every `w_p` is `A z` for some `z`
  have hp := relPartner_relPartner q
  obtain ⟨z, -, hz⟩ : formVec (Sum.inl (relPartner q)) ∈
      (formSpan forms11).map A.toLinearMap := by
    rw [hV]; exact formSpan_forms11_eq ▸ Submodule.subset_span ⟨_, rfl⟩
  have h := hpol (formVec (Sum.inr ())) z
  rw [h0, mul_zero] at h
  simp only [ContinuousLinearMap.coe_coe] at hz
  rw [hz, relForm_formVec, hp] at h
  have hn : (formNormSq (Sum.inl (relPartner q)) : ℂ) ≠ 0 := by
    exact_mod_cast (formNormSq_pos _).ne'
  simpa [hn, relSign_ne_zero] using h

/-- `W₁₀ = W₁₁ ∩ w_{ρ₀}⊥`. -/
theorem mem_formSpan_forms10_of {t : Copies 4 2 2} (ht : t ∈ formSpan forms11)
    (h0 : ⟪formVec (Sum.inr ()), t⟫_ℂ = 0) : t ∈ formSpan forms10 := by
  have hP : Pi11 t = t := (formSpan forms11).starProjection_eq_self_iff.mpr ht
  have h0' : ∀ u : Unit, ⟪formVec (Sum.inr u), t⟫_ℂ = 0 := fun _ => h0
  rw [← hP, Pi11_apply, Fintype.sum_sum_type]
  simp only [h0', zero_div, zero_smul, Finset.sum_const_zero, add_zero]
  rw [formSpan_forms10_eq]
  exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

/-- `Π₁₀` commutes with `V ⊗ V` for every unitary
`V` of `H_{4,2}` with `(V ⊗ V) W₁₁ = W₁₁`. -/
theorem tmap_comp_Pi10_comm (V : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2)
    (hV : (formSpan forms11).map (tmap 2 V.toLinearMap).toLinearMap = formSpan forms11) :
    tmap 2 V.toLinearMap ∘L Pi10 = Pi10 ∘L tmap 2 V.toLinearMap := by
  set A := tmap 2 V.toLinearMap
  have hA11 : ∀ w ∈ formSpan forms11, A w ∈ formSpan forms11 := fun w hw => hV ▸ ⟨w, hw, rfl⟩
  -- `A w_q ⊥ w_{ρ₀}`: apply the previous step to `V⁻¹`
  have hperp : ∀ q : Var10, ⟪formVec (Sum.inr ()), A (formVec (Sum.inl q))⟫_ℂ = 0 := by
    intro q
    have h := inner_formVec_tmap_rho0 V.symm (map_tmap_two_symm V hV) q
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_tmap_two, ← inner_conj_symm, h,
      map_zero]
  have hmaps : ∀ t ∈ formSpan forms10, A t ∈ formSpan forms10 := by
    intro t ht
    rw [formSpan_forms10_eq] at ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      exact mem_formSpan_forms10_of
        (hA11 _ (formSpan_forms11_eq ▸ Submodule.subset_span ⟨_, rfl⟩)) (hperp q)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  exact QuantumLoops.Tools.comp_starProjection_comm_of_mapsTo _ (Core.tmap_mem_unitary 2 V) hmaps

/-! ## Detection probabilities on Bryant's representatives -/

/-- `eq:prep:bryant`: on Bryant's representatives `u = (cos θ + i w sin θ)/√2`, `v = 0`, with `w`
an octonion orthogonal to `1` (here only `tr w₁ = 0` is used) and `ν(w) = 1`,
`r₁₀ = (1/8) cos² 2θ`. -/
theorem detectionProbability_Pi10_of_spinor (θ : ℝ) (w : OctC) (htr : w.1.trace = 0)
    (hν : octCNorm w = 1) (x : Space 4 2)
    (hu : spinorU x = ((Real.sqrt 2 : ℂ)⁻¹) •
      ((Real.cos θ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ)) +
        (Complex.I * Real.sin θ) • w))
    (hv : spinorV x = 0) :
    detectionProbability Pi10 x = Real.cos (2 * θ) ^ 2 / 8 := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcos : (Real.cos (2 * θ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 := by
    have : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ]
    exact_mod_cast this
  -- `ν(u) = (cos² θ + i sin θ cos θ tr w₁ − sin² θ ν(w))/2 = cos 2θ / 2`
  have hνu : octCNorm (spinorU x) = (Real.cos (2 * θ) : ℂ) / 2 := by
    rw [hu, hcos]
    rw [Matrix.trace_fin_two] at htr
    simp only [octCNorm, Matrix.det_fin_two] at hν
    simp only [octCNorm, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Matrix.det_fin_two, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), Matrix.zero_apply, smul_eq_mul]
    linear_combination (((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * Complex.I * Real.sin θ * Real.cos θ) * htr +
      (((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * Real.sin θ ^ 2 * Complex.I ^ 2) * hν +
      ((Real.cos θ : ℂ) ^ 2 + Real.sin θ ^ 2 * Complex.I ^ 2) * hs +
      (1 / 2 * Real.sin θ ^ 2 : ℂ) * Complex.I_sq
  have hprod : octCMul (spinorU x) (spinorV x) = 0 := by
    rw [hv]; simp [octCMul, Matrix.adjugate_zero]
  have h := four_detection_eq_bryant x
  rw [hprod, hv, hνu] at h
  have hb : bryantNormSq ((2 : ℂ) • (0 : OctC)) = 0 := by simp [bryantNormSq, frob]
  have hz : octCNorm (0 : OctC) = 0 := by simp [octCNorm]
  rw [hb, hz, add_zero, sub_zero, add_zero] at h
  rw [detectionProbability_Pi10]
  have hn : ‖(Real.cos (2 * θ) : ℂ) / 2‖ ^ 2 = Real.cos (2 * θ) ^ 2 / 4 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]; norm_num
  rw [hn] at h
  linarith

/-- `x⋆ = (I, 0, 0, 0)/√2` has `r₁₀ = 1/8`. -/
theorem detectionProbability_Pi10_xStar :
    detectionProbability Pi10
      (ofBlocks ![((Real.sqrt 2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ), 0, 0, 0]) = 1 / 8 := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [detectionProbability_Pi10]
  simp only [pForm, rForm, rho1, rho2, Core.block_ofBlocks]
  simp [hs, frob, Matrix.adjugate_zero]
  norm_num

end QuantumLoops.Square
