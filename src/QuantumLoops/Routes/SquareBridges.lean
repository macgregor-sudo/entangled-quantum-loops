/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Routes.Return
public import QuantumLoops.Square.Optimal
public import QuantumLoops.Square.Composition
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

open Challenge.EntangledLoops QuantumLoops.Core

namespace QuantumLoops.Routes

/-- Opposite orientations of a square diagonal yield the same entries up to signs
and permutation. -/
theorem opposite_route (F B : RouteMatrix 2) :
    routeDifference B F = -(routeDifference F B).adjugate := by
  have h := QuantumLoops.Square.SqSpace.adj2.map_sub F B.adjugate
  change (F - B.adjugate).adjugate = F.adjugate - B.adjugate.adjugate at h
  rw [routeDifference, routeDifference, h, QuantumLoops.Square.SqSpace.adjugate_adjugate_two,
    neg_sub]

/-- Determinant expansion used in the two product differences of the square. -/
theorem det_sub_adjugate (F B : RouteMatrix 2) :
    (F - B.adjugate).det = F.det + B.det - (F * B).trace := by
  simp [Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The three determinant differences `ρ₀, ρ₁, ρ₂` span every zero-sum linear combination of
the four link determinants. -/
theorem square_determinant_basis (c : Fin 4 → ℂ) (hc : ∑ j, c j = 0) (x : Space 4 2) :
    (∑ j, c j * (block x j).det) =
      ((c 0 + c 2) / 2) * rho0 x + ((c 0 - c 2) / 2) * rho1 x +
        ((c 1 - c 3) / 2) * rho2 x := by
  simp only [Fin.sum_univ_four, rho0, rho1, rho2] at hc ⊢
  linear_combination ((block x 1).det + (block x 3).det) / 2 * hc

/-- The spinor coordinates form a complex linear bijection, with squared-norm
preservation given by `Square.frob_spinor`. -/
def spinorLinearEquiv : Space 4 2 ≃ₗ[ℂ] QuantumLoops.Square.OctC × QuantumLoops.Square.OctC :=
  LinearEquiv.ofBijective
    { toFun := fun x => (QuantumLoops.Square.spinorU x, QuantumLoops.Square.spinorV x)
      map_add' := fun x y => by
        have e := QuantumLoops.Square.SqSpace.adj2.map_add (block x 2) (block y 2)
        change (block x 2 + block y 2).adjugate =
          (block x 2).adjugate + (block y 2).adjugate at e
        simp [QuantumLoops.Square.spinorU, QuantumLoops.Square.spinorV, e, smul_add]
      map_smul' := fun z x => by
        simp [QuantumLoops.Square.spinorU, QuantumLoops.Square.spinorV, Matrix.adjugate_smul,
          Fintype.card_fin, smul_smul, mul_comm] }
    QuantumLoops.Square.spinor_bijective

/-- The detection probability of the square test `Π₁₀` in the norm and product coordinates. -/
theorem square_octonion_probability (x : Space 4 2) :
    let u := QuantumLoops.Square.spinorU x
    let v := QuantumLoops.Square.spinorV x
    let w := QuantumLoops.Square.octCMul u v
    detectionProbability Pi10 x =
      (‖QuantumLoops.Square.octCNorm u‖ ^ 2 + ‖QuantumLoops.Square.octCNorm v‖ ^ 2 +
        frob w.1 + frob w.2) / 2 := by
  simp only [QuantumLoops.Square.octCNorm_spinorU, QuantumLoops.Square.octCNorm_spinorV,
    QuantumLoops.Square.octCMul_spinor, QuantumLoops.Square.detectionProbability_Pi10]
  have e : frob (Complex.I • (rForm x).adjugate) = frob (rForm x) := by
    simp [frob, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    ring
  rw [e]
  ring

/-- Each nonzero partial derivative picks out the partner entry of the relation. -/
theorem square_relation_partial (v : Var10) :
    MvPolynomial.pderiv (Sum.inl v) Gamma0 =
      MvPolynomial.C (2 * QuantumLoops.Square.relSign v) *
        MvPolynomial.X (Sum.inl (QuantumLoops.Square.relPartner v)) := by
  rcases v with (⟨i, j⟩ | ⟨i, j⟩) | a
  all_goals
    first | (fin_cases i <;> fin_cases j) | fin_cases a
  all_goals
    norm_num [Gamma0, MvPolynomial.pderiv_X, QuantumLoops.Square.relSign,
      QuantumLoops.Square.relPartner, QuantumLoops.Square.adjSign]

theorem square_relation_partial_rho0 :
    MvPolynomial.pderiv (Sum.inr ()) Gamma0 = 0 := by
  simp [Gamma0, MvPolynomial.pderiv_X]

/-- The first derivatives of the unique quadratic relation span the ten forms. -/
theorem square_relation_partial_span :
    formSpan (fun v : Var11 => fun x : Space 4 2 =>
      MvPolynomial.eval (fun i => forms11 i x) (MvPolynomial.pderiv v Gamma0)) =
      formSpan forms10 := by
  let c (v : Var10) := (2 : ℂ) * QuantumLoops.Square.relSign v
  let w (v : Var11) : Copies 4 2 2 :=
    Sum.elim (fun i => star (c i) • QuantumLoops.Square.formVec
      (Sum.inl (QuantumLoops.Square.relPartner i))) (fun _ => 0) v
  have hw (i : Var11) : Represents (w i) (fun x =>
      MvPolynomial.eval (fun j => forms11 j x) (MvPolynomial.pderiv i Gamma0)) := by
    rcases i with i | u
    · obtain ⟨hs, hr⟩ := QuantumLoops.Square.represents_formVec10
        (QuantumLoops.Square.relPartner i)
      refine ⟨Submodule.smul_mem _ _ hs, fun x => ?_⟩
      change ⟪star (c i) • _, tpow 2 x⟫_ℂ = _
      simp only [inner_smul_left, starRingEnd_apply, star_star, hr x, square_relation_partial,
        map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, c, forms11, Sum.elim_inl]
    · cases u
      simp [w, square_relation_partial_rho0, Represents]
  rw [formSpan_eq_span _ w hw, formSpan_eq_span _ _ QuantumLoops.Square.represents_formVec10]
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
  · rcases i with i | u
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
    · exact Submodule.zero_mem _
  · let j := QuantumLoops.Square.relPartner i
    have hc : star (c j) ≠ 0 := by
      simp [c, QuantumLoops.Square.relSign_ne_zero]
    have hmem := Submodule.smul_mem (Submodule.span ℂ (Set.range w)) (star (c j))⁻¹
      (Submodule.subset_span (Set.mem_range_self (Sum.inl j)))
    have e : (star (c j))⁻¹ • w (Sum.inl j) = QuantumLoops.Square.formVec (Sum.inl i) := by
      change (star (c j))⁻¹ • (star (c j) • QuantumLoops.Square.formVec
        (Sum.inl (QuantumLoops.Square.relPartner j))) = _
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, show QuantumLoops.Square.relPartner j = i from
        QuantumLoops.Square.relPartner_relPartner i]
    rwa [e] at hmem


private theorem frob_opposite_route (F B : RouteMatrix 2) :
    frob (routeDifference B F) = frob (routeDifference F B) := by
  rw [opposite_route F B]
  simp [frob, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  ring

/-- Using both orientations of each square diagonal duplicates the sum of the two
retained squared Frobenius norms. -/
theorem square_four_cuts_double (F B G D : RouteMatrix 2) :
    frob (routeDifference F B) + frob (routeDifference G D) +
      frob (routeDifference B F) + frob (routeDifference D G) =
      2 * (frob (routeDifference F B) + frob (routeDifference G D)) := by
  rw [frob_opposite_route F B, frob_opposite_route G D]
  ring


end QuantumLoops.Routes
