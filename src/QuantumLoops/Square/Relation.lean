/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EntangledLoops.Definitions
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The quadratic relation among the forms of the square

On `H_{4,2} = M₂(ℂ)⁴`, with `x = (A, B, C, D)`, the statement file defines the eleven quadratic
forms of the square: the entries of `P = AB − adj(CD)` and `R = BC − adj(DA)`, and
`ρ₁ = det A − det C`, `ρ₂ = det B − det D`, `ρ₀ = det A + det C − det B − det D`. This file proves
the determinant identity and uniqueness in `thm:relation`. The forms satisfy
`det P − det R = ρ₁ ρ₂`, and up to a scalar this is their only relation of degree at most two.

## Main results

* `det_pForm_sub_det_rForm`: `det P − det R = ρ₁ ρ₂` (`thm:relation`).
* `eval_Gamma0_forms11`: the polynomial `Γ₀ = det y − det z − η₁η₂` vanishes when the eleven forms
  are substituted.
* `eq_smul_Gamma0_of_eval_forms11`: a polynomial of total degree at most two in eleven variables
  that vanishes identically after substituting the eleven forms is a constant multiple of `Γ₀`
  (`thm:relation`).

## Proof

The uniqueness proof separates degrees as in the appendix on the square's quadratic relation. A polynomial of total degree at most two
is written as `c₀ + ∑ lᵥ aᵥ + ∑ qᵥ_w aᵥ a_w` with a symmetric coefficient matrix
(`eval_eq_quadRep`). The forms are homogeneous of degree two, so the substitutions at `x` and at
`i x` separate the linear and quadratic parts. The remaining coefficients of `Γ + c Γ₀` for a suitable `c`
are determined by evaluation at matrices built from signed matrix units. The appendix compares
coefficients of `t` at `(tI, B, 0, D)` and its cyclic shifts.
The remaining projector argument concerns `Π₁₀` and is proved in `QuantumLoops.Square.Optimal`.

## References

* The relation agrees, up to a signed permutation of coordinates, with the null identity of
  Movshev, *Straightened law for quantum isotropic Grassmannian OGr⁺(5,10)*,
  arXiv:1110.5868v2, Eq. (28) and the proof of Prop. 11.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate

open Challenge.EntangledLoops

namespace QuantumLoops.Square

/-- `thm:relation`: on `H_{4,2}`, `det P − det R = (det A − det C)(det B − det D)`. -/
theorem det_pForm_sub_det_rForm (x : Space 4 2) :
    (pForm x).det - (rForm x).det = rho1 x * rho2 x := by
  simp only [pForm, rForm, rho1, rho2, Matrix.det_fin_two, Matrix.adjugate_fin_two,
    Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- The relation `Γ₀ = det y − det z − η₁η₂` vanishes when the eleven forms of the square are
substituted for its variables. -/
theorem eval_Gamma0_forms11 (x : Space 4 2) :
    MvPolynomial.eval (fun v => forms11 v x) Gamma0 = 0 := by
  have h := det_pForm_sub_det_rForm x
  rw [Matrix.det_fin_two, Matrix.det_fin_two] at h
  simp only [Gamma0, map_sub, map_mul, MvPolynomial.eval_X, forms11, forms10, forms8,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination h

/-! ## Polynomials of total degree at most two -/

section QuadRep

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
open Finsupp in
/-- A nonzero exponent vector is `m' + single v 1` with `m'` of one less degree. -/
theorem exists_eq_add_single_one {m : σ →₀ ℕ} (hm : m ≠ 0) :
    ∃ v, ∃ m' : σ →₀ ℕ, m = m' + single v 1 ∧ m'.degree + 1 = m.degree := by
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.mp hm
  have hle : single v 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hv
    omega
  refine ⟨v, m - single v 1, (tsub_add_cancel_of_le hle).symm, ?_⟩
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [map_add, degree_single]

omit [Fintype σ] in
open Finsupp in
/-- An exponent vector of degree at most two is `0`, `single v 1` or `single v 1 + single w 1`. -/
theorem degree_le_two_cases {m : σ →₀ ℕ} (hm : m.degree ≤ 2) :
    m = 0 ∨ (∃ v, m = single v 1) ∨ ∃ v w, m = single v 1 + single w 1 := by
  by_cases h0 : m = 0
  · exact Or.inl h0
  obtain ⟨v, m₁, rfl, h₁⟩ := exists_eq_add_single_one h0
  by_cases h1 : m₁ = 0
  · exact Or.inr (Or.inl ⟨v, by simp [h1]⟩)
  obtain ⟨w, m₂, rfl, h₂⟩ := exists_eq_add_single_one h1
  have : m₂.degree = 0 := by omega
  rw [degree_eq_zero_iff] at this
  exact Or.inr (Or.inr ⟨w, v, by simp [this]⟩)

/-- The symmetric matrix of the quadratic part of a polynomial: the coefficient of `X_v²` on the
diagonal and half the coefficient of `X_v X_w` off it. -/
def qCoeff (Γ : MvPolynomial σ ℂ) (v w : σ) : ℂ :=
  if v = w then Γ.coeff (Finsupp.single v 2)
  else Γ.coeff (Finsupp.single v 1 + Finsupp.single w 1) / 2

omit [Fintype σ] in
theorem qCoeff_symm (Γ : MvPolynomial σ ℂ) (v w : σ) : qCoeff Γ v w = qCoeff Γ w v := by
  unfold qCoeff
  by_cases h : v = w
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_comm]

/-- A polynomial of total degree at most two is `c₀ + ∑ lᵥ aᵥ + ∑ qᵥ_w aᵥ a_w` as a function. -/
theorem eval_eq_quadRep (Γ : MvPolynomial σ ℂ) (hΓ : Γ.totalDegree ≤ 2) (a : σ → ℂ) :
    MvPolynomial.eval a Γ = Γ.coeff 0 + ∑ v, Γ.coeff (Finsupp.single v 1) * a v +
      ∑ v, ∑ w, qCoeff Γ v w * a v * a w := by
  -- the polynomial with the same coefficients in degrees `0, 1, 2`
  open MvPolynomial Finsupp in
  have hrep : Γ = C (Γ.coeff 0) + ∑ v, C (Γ.coeff (single v 1)) * X v +
      ∑ v, ∑ w, C (qCoeff Γ v w) * (X v * X w) := by
    have hX : ∀ v w : σ, (X v * X w : MvPolynomial σ ℂ) = monomial (single v 1 + single w 1) 1 :=
      fun v w => by simp [X]
    have hd : ∀ n m : σ →₀ ℕ, n.degree ≠ m.degree → n ≠ m := fun n m h e => h (e ▸ rfl)
    ext m
    simp only [AddMonoidAlgebra.coeff_add, coeff_sum, coeff_C_mul, coeff_C, coeff_X, hX,
      coeff_monomial, Finsupp.coe_add, Pi.add_apply]
    by_cases hm : m.degree ≤ 2
    · rcases degree_le_two_cases hm with rfl | ⟨v₀, rfl⟩ | ⟨v₀, w₀, rfl⟩
      · have h1 : ∀ v : σ, single v 1 ≠ (0 : σ →₀ ℕ) := fun v => by simp
        have h2 : ∀ v w : σ, single v 1 + single w 1 ≠ (0 : σ →₀ ℕ) :=
          fun v w => hd _ _ (by simp)
        simp [h1, h2]
      · have h2 : ∀ v w : σ, single v 1 + single w 1 ≠ single v₀ 1 :=
          fun v w => hd _ _ (by simp)
        have h0 : (0 : σ →₀ ℕ) ≠ single v₀ 1 := (single_ne_zero.mpr one_ne_zero).symm
        simp [h2, h0, Finsupp.single_left_inj]
      · have h0 : (0 : σ →₀ ℕ) ≠ single v₀ 1 + single w₀ 1 := hd _ _ (by simp)
        have h1 : ∀ v : σ, single v 1 ≠ single v₀ 1 + single w₀ 1 := fun v => hd _ _ (by simp)
        have hs : ∀ v w : σ, single v 1 + single w 1 = single v₀ 1 + single w₀ 1 ↔
            (v = v₀ ∧ w = w₀) ∨ (v = w₀ ∧ w = v₀) := fun v w => by
          rw [Finsupp.single_add_single_eq_single_add_single one_ne_zero one_ne_zero]
          simp
        simp only [h0, h1, hs, ite_false, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
        by_cases hvw : v₀ = w₀
        · subst hvw
          simp [qCoeff, ite_and, ← Finsupp.single_add]
        · -- the two orders `(v₀, w₀)` and `(w₀, v₀)` each carry half the coefficient
          have hsplit : ∀ v w : σ, (qCoeff Γ v w *
              if (v = v₀ ∧ w = w₀) ∨ (v = w₀ ∧ w = v₀) then 1 else 0) =
              (if v = v₀ then (if w = w₀ then qCoeff Γ v w else 0) else 0) +
                (if v = w₀ then (if w = v₀ then qCoeff Γ v w else 0) else 0) := by
            intro v w
            by_cases h₁ : v = v₀ <;> by_cases h₂ : w = w₀ <;> by_cases h₃ : v = w₀ <;>
              by_cases h₄ : w = v₀ <;> simp_all
          simp only [hsplit, Finset.sum_add_distrib]
          simp [Finset.sum_ite_irrel, qCoeff, hvw, Ne.symm hvw, add_comm (single w₀ 1)]
    · have hc : Γ.coeff m = 0 := by
        apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        rw [← Finsupp.degree_apply]
        omega
      have h0 : (0 : σ →₀ ℕ) ≠ m := hd _ _ (by simp; omega)
      have h1 : ∀ v : σ, single v 1 ≠ m := fun v => hd _ _ (by simp; omega)
      have h2 : ∀ v w : σ, single v 1 + single w 1 ≠ m := fun v w => hd _ _ (by simp; omega)
      simp [hc, h0, h1, h2]
  conv_lhs => rw [hrep]
  simp [mul_assoc]

/-- The vector `∑ᵢ cᵢ e_{uᵢ}` with finitely many nonzero coordinates. -/
def sparse {n : ℕ} (c : Fin n → ℂ) (u : Fin n → σ) : σ → ℂ :=
  fun v => ∑ i, if u i = v then c i else 0

theorem linear_sparse {n : ℕ} (l : σ → ℂ) (c : Fin n → ℂ) (u : Fin n → σ) :
    ∑ v, l v * sparse c u v = ∑ i, c i * l (u i) := by
  simp only [sparse, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem quadratic_sparse {n : ℕ} (q : σ → σ → ℂ) (c : Fin n → ℂ) (u : Fin n → σ) :
    ∑ v, ∑ w, q v w * sparse c u v * sparse c u w = ∑ i, ∑ j, c i * c j * q (u i) (u j) := by
  have h1 : ∀ v, ∑ w, q v w * sparse c u v * sparse c u w =
      (∑ j, c j * q v (u j)) * sparse c u v := by
    intro v
    rw [← linear_sparse (q v), Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by ring
  simp_rw [h1, mul_comm _ (sparse c u _)]
  rw [Finset.sum_congr rfl fun v _ => mul_comm (sparse c u v) _,
    linear_sparse (fun v => ∑ j, c j * q v (u j))]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end QuadRep

/-! ## Reading off coefficients at points of `H_{4,2}` -/

section Points

/-- The variable of the entry `p` of `P`. -/
abbrev vY (p : Fin 2 × Fin 2) : Var11 := Sum.inl (Sum.inl (Sum.inl p))
/-- The variable of the entry `p` of `R`. -/
abbrev vZ (p : Fin 2 × Fin 2) : Var11 := Sum.inl (Sum.inl (Sum.inr p))
/-- The variable of `ρ₁`. -/
abbrev v1 : Var11 := Sum.inl (Sum.inr 0)
/-- The variable of `ρ₂`. -/
abbrev v2 : Var11 := Sum.inl (Sum.inr 1)
/-- The variable of `ρ₀`. -/
abbrev v0 : Var11 := Sum.inr ()

/-- The eleven forms are homogeneous of degree two. -/
theorem forms11_smul (c : ℂ) (x : Space 4 2) (v : Var11) :
    forms11 v (c • x) = c ^ 2 * forms11 v x := by
  rcases v with (((⟨i, j⟩ | ⟨i, j⟩) | e) | _) <;> (try fin_cases i) <;> (try fin_cases j) <;>
    (try fin_cases e) <;>
    simp [forms11, forms10, forms8, pForm, rForm, rho1, rho2, rho0, block,
      Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Proves `(fun v => forms11 v x) = sparse c u` at an explicit point `x` by computing the eleven
forms coordinate by coordinate. -/
local macro "forms_at_point" : tactic => `(tactic| (
  funext v
  rcases v with (((⟨i, j⟩ | ⟨i, j⟩) | e) | _) <;> (try fin_cases i) <;> (try fin_cases j) <;>
    (try fin_cases e) <;>
    simp [sparse, Fin.sum_univ_succ, forms11, forms10, forms8, pForm, rForm, rho1, rho2, rho0,
      block, ofBlocks, Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single_apply] <;> norm_num))

/-! The eleven form values at the explicit points used below. -/

theorem forms11_atE0 :
    (fun v => forms11 v (ofBlocks ![1, 0, 0, 0])) = sparse ![1, 1] ![v1, v0] := by
  forms_at_point

theorem forms11_atE1 :
    (fun v => forms11 v (ofBlocks ![0, 0, 1, 0])) = sparse ![-1, 1] ![v1, v0] := by
  forms_at_point

theorem forms11_atE2 :
    (fun v => forms11 v (ofBlocks ![1, 0, 1, 0])) = sparse ![2] ![v0] := by
  forms_at_point

theorem forms11_atE3 :
    (fun v => forms11 v (ofBlocks ![0, 1, 0, 0])) = sparse ![1, -1] ![v2, v0] := by
  forms_at_point

theorem forms11_atE4 :
    (fun v => forms11 v (ofBlocks ![0, 0, 0, 1])) = sparse ![-1, -1] ![v2, v0] := by
  forms_at_point

theorem forms11_atY0 (p : Fin 2 × Fin 2) :
    (fun v => forms11 v (ofBlocks ![1, Matrix.single p.1 p.2 1, 0, 0])) =
      sparse ![1, 1, 1] ![vY p, v1, v0] := by
  fin_cases p <;> forms_at_point

theorem forms11_atY1 (p : Fin 2 × Fin 2) :
    (fun v => forms11 v (ofBlocks ![1, -Matrix.single p.1 p.2 1, 0, 0])) =
      sparse ![-1, 1, 1] ![vY p, v1, v0] := by
  fin_cases p <;> forms_at_point

theorem forms11_atY2 (p : Fin 2 × Fin 2) :
    (fun v => forms11 v (ofBlocks ![0, 0, 1, (Matrix.single p.1 p.2 1).adjugate])) =
      sparse ![-1, -1, 1] ![vY p, v1, v0] := by
  fin_cases p <;> forms_at_point

theorem forms11_atY3 (p : Fin 2 × Fin 2) :
    (fun v => forms11 v (ofBlocks ![0, 0, 1, -(Matrix.single p.1 p.2 1).adjugate])) =
      sparse ![1, -1, 1] ![vY p, v1, v0] := by
  fin_cases p <;> forms_at_point

theorem forms11_atY4 (p : Fin 2 × Fin 2) :
    (fun v => forms11 v (ofBlocks ![Matrix.single p.1 p.2 1, 1, 0, 0])) =
      sparse ![1, 1, -1] ![vY p, v2, v0] := by
  fin_cases p <;> forms_at_point

theorem forms11_atY5 (p : Fin 2 × Fin 2) :
    (fun v => forms11 v (ofBlocks ![-Matrix.single p.1 p.2 1, 1, 0, 0])) =
      sparse ![-1, 1, -1] ![vY p, v2, v0] := by
  fin_cases p <;> forms_at_point

theorem forms11_atZ0 (p : Fin 2 × Fin 2) :
    (fun v => forms11 v (ofBlocks ![1, 0, 0, -(Matrix.single p.1 p.2 1).adjugate])) =
      sparse ![1, 1, 1] ![vZ p, v1, v0] := by
  fin_cases p <;> forms_at_point

theorem forms11_atZ1 (p : Fin 2 × Fin 2) :
    (fun v => forms11 v (ofBlocks ![1, 0, 0, (Matrix.single p.1 p.2 1).adjugate])) =
      sparse ![-1, 1, 1] ![vZ p, v1, v0] := by
  fin_cases p <;> forms_at_point

theorem forms11_atZ2 (p : Fin 2 × Fin 2) :
    (fun v => forms11 v (ofBlocks ![0, -Matrix.single p.1 p.2 1, 1, 0])) =
      sparse ![-1, -1, 1] ![vZ p, v1, v0] := by
  fin_cases p <;> forms_at_point

theorem forms11_atZ3 (p : Fin 2 × Fin 2) :
    (fun v => forms11 v (ofBlocks ![0, Matrix.single p.1 p.2 1, 1, 0])) =
      sparse ![1, -1, 1] ![vZ p, v1, v0] := by
  fin_cases p <;> forms_at_point

theorem forms11_atZ4 (p : Fin 2 × Fin 2) :
    (fun v => forms11 v (ofBlocks ![0, 1, Matrix.single p.1 p.2 1, 0])) =
      sparse ![1, 1, -1] ![vZ p, v2, v0] := by
  fin_cases p <;> forms_at_point

theorem forms11_atZ5 (p : Fin 2 × Fin 2) :
    (fun v => forms11 v (ofBlocks ![0, 1, -Matrix.single p.1 p.2 1, 0])) =
      sparse ![-1, 1, -1] ![vZ p, v2, v0] := by
  fin_cases p <;> forms_at_point

-- sixteen pairs of matrix units, eleven coordinates each
set_option maxHeartbeats 800000 in
theorem forms11_atYY (p p' : Fin 2 × Fin 2) (x : Space 4 2)
    (hx : x = ofBlocks ![1,
      Matrix.single p.1 p.2 (1 : ℂ) + Matrix.single p'.1 p'.2 (1 : ℂ), 0, 0]) :
    (fun v => forms11 v x) = sparse ![1, 1, rho1 x, rho2 x, rho0 x] ![vY p, vY p', v1, v2, v0] := by
  subst hx
  fin_cases p <;> fin_cases p' <;> forms_at_point

-- sixteen pairs of matrix units, eleven coordinates each
set_option maxHeartbeats 800000 in
theorem forms11_atYZ (p p' : Fin 2 × Fin 2) (x : Space 4 2)
    (hx : x = ofBlocks ![1,
      Matrix.single p.1 p.2 (1 : ℂ), 0, -(Matrix.single p'.1 p'.2 (1 : ℂ)).adjugate]) :
    (fun v => forms11 v x) = sparse ![1, 1, rho1 x, rho2 x, rho0 x] ![vY p, vZ p', v1, v2, v0] := by
  subst hx
  fin_cases p <;> fin_cases p' <;> forms_at_point

-- sixteen pairs of matrix units, eleven coordinates each
set_option maxHeartbeats 800000 in
theorem forms11_atZZ (p p' : Fin 2 × Fin 2) (x : Space 4 2)
    (hx : x = ofBlocks ![1, 0, 0,
      -(Matrix.single p.1 p.2 (1 : ℂ) + Matrix.single p'.1 p'.2 (1 : ℂ)).adjugate]) :
    (fun v => forms11 v x) = sparse ![1, 1, rho1 x, rho2 x, rho0 x] ![vZ p, vZ p', v1, v2, v0] := by
  subst hx
  fin_cases p <;> fin_cases p' <;> forms_at_point

/-- The coefficients of a linear and a quadratic form in eleven variables that vanish after the
eleven forms of the square are substituted: the linear coefficients vanish, and so do all
quadratic ones once the coefficient of `η₁η₂` is zero. -/
theorem coeffs_eq_zero (l : Var11 → ℂ) (q : Var11 → Var11 → ℂ) (hs : ∀ v w, q v w = q w v)
    (h12 : q v1 v2 = 0) (hL : ∀ x : Space 4 2, ∑ v, l v * forms11 v x = 0)
    (hQ : ∀ x : Space 4 2, ∑ v, ∑ w, q v w * forms11 v x * forms11 w x = 0) :
    (∀ v, l v = 0) ∧ ∀ v w, q v w = 0 := by
  -- the two forms at a point whose eleven form values are `∑ᵢ cᵢ e_{uᵢ}`
  have pt : ∀ (x : Space 4 2) {n : ℕ} (c : Fin n → ℂ) (u : Fin n → Var11),
      (fun v => forms11 v x) = sparse c u →
        (∑ i, c i * l (u i) = 0) ∧ ∑ i, ∑ j, c i * c j * q (u i) (u j) = 0 := by
    intro x n c u hx
    have hv : ∀ v, forms11 v x = sparse c u v := fun v => congrFun hx v
    have h1 := hL x
    have h2 := hQ x
    simp only [hv] at h1 h2
    rw [linear_sparse] at h1
    rw [quadratic_sparse] at h2
    exact ⟨h1, h2⟩
  have sym0 : ∀ a b, q a b + q b a = 0 → q a b = 0 := fun a b h => by
    rw [hs b a] at h
    linear_combination h / 2
  -- the three determinant variables: points with blocks `0` and `I`
  obtain ⟨L1, Q1⟩ := pt _ _ _ forms11_atE0
  obtain ⟨L2, Q2⟩ := pt _ _ _ forms11_atE1
  obtain ⟨L3, Q3⟩ := pt _ _ _ forms11_atE2
  obtain ⟨L4, Q4⟩ := pt _ _ _ forms11_atE3
  obtain ⟨-, Q5⟩ := pt _ _ _ forms11_atE4
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    at L1 L2 L3 L4 Q1 Q2 Q3 Q4 Q5
  have l0 : l v0 = 0 := by linear_combination L3 / 2
  have l1 : l v1 = 0 := by linear_combination L1 - l0
  have l2 : l v2 = 0 := by linear_combination L4 + l0
  have q00 : q v0 v0 = 0 := by linear_combination Q3 / 4
  have q11 : q v1 v1 = 0 := by linear_combination (Q1 + Q2) / 2 - q00
  have q22 : q v2 v2 = 0 := by linear_combination (Q4 + Q5) / 2 - q00
  have q10 : q v1 v0 = 0 := sym0 _ _ (by linear_combination (Q1 - Q2) / 2)
  have q20 : q v2 v0 = 0 := sym0 _ _ (by linear_combination (Q5 - Q4) / 2)
  have q01 : q v0 v1 = 0 := by rw [hs]; exact q10
  have q02 : q v0 v2 = 0 := by rw [hs]; exact q20
  have q21 : q v2 v1 = 0 := by rw [hs]; exact h12
  -- each entry of `P`, then of `R`, against the determinant variables: one block a matrix unit
  have stageY : ∀ p, l (vY p) = 0 ∧ q (vY p) (vY p) = 0 ∧ q (vY p) v1 = 0 ∧
      q (vY p) v2 = 0 ∧ q (vY p) v0 = 0 := by
    intro p
    obtain ⟨A0, B0⟩ := pt _ _ _ (forms11_atY0 p)
    obtain ⟨-, B1⟩ := pt _ _ _ (forms11_atY1 p)
    obtain ⟨-, B2⟩ := pt _ _ _ (forms11_atY2 p)
    obtain ⟨-, B3⟩ := pt _ _ _ (forms11_atY3 p)
    obtain ⟨-, B4⟩ := pt _ _ _ (forms11_atY4 p)
    obtain ⟨-, B5⟩ := pt _ _ _ (forms11_atY5 p)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      q00, q11, q22, q10, q20, q01, q02, mul_zero, add_zero] at A0 B0 B1 B2 B3 B4 B5
    have s0 : q (vY p) v0 = 0 := sym0 _ _ (by linear_combination (B0 - B1 - B2 + B3) / 4)
    have s1 : q (vY p) v1 = 0 := sym0 _ _ (by linear_combination (B0 - B1 + B2 - B3) / 4)
    have s2 : q (vY p) v2 = 0 :=
      sym0 _ _ (by linear_combination (B4 - B5) / 2 + (B0 - B1 - B2 + B3) / 4)
    refine ⟨by linear_combination A0 - l1 - l0, by linear_combination (B0 + B1) / 2, s1, s2, s0⟩
  have stageZ : ∀ p, l (vZ p) = 0 ∧ q (vZ p) (vZ p) = 0 ∧ q (vZ p) v1 = 0 ∧
      q (vZ p) v2 = 0 ∧ q (vZ p) v0 = 0 := by
    intro p
    obtain ⟨A0, B0⟩ := pt _ _ _ (forms11_atZ0 p)
    obtain ⟨-, B1⟩ := pt _ _ _ (forms11_atZ1 p)
    obtain ⟨-, B2⟩ := pt _ _ _ (forms11_atZ2 p)
    obtain ⟨-, B3⟩ := pt _ _ _ (forms11_atZ3 p)
    obtain ⟨-, B4⟩ := pt _ _ _ (forms11_atZ4 p)
    obtain ⟨-, B5⟩ := pt _ _ _ (forms11_atZ5 p)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      q00, q11, q22, q10, q20, q01, q02, mul_zero, add_zero] at A0 B0 B1 B2 B3 B4 B5
    have s0 : q (vZ p) v0 = 0 := sym0 _ _ (by linear_combination (B0 - B1 - B2 + B3) / 4)
    have s1 : q (vZ p) v1 = 0 := sym0 _ _ (by linear_combination (B0 - B1 + B2 - B3) / 4)
    have s2 : q (vZ p) v2 = 0 :=
      sym0 _ _ (by linear_combination (B4 - B5) / 2 + (B0 - B1 - B2 + B3) / 4)
    refine ⟨by linear_combination A0 - l1 - l0, by linear_combination (B0 + B1) / 2, s1, s2, s0⟩
  -- pairs of entries of `P` and `R`: one block a sum of matrix units
  have pairYY : ∀ p p', q (vY p) (vY p') = 0 := by
    intro p p'
    obtain ⟨-, Q⟩ := pt _ _ _ (forms11_atYY p p' _ rfl)
    obtain ⟨-, a1, a2, a3, a4⟩ := stageY p
    obtain ⟨-, b1, b2, b3, b4⟩ := stageY p'
    have a2' : q v1 (vY p) = 0 := by rw [hs]; exact a2
    have a3' : q v2 (vY p) = 0 := by rw [hs]; exact a3
    have a4' : q v0 (vY p) = 0 := by rw [hs]; exact a4
    have b2' : q v1 (vY p') = 0 := by rw [hs]; exact b2
    have b3' : q v2 (vY p') = 0 := by rw [hs]; exact b3
    have b4' : q v0 (vY p') = 0 := by rw [hs]; exact b4
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      a1, a2, a3, a4, a2', a3', a4', b1, b2, b3, b4, b2', b3', b4',
      q00, q11, q22, q10, q20, q01, q02, h12, q21, mul_zero, add_zero, zero_add] at Q
    exact sym0 _ _ (by linear_combination Q)
  have pairYZ : ∀ p p', q (vY p) (vZ p') = 0 := by
    intro p p'
    obtain ⟨-, Q⟩ := pt _ _ _ (forms11_atYZ p p' _ rfl)
    obtain ⟨-, a1, a2, a3, a4⟩ := stageY p
    obtain ⟨-, b1, b2, b3, b4⟩ := stageZ p'
    have a2' : q v1 (vY p) = 0 := by rw [hs]; exact a2
    have a3' : q v2 (vY p) = 0 := by rw [hs]; exact a3
    have a4' : q v0 (vY p) = 0 := by rw [hs]; exact a4
    have b2' : q v1 (vZ p') = 0 := by rw [hs]; exact b2
    have b3' : q v2 (vZ p') = 0 := by rw [hs]; exact b3
    have b4' : q v0 (vZ p') = 0 := by rw [hs]; exact b4
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      a1, a2, a3, a4, a2', a3', a4', b1, b2, b3, b4, b2', b3', b4',
      q00, q11, q22, q10, q20, q01, q02, h12, q21, mul_zero, add_zero, zero_add] at Q
    exact sym0 _ _ (by linear_combination Q)
  have pairZZ : ∀ p p', q (vZ p) (vZ p') = 0 := by
    intro p p'
    obtain ⟨-, Q⟩ := pt _ _ _ (forms11_atZZ p p' _ rfl)
    obtain ⟨-, a1, a2, a3, a4⟩ := stageZ p
    obtain ⟨-, b1, b2, b3, b4⟩ := stageZ p'
    have a2' : q v1 (vZ p) = 0 := by rw [hs]; exact a2
    have a3' : q v2 (vZ p) = 0 := by rw [hs]; exact a3
    have a4' : q v0 (vZ p) = 0 := by rw [hs]; exact a4
    have b2' : q v1 (vZ p') = 0 := by rw [hs]; exact b2
    have b3' : q v2 (vZ p') = 0 := by rw [hs]; exact b3
    have b4' : q v0 (vZ p') = 0 := by rw [hs]; exact b4
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      a1, a2, a3, a4, a2', a3', a4', b1, b2, b3, b4, b2', b3', b4',
      q00, q11, q22, q10, q20, q01, q02, h12, q21, mul_zero, add_zero, zero_add] at Q
    exact sym0 _ _ (by linear_combination Q)
  refine ⟨fun v => ?_, fun v w => ?_⟩
  · rcases v with (((p | p) | e) | _)
    · exact (stageY p).1
    · exact (stageZ p).1
    · fin_cases e
      · exact l1
      · exact l2
    · exact l0
  · rcases v with (((p | p) | e) | _) <;> rcases w with (((p' | p') | e') | _) <;>
      (try fin_cases e) <;> (try fin_cases e') <;>
      first
        | exact pairYY _ _ | exact pairYZ _ _ | exact pairZZ _ _
        | (rw [hs]; exact pairYZ _ _)
        | exact (stageY _).2.2.1 | exact (stageY _).2.2.2.1 | exact (stageY _).2.2.2.2
        | exact (stageZ _).2.2.1 | exact (stageZ _).2.2.2.1 | exact (stageZ _).2.2.2.2
        | (rw [hs]; exact (stageY _).2.2.1) | (rw [hs]; exact (stageY _).2.2.2.1)
        | (rw [hs]; exact (stageY _).2.2.2.2)
        | (rw [hs]; exact (stageZ _).2.2.1) | (rw [hs]; exact (stageZ _).2.2.2.1)
        | (rw [hs]; exact (stageZ _).2.2.2.2)
        | exact q00 | exact q11 | exact q22 | exact q10 | exact q01 | exact q20 | exact q02
        | exact h12 | exact q21

end Points

/-- `thm:relation`: a polynomial `Γ` of total degree at most two in eleven variables
that vanishes on all of `H_{4,2}` when the entries of `P` and `R` and `ρ₁, ρ₂, ρ₀` are substituted
is a constant multiple of `Γ₀ = det y − det z − η₁η₂`. -/
theorem eq_smul_Gamma0_of_eval_forms11 (Γ : MvPolynomial Var11 ℂ) (hdeg : Γ.totalDegree ≤ 2)
    (h : ∀ x : Space 4 2, MvPolynomial.eval (fun v => forms11 v x) Γ = 0) :
    ∃ c : ℂ, Γ = c • Gamma0 := by
  -- subtract the multiple of `Γ₀` that removes the coefficient of `η₁η₂`
  set c : ℂ := -2 * qCoeff Γ v1 v2 with hc
  refine ⟨c, ?_⟩
  set H := Γ - c • Gamma0 with hH
  have hG0 : Gamma0.totalDegree ≤ 2 := by
    refine MvPolynomial.IsHomogeneous.totalDegree_le ?_
    simp only [Gamma0]
    refine (((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
      ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _))).sub
      (((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
      ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _))) |>.sub
      ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _))
  have hdegH : H.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le hdeg ((MvPolynomial.totalDegree_smul_le _ _).trans hG0))
  have hzH : ∀ x : Space 4 2, MvPolynomial.eval (fun v => forms11 v x) H = 0 := fun x => by
    rw [hH, map_sub, MvPolynomial.smul_eval, h x, eval_Gamma0_forms11, mul_zero, sub_zero]
  -- the coefficient of `η₁η₂` in `Γ₀` is `−1`
  have hcoeff : Gamma0.coeff (Finsupp.single v1 1 + Finsupp.single v2 1) = -1 := by
    have hX : ∀ a b : Var11, (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial Var11 ℂ) =
        MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 :=
      fun a b => by simp [MvPolynomial.X]
    have hne : ∀ a b : Var11, a ≠ v1 → a ≠ v2 →
        Finsupp.single a 1 + Finsupp.single b 1 ≠ Finsupp.single v1 1 + Finsupp.single v2 1 := by
      intro a b ha hb e
      rw [Finsupp.single_add_single_eq_single_add_single (M := ℕ) one_ne_zero one_ne_zero] at e
      rcases e with ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, -⟩
      · exact ha e
      · exact hb e
      · omega
    simp only [Gamma0, MvPolynomial.coeff_sub, hX, MvPolynomial.coeff_monomial]
    rw [ite_eq_right (hne _ _ (by simp) (by simp)), ite_eq_right (hne _ _ (by simp) (by simp)),
      ite_eq_right (hne _ _ (by simp) (by simp)), ite_eq_right (hne _ _ (by simp) (by simp))]
    simp
  have h12 : qCoeff H v1 v2 = 0 := by
    have hne : (v1 : Var11) ≠ v2 := by simp
    simp only [qCoeff, ite_eq_right hne, hH, MvPolynomial.coeff_sub, MvPolynomial.coeff_smul,
      hcoeff, smul_eq_mul, hc]
    ring
  have rep := eval_eq_quadRep H hdegH
  -- the constant term: all forms vanish at `0`
  have hF0 : ∀ v, forms11 v (0 : Space 4 2) = 0 := fun v => by
    simpa using forms11_smul 0 0 v
  have h0 : H.coeff 0 = 0 := by
    have := hzH 0
    rw [rep] at this
    simpa [hF0] using this
  -- the substitutions at `x` and at `i x` separate the linear and the quadratic part
  have hLQ : ∀ x : Space 4 2,
      (∑ v, H.coeff (Finsupp.single v 1) * forms11 v x = 0) ∧
        ∑ v, ∑ w, qCoeff H v w * forms11 v x * forms11 w x = 0 := by
    intro x
    have e1 := hzH x
    have e2 := hzH (Complex.I • x)
    rw [rep, h0] at e1 e2
    simp only [forms11_smul, Complex.I_sq] at e2
    have hl : ∑ v, H.coeff (Finsupp.single v 1) * (-1 * forms11 v x) =
        -∑ v, H.coeff (Finsupp.single v 1) * forms11 v x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hq : ∑ v, ∑ w, qCoeff H v w * (-1 * forms11 v x) * (-1 * forms11 w x) =
        ∑ v, ∑ w, qCoeff H v w * forms11 v x * forms11 w x :=
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
    rw [hl, hq] at e2
    exact ⟨by linear_combination (e1 - e2) / 2, by linear_combination (e1 + e2) / 2⟩
  obtain ⟨hl, hq⟩ := coeffs_eq_zero (fun v => H.coeff (Finsupp.single v 1)) (qCoeff H)
    (qCoeff_symm H) h12 (fun x => (hLQ x).1) (fun x => (hLQ x).2)
  -- so `H` vanishes everywhere, hence is zero
  have hH0 : H = 0 := MvPolynomial.funext fun a => by
    rw [rep, h0]
    simp [hl, hq]
  exact sub_eq_zero.mp hH0

end QuantumLoops.Square
