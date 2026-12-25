/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Count.TriangleKForms
public import QuantumLoops.Core.Forms

/-!
# Homogeneous polynomials and symmetric tensors

The representing-vector description in Section 2 of the paper says that every homogeneous
polynomial `f` of degree `k` in the matrix entries of `x ∈ H` is `f(x) = ⟪v, x^{⊗k}⟫` for a unique
`v ∈ Symᵏ H` (`existsUnique_symSub_eval`); that `v ↦ f` is conjugate linear is the
conjugate linearity of the inner product in its first slot. Existence
expands `f` into monomials, each a product of coordinates, and uses that products of forms are forms
(`QuantumLoops.Count.TriangleK.IsForm`); uniqueness is `QuantumLoops.Core.eq_of_inner_tpow`, since
the tensor powers span `Symᵏ H`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops QuantumLoops.Count.TriangleK

namespace QuantumLoops.Loops

variable {m d : ℕ}

/-- The correspondence in Section 2 of the paper: a homogeneous polynomial `f` of degree `k` in the
matrix entries of `x ∈ H` is `x ↦ ⟪v, x^{⊗k}⟫` for a unique `v ∈ Symᵏ H`. -/
theorem existsUnique_symSub_eval {k : ℕ} (f : MvPolynomial (Idx m d) ℂ) (hf : f.IsHomogeneous k) :
    ∃! v : Copies m d k, v ∈ symSub m d k ∧
      ∀ x : Space m d, ⟪v, tpow k x⟫_ℂ = MvPolynomial.eval (fun p => x p) f := by
  -- A power of a coordinate is a form of the same degree.
  have hpow : ∀ (p : Idx m d) (n : ℕ), IsForm n (fun x : Space m d => x p ^ n) := by
    intro p n
    have h := IsForm.prod (Finset.range n) (fun _ => 1) (fun _ (x : Space m d) => x p)
      fun _ _ => isForm_coord p
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      Finset.prod_const] at h
    exact h
  -- Each monomial of `f` has degree `k`, so `f` is a form of degree `k`.
  have hform : IsForm k (fun x : Space m d => MvPolynomial.eval (fun p => x p) f) := by
    simp only [MvPolynomial.eval_eq]
    refine IsForm.sum _ _ fun s hs => ?_
    have hprod := IsForm.prod s.support (fun i => s i) (fun i (x : Space m d) => x i ^ s i)
      fun i _ => hpow i (s i)
    rw [← hf.degree_eq_sum_deg_support hs] at hprod
    exact hprod.smul _
  obtain ⟨v, hv, hvf⟩ := hform.exists_symSub
  refine ⟨v, ⟨hv, hvf⟩, fun v' hv' => ?_⟩
  -- Uniqueness: the tensor powers span `Symᵏ H`.
  exact QuantumLoops.Core.eq_of_inner_tpow hv'.1 hv fun x => by rw [hv'.2 x, hvf x]

end QuantumLoops.Loops
