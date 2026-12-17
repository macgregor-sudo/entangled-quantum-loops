/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Uniqueness.Coefficients
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The cubic determined by the triangle's route differences. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Challenge.EntangledLoops QuantumLoops.Measure QuantumLoops.Triangle
open scoped BigOperators Matrix
open MvPolynomial

namespace QuantumLoops.Uniqueness

abbrev Poly := MvPolynomial Index ℂ

/-- The coordinate polynomial for one signed route difference. The sign is opposite
to the paper's Ω, which leaves its span unchanged. -/
def qPolynomial (p : Index) : Poly :=
  ∑ a, ∑ b, C (qPolar (e a) (e b) p) * X a * X b

theorem eval_qPolynomial (p : Index) (x : Space 3 3) :
    eval x (qPolynomial p) = qMap x p := by
  rw [← qPolar_self, qPolar_eq_sum]
  simp only [qPolynomial, map_sum, map_mul, eval_C, eval_X, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul, e]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem pderiv_X_indicator (i a : Index) :
    pderiv i (X a : Poly) = C (if a = i then 1 else 0) := by
  by_cases h : a = i <;> simp [h]

private theorem sum_select (a b : Index) (f : Index → Index → ℂ) :
    (∑ i, ∑ j, if i = a ∧ j = b then f i j else 0) = f a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  · intro i _ hi
    simp [hi]
  · simp

private theorem eval_pderiv_qPolynomial (p j k : Index) :
    eval (e k) (pderiv j (qPolynomial p)) = twoPolar (e j) (e k) p := by
  let f (a b : Index) := qPolar (e a) (e b) p
  have hterm (a b : Index) :
      eval (e k) (pderiv j (C (f a b) * X a * X b)) =
        (if a = j ∧ b = k then f a b else 0) +
        (if a = k ∧ b = j then f a b else 0) := by
    rw [mul_assoc, pderiv_C_mul, pderiv_mul]
    simp only [pderiv_X_indicator, map_mul, map_add, eval_C, eval_X, e_apply]
    simp only [ite_and]
    split_ifs <;> simp_all [mul_add]
  rw [qPolynomial]
  simp only [map_sum]
  change (∑ a, ∑ b, eval (e k) (pderiv j (C (f a b) * X a * X b))) = _
  simp only [hterm, Finset.sum_add_distrib, sum_select, twoPolar, PiLp.smul_apply, smul_eq_mul,
    two_mul]
  rw [show f k j = f j k from congrArg (fun X : Space 3 3 => X p) (qPolar_comm _ _)]

private theorem mixed_partials (K : Poly) (c : Index → Index → ℂ)
    (hc : ∀ i, pderiv i K = ∑ p, C (c i p) * qPolynomial p) :
    ∀ i j k, contraction c i j k = contraction c j i k := by
  intro i j k
  have h := congrArg (eval (e k)) (pderiv_comm j i K)
  rw [hc i, hc j] at h
  simpa only [contraction, map_sum, pderiv_C_mul, map_mul, eval_C,
    eval_pderiv_qPolynomial] using h

/-- The coordinate matrices of indeterminates in the three links. -/
def vars (l : Fin 3) : Matrix (Fin 3) (Fin 3) Poly := fun i j => X (l,i,j)

/-- The polynomial `det X + det Y + det Z - tr(XYZ)`. -/
def ncubicPolynomial : Poly :=
  (vars 0).det + (vars 1).det + (vars 2).det - (vars 0 * vars 1 * vars 2).trace

theorem eval_ncubicPolynomial (x : Space 3 3) : eval x ncubicPolynomial = Ncubic x := by
  simp [ncubicPolynomial, vars, Ncubic, Matrix.det_fin_three, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, block, Fin.sum_univ_three]

theorem isHomogeneous_ncubicPolynomial : ncubicPolynomial.IsHomogeneous 3 := by
  have hX (i : Index) := isHomogeneous_X ℂ i
  have h3 (i j k : Index) : (X i * X j * X k : Poly).IsHomogeneous 3 :=
    ((hX i).mul (hX j)).mul (hX k)
  simp only [ncubicPolynomial, vars, Matrix.det_fin_three, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_three, add_mul]
  repeat' first | apply IsHomogeneous.add | apply IsHomogeneous.sub
  all_goals exact h3 _ _ _

private theorem hasDerivAt_eval (P : Poly) (x y : Space 3 3) :
    HasDerivAt (fun t : ℂ => eval (x + t • y) P)
      (∑ i, y i * eval x (pderiv i P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa [pderiv_C] using (hasDerivAt_const (0 : ℂ) a)
  | add P Q hP hQ =>
    convert hP.add hQ using 1
    · funext t
      exact map_add (eval (x + t • y : Space 3 3)) P Q
    · simp only [map_add, mul_add, Finset.sum_add_distrib]
  | mul_X P j hP =>
    have hd := hP.mul ((hasDerivAt_const (0 : ℂ) (x j)).add
      ((hasDerivAt_id (0 : ℂ)).mul_const (y j)))
    convert hd using 1
    · funext t
      simp
    · have hs : (∑ i, y i * (eval x P * (if j = i then 1 else 0))) = eval x P * y j := by
        rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro i _ hi
          simp [Ne.symm hi]
        · simp
      simp only [pderiv_mul, pderiv_X_indicator, map_add, map_mul, eval_X, eval_C,
        mul_add, Finset.sum_add_distrib, Pi.add_apply, id_eq, zero_mul,
        zero_add, one_mul, zero_smul, add_zero, Finset.sum_mul]
      rw [hs]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The normalized determinant supplies a nonzero witness for the hypothesis of
`cubic_unique`. -/
theorem pderiv_ncubicPolynomial (i : Index) :
    pderiv i ncubicPolynomial = qPolynomial (transposeIndex i) := by
  apply MvPolynomial.funext
  intro x
  let y : Space 3 3 := WithLp.toLp 2 x
  change eval y (pderiv i ncubicPolynomial) = eval y (qPolynomial (transposeIndex i))
  have h := hasDerivAt_eval ncubicPolynomial y (e i)
  simp only [eval_ncubicPolynomial, e_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h
  rw [eval_qPolynomial]
  obtain ⟨l,r,c⟩ := i
  change eval y (pderiv (l,r,c) ncubicPolynomial) = qMap y (l,c,r)
  rw [← bPair_single]
  exact h.unique (hasDerivAt_Ncubic y (e (l,r,c)))

private theorem euler_N (x : Space 3 3) :
    (∑ i, x i * qMap x (transposeIndex i)) = 3 * Ncubic x := by
  have hp : (∑ i, x i * qMap x (transposeIndex i)) = bPair (qMap x) x := by
    simp only [bPair, Matrix.trace, Matrix.diag, Matrix.mul_apply, transposeIndex, block,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun l _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _)))
  rw [hp]
  have h := Ncubic_add x x
  rw [← two_smul ℂ x, Ncubic_smul] at h
  linear_combination -h / 2

private theorem eval_scale_cubic (K : Poly) (hK : K.IsHomogeneous 3) (c : Index → Index → ℂ)
    (hc : ∀ i, pderiv i K = ∑ p, C (c i p) * qPolynomial p) (x : Space 3 3) :
    eval x K = c (0,0,0) (0,0,0) * Ncubic x := by
  have hp : ∀ i, eval x (pderiv i K) = c (0,0,0) (0,0,0) * qMap x (transposeIndex i) := by
    intro i
    rw [hc i, map_sum, Finset.sum_eq_single (transposeIndex i)]
    · rw [map_mul, eval_C, eval_qPolynomial, coefficients_scalar c (mixed_partials K c hc)]
      simp only [ite_true]
    · intro p _ hp
      rw [map_mul, eval_C, coefficients_scalar c (mixed_partials K c hc)]
      simp [hp]
    · simp
  have h := congrArg (eval x) hK.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, hp, nsmul_eq_mul] at h
  have hsum : (∑ i, x i * (c (0,0,0) (0,0,0) * qMap x (transposeIndex i))) =
      c (0,0,0) (0,0,0) * ∑ i, x i * qMap x (transposeIndex i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum, euler_N, show eval x (↑(3 : ℕ) : Poly) = 3 by norm_num] at h
  linear_combination -h / 3

/-- Proposition `prop:A3:cubic`. A homogeneous cubic whose first partial derivatives are
constant linear combinations of the entries of the route differences is its value at the
block unit times the normalized triangle determinant. -/
theorem cubic_unique (K : Poly) (hK : K.IsHomogeneous 3)
    (hgrad : ∀ i, ∃ c : Index → ℂ, pderiv i K = ∑ p, C (c p) * qPolynomial p) :
    K = C (eval one K) * ncubicPolynomial := by
  choose c hc using hgrad
  have h := eval_scale_cubic K hK c hc
  have hunit : eval one K = c (0,0,0) (0,0,0) := by simpa [Ncubic_one] using h one
  apply MvPolynomial.funext
  intro x
  let y : Space 3 3 := WithLp.toLp 2 x
  change eval y K = eval y (C (eval one K) * ncubicPolynomial)
  rw [map_mul, eval_C, eval_ncubicPolynomial, hunit, h y]

end QuantumLoops.Uniqueness
