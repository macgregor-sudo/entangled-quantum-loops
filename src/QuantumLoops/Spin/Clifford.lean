/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Spin.OctMatrix
public import QuantumLoops.Spin.SpinorBridge

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix
open Matrix

namespace QuantumLoops.Spin

abbrev NormalVec := NormalIndex → ℂ
abbrev SpinMatrix := Matrix SpinIndex SpinIndex ℂ

def normal0 : NormalIndex := Sum.inl ()
def normal1 : NormalIndex := Sum.inr (Sum.inl ())
def normalOct (n : NormalVec) : OctVec := fun j => n (Sum.inr (Sum.inr j))

/-- Change the sign of the last nine normal coordinates. -/
def normalFlip (n : NormalVec) : NormalVec := Sum.elim (n ∘ Sum.inl) (-(n ∘ Sum.inr))

theorem normalFlip_flip (n : NormalVec) : normalFlip (normalFlip n) = n := by
  funext j
  cases j <;> simp [normalFlip]

theorem normalFlip_add (n k : NormalVec) :
    normalFlip (n + k) = normalFlip n + normalFlip k := by
  funext j
  cases j <;> simp [normalFlip, add_comm]

theorem normalFlip_dot (n k : NormalVec) : normalFlip n ⬝ᵥ k = n ⬝ᵥ normalFlip k := by
  simp only [normalFlip, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, Pi.neg_apply, neg_mul, mul_neg]

theorem normal_dot (n k : NormalVec) :
    n ⬝ᵥ k = n normal0 * k normal0 + n normal1 * k normal1 +
      normalOct n ⬝ᵥ normalOct k := by
  simp [dotProduct, Fintype.sum_sum_type, normal0, normal1, normalOct, add_assoc]

private theorem octCoefficient_add (h k : OctVec) :
    octCoefficient (h + k) = octCoefficient h + octCoefficient k := by
  ext i j
  simp [octCoefficient, dotProduct_add]

private theorem octCoefficient_neg (h : OctVec) :
    octCoefficient (-h) = -octCoefficient h := by
  ext i j
  simp [octCoefficient, dotProduct_neg]

/-- The symmetric matrix representing contraction of the ten quadratic forms with a normal. -/
def spinMatrix (n : NormalVec) : SpinMatrix :=
  fromBlocks
    ((n normal0 + Complex.I * n normal1) • (1 : Matrix (Fin 8) (Fin 8) ℂ))
    (Complex.I • octCoefficient (normalOct n))
    (Complex.I • (octCoefficient (normalOct n))ᵀ)
    ((n normal0 - Complex.I * n normal1) • (1 : Matrix (Fin 8) (Fin 8) ℂ))

theorem spinMatrix_transpose (n : NormalVec) : (spinMatrix n)ᵀ = spinMatrix n := by
  simp [spinMatrix, fromBlocks_transpose, transpose_smul]

theorem spinMatrix_add (n k : NormalVec) : spinMatrix (n + k) = spinMatrix n + spinMatrix k := by
  rw [spinMatrix, spinMatrix, spinMatrix, fromBlocks_add]
  apply fromBlocks_inj.mpr
  have ho : normalOct (n + k) = normalOct n + normalOct k := rfl
  simp only [Pi.add_apply, ← add_smul, ho, octCoefficient_add,
    smul_add, transpose_add]
  constructor
  · congr 1
    ring
  constructor
  · trivial
  constructor
  · trivial
  · congr 1
    ring

theorem spinMatrix_mul_flip (n : NormalVec) :
    spinMatrix n * spinMatrix (normalFlip n) = (n ⬝ᵥ n) • (1 : SpinMatrix) := by
  rw [spinMatrix, spinMatrix, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
  have h0 : normalFlip n normal0 = n normal0 := rfl
  have h1 : normalFlip n normal1 = -n normal1 := rfl
  have ho : normalOct (normalFlip n) = -normalOct n := rfl
  simp only [h0, h1, ho, octCoefficient_neg, transpose_neg, smul_mul_smul_comm,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, smul_neg,
    octCoefficient_mul_transpose, octCoefficient_transpose_mul, smul_smul, smul_zero]
  apply fromBlocks_inj.mpr
  rw [normal_dot]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← neg_smul, ← add_smul]
    congr 1
    linear_combination (-(n normal1) ^ 2 - normalOct n ⬝ᵥ normalOct n) * Complex.I_sq
  · rw [← neg_smul, ← add_smul]
    rw [show -((n normal0 + Complex.I * n normal1) * Complex.I) +
      Complex.I * (n normal0 - Complex.I * -n normal1) = 0 by ring, zero_smul]
  · rw [← neg_smul, ← add_smul]
    rw [show Complex.I * (n normal0 + Complex.I * -n normal1) +
      -((n normal0 - Complex.I * n normal1) * Complex.I) = 0 by ring, zero_smul]
  · rw [← neg_smul, ← add_smul]
    congr 1
    linear_combination (-(n normal1) ^ 2 - normalOct n ⬝ᵥ normalOct n) * Complex.I_sq

theorem spinMatrix_conjTranspose {n : NormalVec} (hn : ∀ j, conj (n j) = n j) :
    (spinMatrix n)ᴴ = spinMatrix (normalFlip n) := by
  have ho : ∀ i j, conj (octCoefficient (normalOct n) i j) =
      octCoefficient (normalOct n) i j := octCoefficient_real (fun j => hn _)
  have hf : normalOct (Sum.elim (n ∘ Sum.inl) (-(n ∘ Sum.inr))) = -normalOct n := rfl
  ext (i | i) (j | j) <;>
    simp only [spinMatrix, conjTranspose_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply,
      transpose_apply, smul_eq_mul, normalFlip, normal0, normal1,
      Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Pi.neg_apply]
  · by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm, hn]
  · simp [hf, ho, octCoefficient_neg]
  · simp [hf, ho, octCoefficient_neg]
  · by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm, hn, sub_eq_add_neg]

theorem spinMatrix_sandwich {n : NormalVec} (hn : n ⬝ᵥ n = 1) (k : NormalVec) :
    spinMatrix n * spinMatrix k * spinMatrix n =
      (2 * (n ⬝ᵥ normalFlip k)) • spinMatrix n - spinMatrix (normalFlip k) := by
  set j := normalFlip k
  have hj : normalFlip j = k := normalFlip_flip k
  have hP := spinMatrix_mul_flip (n + j)
  rw [normalFlip_add, spinMatrix_add, spinMatrix_add] at hP
  rw [add_mul, mul_add, mul_add, spinMatrix_mul_flip, spinMatrix_mul_flip] at hP
  have hcross : spinMatrix n * spinMatrix k + spinMatrix j * spinMatrix (normalFlip n) =
      (2 * (n ⬝ᵥ j)) • (1 : SpinMatrix) := by
    rw [hj, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm j n] at hP
    calc
      _ = ((n + j) ⬝ᵥ (n + j)) • (1 : SpinMatrix) -
          (n ⬝ᵥ n) • 1 - (j ⬝ᵥ j) • 1 := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm j n, ← hP]
        abel
      _ = _ := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm j n,
          ← sub_smul, ← sub_smul]
        congr 1
        ring
  have hprod : spinMatrix (normalFlip n) * spinMatrix n = (1 : SpinMatrix) := by
    have h := spinMatrix_mul_flip (normalFlip n)
    rw [normalFlip_flip, normalFlip_dot, normalFlip_flip, hn, one_smul] at h
    exact h
  rw [eq_sub_of_add_eq hcross, sub_mul, Matrix.smul_mul, Matrix.one_mul,
    mul_assoc (spinMatrix j), hprod, mul_one]

theorem spinMatrix_quadratic (n : NormalVec) (z : SpinIndex → ℂ) :
    z ⬝ᵥ (spinMatrix n *ᵥ z) = n ⬝ᵥ spinQuadratic z := by
  let u : OctVec := z ∘ Sum.inl
  let v : OctVec := z ∘ Sum.inr
  have hz : Sum.elim u v = z := by
    funext i
    cases i <;> rfl
  conv_lhs => rw [← hz, spinMatrix, fromBlocks_mulVec]
  rw [sumElim_dotProduct_sumElim]
  rw [normal_dot]
  simp only [dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_transpose_mulVec, spinQuadratic, normal0, normal1,
    Sum.elim_inl, Sum.elim_inr]
  have hul : (Sum.elim u v) ∘ Sum.inl = u := rfl
  have hvl : (Sum.elim u v) ∘ Sum.inr = v := rfl
  rw [hul, hvl]
  have hmul : u ⬝ᵥ octCoefficient (normalOct n) *ᵥ v =
      normalOct n ⬝ᵥ octVecMul u v := by
    rw [octCoefficient_mulVec, ← octVec_mul_adj_right, dotProduct_comm]
  rw [hmul]
  change (n normal0 + Complex.I * n normal1) * (u ⬝ᵥ u) +
    Complex.I * (normalOct n ⬝ᵥ octVecMul u v) +
    (Complex.I * (normalOct n ⬝ᵥ octVecMul u v) +
      (n normal0 - Complex.I * n normal1) * (v ⬝ᵥ v)) =
    n normal0 * (u ⬝ᵥ u + v ⬝ᵥ v) + n normal1 * (Complex.I * (u ⬝ᵥ u - v ⬝ᵥ v)) +
      normalOct n ⬝ᵥ ((2 * Complex.I) • octVecMul u v)
  rw [dotProduct_smul, smul_eq_mul]
  ring

theorem spinQuadratic_mulVec {n : NormalVec} (hn : n ⬝ᵥ n = 1) (z : SpinIndex → ℂ) :
    spinQuadratic (spinMatrix n *ᵥ z) =
      normalFlip ((2 * (n ⬝ᵥ spinQuadratic z)) • n - spinQuadratic z) := by
  apply dotProduct_eq
  intro k
  have h := Matrix.dotProduct_transpose_mulVec (spinMatrix n) z
    (spinMatrix k *ᵥ (spinMatrix n *ᵥ z))
  rw [spinMatrix_transpose] at h
  conv_lhs =>
    rw [dotProduct_comm, ← spinMatrix_quadratic, dotProduct_comm, ← h, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, spinMatrix_sandwich hn, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, spinMatrix_quadratic, spinMatrix_quadratic]
  rw [normalFlip_dot ((2 * (n ⬝ᵥ spinQuadratic z)) • n - spinQuadratic z) k,
    sub_dotProduct, smul_dotProduct, smul_eq_mul, ← normalFlip_dot (spinQuadratic z) k,
    dotProduct_comm (normalFlip (spinQuadratic z)) k, normalFlip_dot k (spinQuadratic z)]
  ring

end QuantumLoops.Spin
