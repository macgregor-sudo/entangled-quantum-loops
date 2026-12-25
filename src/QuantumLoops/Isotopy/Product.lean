/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Isotopy.ProductC
public import QuantumLoops.Measure.AlbertCoordinates

/-! The Hermitian real form of the explicit Okubo isotopy. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Challenge.EntangledLoops
open QuantumLoops.Waves QuantumLoops.Square
open scoped Matrix ComplexConjugate

namespace QuantumLoops.Isotopy

/-- The output factor in the compact octonion model. -/
def output (A : Mat3) : Octonion :=
  (⟨(coords A 0).re, (coords A 1).re, (coords A 2).re, (coords A 3).re⟩,
   ⟨(coords A 4).re, (coords A 5).re, (coords A 6).re, (coords A 7).re⟩)

/-- The right translation identifying the first Hermitian input. -/
def rightInput (A : Mat3) : Octonion := output (okubo A h)

/-- The left translation identifying the second Hermitian input. -/
def leftInput (A : Mat3) : Octonion := output (okubo h A)

/-- The compact real octonions in the square's matrix model. -/
def octEmbedding (a : Octonion) : OctC :=
  (quatMatrix a.1.re a.1.imI a.1.imJ a.1.imK,
   quatMatrix a.2.re a.2.imI a.2.imJ a.2.imK)

theorem coords_im (A : Mat3) (hAH : A.IsHermitian) (k : Fin 8) :
    (coords A k).im = 0 := by
  have hre (i j : Fin 3) : (A j i).re = (A i j).re := by
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using
      congrArg (fun M : Mat3 => (M i j).re) hAH.eq
  have him (i j : Fin 3) : -(A j i).im = (A i j).im := by
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using
      congrArg (fun M : Mat3 => (M i j).im) hAH.eq
  have hdiag (i : Fin 3) : (A i i).im = 0 := by linarith [him i i]
  fin_cases k <;> simp [coords, Waves.sqrt3, Complex.mul_im, hdiag] <;>
    linarith [hre 0 1, hre 0 2, hre 1 2, him 0 1, him 0 2, him 1 2]

theorem coords_ofReal (A : Mat3) (hAH : A.IsHermitian) (k : Fin 8) :
    ((coords A k).re : ℂ) = coords A k :=
  Complex.ext (Complex.ofReal_re _) (by simp [coords_im A hAH k])

theorem matrixOf_isHermitian (a : Coords) (ha : ∀ k, star (a k) = a k) :
    (matrixOf a).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [matrixOf, ha, sub_eq_add_neg]

theorem h_isHermitian : h.IsHermitian := by
  apply matrixOf_isHermitian
  intro k
  fin_cases k <;> simp

private theorem star_traceless (A : Mat3) : (traceless A)ᴴ = traceless Aᴴ := by
  rw [traceless, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, traceless, Matrix.trace_conjTranspose, star_div₀]
  simp

theorem okubo_isHermitian {A B : Mat3} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (okubo A B).IsHermitian := by
  have hs : star ((sqrt3 + Complex.I) / 2) = (sqrt3 - Complex.I) / 2 := by
    rw [star_div₀, star_add, Waves.star_sqrt3]
    simp [sub_eq_add_neg]
  have ht : star ((sqrt3 - Complex.I) / 2) = (sqrt3 + Complex.I) / 2 := by
    rw [← hs, star_star]
  rw [Matrix.IsHermitian, okubo_eq_coeff, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, star_traceless, star_traceless,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hB.eq, hs, ht, add_comm]

theorem outputC_eq_octEmbedding (A : Mat3) (hAH : A.IsHermitian) :
    octEmbedding (output A) = outputC A := by
  change octOf ![((coords A 0).re : ℂ), (coords A 1).re, (coords A 2).re,
    (coords A 3).re, (coords A 4).re, (coords A 5).re, (coords A 6).re, (coords A 7).re] = _
  congr 1
  funext k
  fin_cases k <;> simp [coords_ofReal A hAH]

theorem octEmbedding_injective : Function.Injective octEmbedding := by
  intro a b he
  change octOf ![(a.1.re : ℂ), a.1.imI, a.1.imJ, a.1.imK,
    a.2.re, a.2.imI, a.2.imJ, a.2.imK] =
    octOf ![(b.1.re : ℂ), b.1.imI, b.1.imJ, b.1.imK, b.2.re, b.2.imI, b.2.imJ, b.2.imK] at he
  have hc := octOf_injective he
  apply Prod.ext <;> ext
  · exact Complex.ofReal_injective (congrFun hc 0)
  · exact Complex.ofReal_injective (congrFun hc 1)
  · exact Complex.ofReal_injective (congrFun hc 2)
  · exact Complex.ofReal_injective (congrFun hc 3)
  · exact Complex.ofReal_injective (congrFun hc 4)
  · exact Complex.ofReal_injective (congrFun hc 5)
  · exact Complex.ofReal_injective (congrFun hc 6)
  · exact Complex.ofReal_injective (congrFun hc 7)

theorem octEmbedding_mul (a b : Octonion) :
    octEmbedding (octMul a b) = octCMul (octEmbedding a) (octEmbedding b) := by
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [octEmbedding, octMul, octCMul, quatMatrix, Matrix.adjugate_fin_two] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem octEmbedding_norm (a : Octonion) :
    (Measure.octNormSq a : ℂ) = octCNorm (octEmbedding a) := by
  rw [show octEmbedding a =
    octOf ![(a.1.re : ℂ), a.1.imI, a.1.imJ, a.1.imK,
      a.2.re, a.2.imI, a.2.imJ, a.2.imK] by rfl, octCNorm_octOf]
  simp [Measure.octNormSq, Quaternion.normSq_def', Fin.sum_univ_eight]
  ring

theorem output_okubo (A B : Mat3) (hA : A.trace = 0) (hB : B.trace = 0)
    (hAH : A.IsHermitian) (hBH : B.IsHermitian) :
    output (okubo A B) = octMul (rightInput A) (leftInput B) := by
  apply octEmbedding_injective
  rw [outputC_eq_octEmbedding _ (okubo_isHermitian hAH hBH), octEmbedding_mul, rightInput,
    leftInput, outputC_eq_octEmbedding _ (okubo_isHermitian hAH h_isHermitian),
    outputC_eq_octEmbedding _ (okubo_isHermitian h_isHermitian hBH), outputC_okubo A B hA hB]
  rfl

private theorem trace_matrixOf_mul (a b : Coords) :
    (matrixOf a * matrixOf b).trace = 2 * ∑ k, a k * b k := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, matrixOf, Fin.sum_univ_three,
    Fin.sum_univ_eight]
  ring_nf
  rw [Waves.sqrt3_sq, Complex.I_sq]
  ring

private theorem octInner_coords (A B : Mat3) :
    (octMul (octConj (output A)) (output B)).1.re =
      ∑ k, (coords A k).re * (coords B k).re := by
  simp [output, octMul, octConj, Fin.sum_univ_eight]
  ring

theorem octInner_output (A B : Mat3) (hA : A.trace = 0) (hB : B.trace = 0)
    (hAH : A.IsHermitian) (hBH : B.IsHermitian) :
    2 * (octMul (octConj (output A)) (output B)).1.re = ((A * B).trace).re := by
  have ht := trace_matrixOf_mul (coords A) (coords B)
  rw [matrixOf_coords A hA, matrixOf_coords B hB] at ht
  rw [ht, octInner_coords]
  simp [Fin.sum_univ_eight, Complex.mul_re, coords_im A hAH, coords_im B hBH]

theorem octNormSq_output (A : Mat3) (hA : A.trace = 0) (hAH : A.IsHermitian) :
    (Measure.octNormSq (output A) : ℂ) = nu A := by
  rw [octEmbedding_norm, outputC_eq_octEmbedding _ hAH, octCNorm_outputC A hA]

theorem octNormSq_rightInput (A : Mat3) (hA : A.trace = 0) (hAH : A.IsHermitian) :
    (Measure.octNormSq (rightInput A) : ℂ) = nu A := by
  rw [octEmbedding_norm, rightInput,
    outputC_eq_octEmbedding _ (okubo_isHermitian hAH h_isHermitian)]
  exact octCNorm_rightInputC A hA

theorem octNormSq_leftInput (A : Mat3) (hA : A.trace = 0) (hAH : A.IsHermitian) :
    (Measure.octNormSq (leftInput A) : ℂ) = nu A := by
  rw [octEmbedding_norm, leftInput,
    outputC_eq_octEmbedding _ (okubo_isHermitian h_isHermitian hAH)]
  exact octCNorm_leftInputC A hA

theorem frob_eq_two_nu (A : Mat3) (hA : A.trace = 0) (hAH : A.IsHermitian) :
    (frob A : ℂ) = 2 * nu A := by
  rw [← matrixOf_coords A hA, frob_matrixOf, nu_matrixOf]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← coords_ofReal A hAH k, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast sq_abs (coords A k).re

theorem octEmbedding_conj (a : Octonion) :
    octEmbedding (octConj a) = ((octEmbedding a).1.adjugate, -(octEmbedding a).2) := by
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [octEmbedding, octConj, quatMatrix, Matrix.adjugate_fin_two] <;> ring

theorem output_add (A B : Mat3) : output (A + B) = output A + output B := by
  apply Prod.ext <;> ext <;> simp [output, coords, Complex.mul_re] <;> ring

theorem output_smul (r : ℝ) (A : Mat3) : output ((r : ℂ) • A) = r • output A := by
  apply Prod.ext <;> ext <;> simp [output, coords, Complex.mul_re, Complex.mul_im] <;> ring

private theorem traceless_add (A B : Mat3) : traceless (A + B) = traceless A + traceless B := by
  simp only [traceless, Matrix.trace_add, add_div, add_smul]
  abel

private theorem traceless_smul (c : ℂ) (A : Mat3) : traceless (c • A) = c • traceless A := by
  simp only [traceless, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub]

theorem rightInput_add (A B : Mat3) : rightInput (A + B) = rightInput A + rightInput B := by
  simp only [rightInput, okubo, Matrix.add_mul, Matrix.mul_add, traceless_add, smul_add]
  rw [add_add_add_comm, output_add]

theorem leftInput_add (A B : Mat3) : leftInput (A + B) = leftInput A + leftInput B := by
  simp only [leftInput, okubo, Matrix.add_mul, Matrix.mul_add, traceless_add, smul_add]
  rw [add_add_add_comm, output_add]

theorem rightInput_smul (r : ℝ) (A : Mat3) :
    rightInput ((r : ℂ) • A) = r • rightInput A := by
  simp only [rightInput, okubo, Matrix.smul_mul, Matrix.mul_smul, traceless_smul,
    smul_comm _ (r : ℂ), ← smul_add, output_smul]

theorem leftInput_smul (r : ℝ) (A : Mat3) :
    leftInput ((r : ℂ) • A) = r • leftInput A := by
  simp only [leftInput, okubo, Matrix.smul_mul, Matrix.mul_smul, traceless_smul,
    smul_comm _ (r : ℂ), ← smul_add, output_smul]

theorem h_trace : h.trace = 0 := matrixOf_trace _

theorem h_nu : nu h = 1 := by
  simp [h, nu_matrixOf, Fin.sum_univ_eight]

theorem okubo_h_h : okubo h h = h := by
  have hc := coords_okubo_right_h ![1, 0, 0, 0, 0, 0, 0, 0]
  change coords (okubo h h) = _ at hc
  rw [← matrixOf_coords (okubo h h) (trace_okubo h h), hc]
  congr 1
  funext k
  fin_cases k <;> simp [twist]

theorem output_h : output h = octScalar 1 := by
  simp [output, h, coords_matrixOf, octScalar]
  exact ⟨rfl, rfl⟩

theorem output_injOn : Set.InjOn output {A : Mat3 | A.trace = 0 ∧ A.IsHermitian} := by
  intro A hA B hB hAB
  apply outputC_injOn hA.1 hB.1
  rw [← outputC_eq_octEmbedding A hA.2, ← outputC_eq_octEmbedding B hB.2, hAB]

theorem output_onto (u : Octonion) :
    ∃ A : Mat3, A.trace = 0 ∧ A.IsHermitian ∧ output A = u := by
  let a : Coords := ![(u.1.re : ℂ), u.1.imI, u.1.imJ, u.1.imK,
    u.2.re, u.2.imI, u.2.imJ, u.2.imK]
  refine ⟨matrixOf a, matrixOf_trace a, matrixOf_isHermitian a ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [a]
  · apply Prod.ext <;> ext <;> simp [output, coords_matrixOf, a]

theorem okubo_twist_right_left (A : Mat3) (hA : A.trace = 0) : okubo h (okubo A h) = A := by
  rw [← matrixOf_coords A hA]
  rw [← matrixOf_coords (okubo (matrixOf (coords A)) h) (trace_okubo _ _),
    coords_okubo_right_h, ← matrixOf_coords (okubo h _) (trace_okubo _ _),
    coords_okubo_left_h, twist_inv _ Waves.sqrt3_sq]

theorem okubo_twist_left_right (A : Mat3) (hA : A.trace = 0) : okubo (okubo h A) h = A := by
  rw [← matrixOf_coords A hA]
  rw [← matrixOf_coords (okubo h (matrixOf (coords A))) (trace_okubo _ _),
    coords_okubo_left_h, ← matrixOf_coords (okubo _ h) (trace_okubo _ _),
    coords_okubo_right_h]
  congr 1
  simpa only [neg_neg] using twist_inv (-sqrt3) (by rw [neg_sq, Waves.sqrt3_sq]) (coords A)

theorem rightInput_injOn : Set.InjOn rightInput {A : Mat3 | A.trace = 0 ∧ A.IsHermitian} := by
  intro A hA B hB hAB
  have E := output_injOn
    ⟨trace_okubo A h, okubo_isHermitian hA.2 h_isHermitian⟩
    ⟨trace_okubo B h, okubo_isHermitian hB.2 h_isHermitian⟩ hAB
  simpa only [okubo_twist_right_left _ hA.1, okubo_twist_right_left _ hB.1]
    using congrArg (okubo h) E

theorem leftInput_injOn : Set.InjOn leftInput {A : Mat3 | A.trace = 0 ∧ A.IsHermitian} := by
  intro A hA B hB hAB
  have E := output_injOn
    ⟨trace_okubo h A, okubo_isHermitian h_isHermitian hA.2⟩
    ⟨trace_okubo h B, okubo_isHermitian h_isHermitian hB.2⟩ hAB
  simpa only [okubo_twist_left_right _ hA.1, okubo_twist_left_right _ hB.1]
    using congrArg (fun X => okubo X h) E

theorem rightInput_onto (u : Octonion) :
    ∃ A : Mat3, A.trace = 0 ∧ A.IsHermitian ∧ rightInput A = u := by
  obtain ⟨A, hA, hAH, hu⟩ := output_onto u
  refine ⟨okubo h A, trace_okubo h A, okubo_isHermitian h_isHermitian hAH, ?_⟩
  rwa [rightInput, okubo_twist_left_right A hA]

theorem leftInput_onto (u : Octonion) :
    ∃ A : Mat3, A.trace = 0 ∧ A.IsHermitian ∧ leftInput A = u := by
  obtain ⟨A, hA, hAH, hu⟩ := output_onto u
  refine ⟨okubo A h, trace_okubo A h, okubo_isHermitian hAH h_isHermitian, ?_⟩
  rwa [leftInput, okubo_twist_right_left A hA]

/-- The isotope: Okubo's product on the Hermitian matrices, made unital by means of `h`, with
identity element `h * h = h`. -/
def isotopeMul (X Y : Mat3) : Mat3 := okubo (okubo h X) (okubo Y h)

theorem isotopeMul_unit (A : Mat3) (hA : A.trace = 0) :
    isotopeMul h A = A ∧ isotopeMul A h = A := by
  simp [isotopeMul, okubo_h_h, okubo_twist_right_left A hA,
    okubo_twist_left_right A hA]

theorem output_isotopeMul (A B : Mat3) (hA : A.trace = 0) (hB : B.trace = 0)
    (hAH : A.IsHermitian) (hBH : B.IsHermitian) :
    output (isotopeMul A B) = octMul (output A) (output B) := by
  rw [isotopeMul, output_okubo _ _ (trace_okubo _ _) (trace_okubo _ _)
    (okubo_isHermitian h_isHermitian hAH) (okubo_isHermitian hBH h_isHermitian),
    rightInput, leftInput, okubo_twist_left_right A hA, okubo_twist_right_left B hB]

end QuantumLoops.Isotopy
