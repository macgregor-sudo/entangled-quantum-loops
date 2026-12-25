/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.Extremes

/-! Weighted superpositions and the tangent subspace at the reference state `p`. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Excess

open Challenge.EntangledLoops Measure
open Core (block_add block_smul block_zero)

/-- The reference state `p` of the triangle with three identity links. -/
def p : Space 3 3 := ofBlocks (fun _ => (1 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))

/-- The unit maximizer `e₀`, supported on the first link. -/
abbrev e : Space 3 3 := e0

/-- The unit vector supported on the last two identity links. -/
def y : Space 3 3 := ofBlocks ![0, (Real.sqrt 6 : ℂ)⁻¹ • 1, (Real.sqrt 6 : ℂ)⁻¹ • 1]

/-- Reversing the first link of the reference state `p`. -/
def pReverse : Space 3 3 := ofBlocks ![(-1 / 3 : ℂ) • 1, (1 / 3 : ℂ) • 1, (1 / 3 : ℂ) • 1]

/-- The complex subspace of triples with sum zero and traceless blocks. -/
def Tp : Submodule ℂ (Space 3 3) where
  carrier := {v | block v 0 + block v 1 + block v 2 = 0 ∧
    ∀ j : Fin 3, (block v j).trace = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro v w (hv : _ ∧ _) (hw : _ ∧ _)
    constructor
    · simp only [block_add]
      calc
        (block v 0 + block w 0) + (block v 1 + block w 1) + (block v 2 + block w 2) =
            (block v 0 + block v 1 + block v 2) + (block w 0 + block w 1 + block w 2) := by abel
        _ = 0 := by rw [hv.1, hw.1, add_zero]
    · intro j
      rw [block_add, Matrix.trace_add, hv.2 j, hw.2 j, add_zero]
  smul_mem' := by
    rintro c v (hv : _ ∧ _)
    constructor
    · simp only [block_smul, ← smul_add, hv.1, smul_zero]
    · intro j
      rw [block_smul, Matrix.trace_smul, hv.2 j, smul_zero]

theorem mem_Tp_iff (v : Space 3 3) :
    v ∈ Tp ↔ block v 0 + block v 1 + block v 2 = 0 ∧
      ∀ j : Fin 3, (block v j).trace = 0 := Iff.rfl

/-- The triangle's product differences, each the product of the first run, two blocks, minus the
adjugate of the second run, the remaining block. -/
def omegaMap (x : Space 3 3) : Space 3 3 := -qMap x

theorem block_omegaMap (x : Space 3 3) (j : Fin 3) :
    block (omegaMap x) j = block x (j + 1) * block x (j + 2) - (block x j).adjugate := by
  rw [omegaMap, Core.block_neg, Triangle.block_qMap, neg_sub]

/-- The part of the product differences that is linear in each of the two inputs. -/
def B (a v : Space 3 3) : Space 3 3 := omegaMap (a + v) - omegaMap a - omegaMap v

theorem B_eq_neg_qPolarization (a v : Space 3 3) : B a v = -qPolarization a v := by
  unfold B omegaMap qPolarization
  abel

/-- The probability at the positive weighted superposition. -/
def Rplus (a v : Space 3 3) : ℝ :=
  rDet ((Real.sqrt 3 : ℂ)⁻¹ • (a + (Real.sqrt 2 : ℂ) • v))

/-- The probability at the negative weighted superposition. -/
def Rminus (a v : Space 3 3) : ℝ :=
  rDet ((Real.sqrt 3 : ℂ)⁻¹ • (a - (Real.sqrt 2 : ℂ) • v))

/-- The mean detection probability minus the contributions from the input probabilities. -/
def excess (a v : Space 3 3) : ℝ :=
  (Rplus a v + Rminus a v) / 2 - (rDet a + 4 * rDet v) / 9

private theorem ofReal_sqrt_sq (n : ℝ) (hn : 0 ≤ n) : (Real.sqrt n : ℂ) ^ 2 = (n : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hn]

private theorem sqrt3_inv_sq : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = 1 / 3 := by
  rw [inv_pow, ofReal_sqrt_sq 3 (by norm_num)]
  norm_num

private theorem qPolarization_sqrt2 (a v : Space 3 3) :
    qPolarization a ((Real.sqrt 2 : ℂ) • v) = (Real.sqrt 2 : ℂ) • qPolarization a v := by
  rw [qPolarization_eq, qPolarization_eq, qPolar_smul_right, smul_comm (2 : ℂ)]

theorem Rplus_eq (a v : Space 3 3) :
    Rplus a v = 2 / 45 *
      ‖qMap a + (2 : ℂ) • qMap v + (Real.sqrt 2 : ℂ) • qPolarization a v‖ ^ 2 := by
  have hadd : qMap (a + (Real.sqrt 2 : ℂ) • v) =
      qMap a + qMap ((Real.sqrt 2 : ℂ) • v) + qPolarization a ((Real.sqrt 2 : ℂ) • v) := by
    rw [qPolarization]
    abel
  rw [Rplus, Triangle.rDet_eq, Triangle.qMap_smul, sqrt3_inv_sq, hadd, Triangle.qMap_smul,
    ofReal_sqrt_sq 2 (by norm_num), qPolarization_sqrt2, norm_smul]
  norm_num
  ring

theorem Rminus_eq (a v : Space 3 3) :
    Rminus a v = 2 / 45 *
      ‖qMap a + (2 : ℂ) • qMap v - (Real.sqrt 2 : ℂ) • qPolarization a v‖ ^ 2 := by
  rw [Rminus, Triangle.rDet_eq, Triangle.qMap_smul, sqrt3_inv_sq, qMap_sub_eq, Triangle.qMap_smul,
    ofReal_sqrt_sq 2 (by norm_num), qPolarization_sqrt2, norm_smul]
  norm_num
  ring

theorem excess_eq_fourPoint (a v : Space 3 3) : excess a v = 2 / 9 * fourPoint a v := by
  rw [excess, Rplus_eq, Rminus_eq, Triangle.rDet_eq, Triangle.rDet_eq,
    @norm_add_sq ℂ, @norm_sub_sq ℂ, @norm_add_sq ℂ, norm_smul, norm_smul,
    inner_smul_right, RCLike.re_to_complex, fourPoint_eq, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [Complex.mul_re]
  ring

/-- The weighted excess is the quadratic expression in the product differences (prop:excess). -/
theorem excess_eq (a v : Space 3 3) :
    excess a v = 4 / 45 * (‖B a v‖ ^ 2 + 2 * (⟪omegaMap a, omegaMap v⟫_ℂ).re) := by
  rw [excess_eq_fourPoint, fourPoint_eq, B_eq_neg_qPolarization, omegaMap, omegaMap,
    norm_neg, inner_neg_neg]
  ring

theorem Rminus_sub_Rplus (a v : Space 3 3) :
    Rminus a v - Rplus a v =
      -(8 * Real.sqrt 2 / 45) *
        (⟪qMap a + (2 : ℂ) • qMap v, qPolarization a v⟫_ℂ).re := by
  rw [Rminus_eq, Rplus_eq, @norm_sub_sq ℂ,
    norm_add_sq (𝕜 := ℂ) (qMap a + (2 : ℂ) • qMap v) ((Real.sqrt 2 : ℂ) • qPolarization a v)]
  simp only [RCLike.re_to_complex, inner_smul_right, Complex.re_ofReal_mul]
  ring

end QuantumLoops.Excess
