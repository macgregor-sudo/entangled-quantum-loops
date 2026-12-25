/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Isotopy.Product

/-! Real Cayley–Dickson identities used in the action on two unit factors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Challenge.EntangledLoops QuantumLoops.Measure

namespace QuantumLoops.Triality

theorem normSq_smul (c : ℝ) (x : Octonion) : octNormSq (c • x) = c ^ 2 * octNormSq x := by
  simp [octNormSq, Quaternion.normSq_def']
  ring

theorem normSq_neg (x : Octonion) : octNormSq (-x) = octNormSq x := by
  simpa using normSq_smul (-1) x

theorem normSq_conj (x : Octonion) : octNormSq (octConj x) = octNormSq x := by
  simp [octConj, octNormSq, Quaternion.normSq_def']

theorem normSq_eq_zero_iff (x : Octonion) : octNormSq x = 0 ↔ x = 0 := by
  rcases x with ⟨a, b⟩
  simp [octNormSq, add_eq_zero_iff_of_nonneg
    (Quaternion.normSq_nonneg (a := a)) (Quaternion.normSq_nonneg (a := b)), Prod.mk_eq_zero]

theorem normSq_mul (x y : Octonion) : octNormSq (octMul x y) = octNormSq x * octNormSq y := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Isotopy.octEmbedding_norm, Isotopy.octEmbedding_norm,
    Isotopy.octEmbedding_norm, Isotopy.octEmbedding_mul]
  exact Square.octCNorm_mul _ _

theorem mul_one (x : Octonion) : octMul x (octScalar 1) = x := by
  simp [octMul, octScalar]

theorem one_mul (x : Octonion) : octMul (octScalar 1) x = x := by
  simp [octMul, octScalar]

theorem conj_mul (x : Octonion) : octMul (octConj x) x = octScalar (octNormSq x) := by
  rw [show octScalar (octNormSq x) = (⟨octNormSq x, 0, 0, 0⟩, 0) by rfl]
  apply Prod.ext <;> ext <;> simp [octConj, octMul, octNormSq, Quaternion.normSq_def'] <;> ring

theorem mul_conj (x : Octonion) : octMul x (octConj x) = octScalar (octNormSq x) := by
  rw [show octScalar (octNormSq x) = (⟨octNormSq x, 0, 0, 0⟩, 0) by rfl]
  apply Prod.ext <;> ext <;> simp [octConj, octMul, octNormSq, Quaternion.normSq_def'] <;> ring

theorem conj_eq_neg_of_pure {x : Octonion} (hx : x.1.re = 0) : octConj x = -x := by
  apply Prod.ext <;> ext <;> simp [octConj, hx]

/-- Left octonion multiplication as a real linear map. -/
def mulLeft (a : Octonion) : Octonion →ₗ[ℝ] Octonion where
  toFun := octMul a
  map_add' x y := by
    apply Prod.ext <;> ext <;> simp [octMul] <;> ring
  map_smul' c x := by
    apply Prod.ext <;> ext <;> simp [octMul] <;> ring

/-- Right octonion multiplication as a real linear map. -/
def mulRight (a : Octonion) : Octonion →ₗ[ℝ] Octonion where
  toFun x := octMul x a
  map_add' x y := by
    apply Prod.ext <;> ext <;> simp [octMul] <;> ring
  map_smul' c x := by
    apply Prod.ext <;> ext <;> simp [octMul] <;> ring

theorem mul_neg_left (x y : Octonion) : octMul (-x) y = -octMul x y := (mulRight y).map_neg x

theorem mul_neg_right (x y : Octonion) : octMul x (-y) = -octMul x y := (mulLeft x).map_neg y

theorem moufang_middle (a x y : Octonion) :
    octMul (octMul a x) (octMul y a) = octMul (octMul a (octMul x y)) a := by
  apply Prod.ext <;> ext <;>
    simp only [octMul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;> ring

theorem moufang_left (a x z : Octonion) :
    octMul (octMul (octMul a x) a) z = octMul a (octMul x (octMul a z)) := by
  apply Prod.ext <;> ext <;>
    simp only [octMul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;> ring

theorem mul_conj_cancel_left (a y : Octonion) :
    octMul a (octMul (octConj a) y) = octNormSq a • y := by
  apply Prod.ext <;> ext <;>
    simp [octMul, octConj, octNormSq, Quaternion.normSq_def'] <;> ring

end QuantumLoops.Triality
