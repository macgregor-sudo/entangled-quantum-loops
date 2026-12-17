/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Spin.Coordinates

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate Matrix
open Matrix

namespace QuantumLoops.Spin

/-- Octonion conjugation, extended complex linearly. -/
def octBar (u : OctVec) : OctVec := (2 * u 0) • octVecOne - u

private theorem octVecOne_dot (u : OctVec) : octVecOne ⬝ᵥ u = u 0 := by
  simp [octVecOne]

theorem octBar_dot (u : OctVec) : octBar u ⬝ᵥ octBar u = u ⬝ᵥ u := by
  simp only [octBar, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, octVecOne]
  simp only [dotProduct_single_one, single_one_dotProduct, Pi.single_eq_same]
  ring

theorem octBar_dotProduct (u v : OctVec) : octBar u ⬝ᵥ octBar v = u ⬝ᵥ v := by
  have hadd : octBar (u + v) = octBar u + octBar v := by
    simp only [octBar, Pi.add_apply, mul_add, add_smul]
    abel
  have h := octBar_dot (u + v)
  rw [hadd] at h
  simp only [add_dotProduct, dotProduct_add, octBar_dot] at h
  rw [dotProduct_comm (octBar v) (octBar u), dotProduct_comm v u] at h
  linear_combination h / 2

theorem octBar_real {u : OctVec} (hu : ∀ j, conj (u j) = u j) (i : Fin 8) :
    conj (octBar u i) = octBar u i := by
  by_cases hi : i = 0 <;> simp [octBar, octVecOne, hi, hu, map_ofNat]

theorem octVec_mul_dot_left (u v w : OctVec) :
    octVecMul u v ⬝ᵥ octVecMul u w = (u ⬝ᵥ u) * (v ⬝ᵥ w) := by
  have h := dotProduct_octVecMul u (v + w)
  rw [octVecMul_add_right] at h
  simp only [add_dotProduct, dotProduct_add, dotProduct_octVecMul] at h
  rw [dotProduct_comm (octVecMul u w) (octVecMul u v), dotProduct_comm w v] at h
  linear_combination h / 2

theorem octVec_mul_dot_right (u v w : OctVec) :
    octVecMul u w ⬝ᵥ octVecMul v w = (u ⬝ᵥ v) * (w ⬝ᵥ w) := by
  have h := dotProduct_octVecMul (u + v) w
  rw [octVecMul_add_left] at h
  simp only [add_dotProduct, dotProduct_add, dotProduct_octVecMul] at h
  rw [dotProduct_comm (octVecMul v w) (octVecMul u w), dotProduct_comm v u] at h
  linear_combination h / 2

theorem octVec_mul_adj_left (u v w : OctVec) :
    octVecMul u v ⬝ᵥ w = v ⬝ᵥ octVecMul (octBar u) w := by
  have h := octVec_mul_dot_left (u + octVecOne) v w
  simp only [octVecMul_add_left, octVecMul_one_left, add_dotProduct, dotProduct_add,
    octVec_mul_dot_left, octVecOne_dot] at h
  rw [dotProduct_comm u octVecOne, octVecOne_dot, show octVecOne 0 = 1 from
    Pi.single_eq_same 0 1] at h
  have hmul : octVecMul (octBar u) w = (2 * u 0) • w - octVecMul u w := by
    change octVecBilin ((2 * u 0) • octVecOne - u) w = _
    rw [map_sub, map_smul]
    change (2 * u 0) • octVecMul octVecOne w - octVecMul u w = _
    rw [octVecMul_one_left]
  rw [hmul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linear_combination h

theorem octVec_mul_adj_right (u v w : OctVec) :
    octVecMul u v ⬝ᵥ w = u ⬝ᵥ octVecMul w (octBar v) := by
  have h := octVec_mul_dot_right u w (v + octVecOne)
  simp only [octVecMul_add_right, octVecMul_one_right, add_dotProduct, dotProduct_add,
    octVec_mul_dot_right, octVecOne_dot] at h
  rw [dotProduct_comm v octVecOne, octVecOne_dot, show octVecOne 0 = 1 from
    Pi.single_eq_same 0 1] at h
  have hmul : octVecMul w (octBar v) = (2 * v 0) • w - octVecMul w v := by
    change octVecBilin w ((2 * v 0) • octVecOne - v) = _
    rw [map_sub, map_smul]
    change (2 * v 0) • octVecMul w octVecOne - octVecMul w v = _
    rw [octVecMul_one_right]
  rw [hmul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linear_combination h

theorem octVecMul_bar_cancel_left (u v : OctVec) :
    octVecMul (octBar u) (octVecMul u v) = (u ⬝ᵥ u) • v := by
  apply dotProduct_eq
  intro w
  rw [dotProduct_comm, ← octVec_mul_adj_left, octVec_mul_dot_left,
    smul_dotProduct, smul_eq_mul, dotProduct_comm w v]

theorem octVecMul_bar_self (u : OctVec) :
    octVecMul (octBar u) u = (u ⬝ᵥ u) • octVecOne := by
  simpa only [octVecMul_one_right] using octVecMul_bar_cancel_left u octVecOne

/-- The coefficient matrix of multiplication paired with an octonion. -/
def octCoefficient (h : OctVec) : Matrix (Fin 8) (Fin 8) ℂ :=
  fun i j => octVecMul (Pi.single i 1) (Pi.single j 1) ⬝ᵥ h

theorem octCoefficient_mulVec (h v : OctVec) :
    octCoefficient h *ᵥ v = octVecMul h (octBar v) := by
  ext i
  change (fun j => _) ⬝ᵥ v = _
  calc
    _ = octVecMul (octBar (Pi.single i 1)) h ⬝ᵥ v := by
      congr 1
      funext j
      rw [octCoefficient, octVec_mul_adj_left, single_one_dotProduct]
    _ = octVecMul h (octBar v) i := by
      rw [dotProduct_comm, ← octVec_mul_adj_left, octVec_mul_adj_right,
        single_one_dotProduct]

theorem octCoefficient_transpose_mulVec (h u : OctVec) :
    (octCoefficient h)ᵀ *ᵥ u = octVecMul (octBar u) h := by
  ext j
  change (fun i => _) ⬝ᵥ u = _
  calc
    _ = octVecMul h (octBar (Pi.single j 1)) ⬝ᵥ u := by
      congr 1
      funext i
      rw [transpose_apply, octCoefficient, octVec_mul_adj_right, single_one_dotProduct]
    _ = octVecMul (octBar u) h j := by
      rw [dotProduct_comm, ← octVec_mul_adj_right, octVec_mul_adj_left,
        single_one_dotProduct]

theorem octCoefficient_real {h : OctVec} (hh : ∀ j, conj (h j) = h j) (i j : Fin 8) :
    conj (octCoefficient h i j) = octCoefficient h i j := by
  have hsingle (k : Fin 8) (l : Fin 8) :
      conj ((Pi.single k 1 : OctVec) l) = (Pi.single k 1 : OctVec) l := by
    by_cases he : l = k <;> simp [he]
  simp only [octCoefficient, dotProduct, map_sum, map_mul, hh,
    octVecMul_conj_eq (hsingle i) (hsingle j)]

theorem octCoefficient_transpose_mul (h : OctVec) :
    (octCoefficient h)ᵀ * octCoefficient h =
      (h ⬝ᵥ h) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  apply Matrix.mulVec_injective
  funext u i
  rw [← single_one_dotProduct i (((octCoefficient h)ᵀ * octCoefficient h) *ᵥ u),
    ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec, octCoefficient_mulVec,
    octCoefficient_mulVec, octVec_mul_dot_left, octBar_dotProduct, dotProduct_single_one,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

theorem octCoefficient_mul_transpose (h : OctVec) :
    octCoefficient h * (octCoefficient h)ᵀ =
      (h ⬝ᵥ h) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  apply Matrix.mulVec_injective
  funext u i
  rw [← single_one_dotProduct i ((octCoefficient h * (octCoefficient h)ᵀ) *ᵥ u),
    ← Matrix.mulVec_mulVec]
  have ht := dotProduct_transpose_mulVec ((octCoefficient h)ᵀ) (Pi.single i 1)
    ((octCoefficient h)ᵀ *ᵥ u)
  rw [transpose_transpose] at ht
  rw [ht]
  rw [octCoefficient_transpose_mulVec,
    octCoefficient_transpose_mulVec, octVec_mul_dot_right, octBar_dotProduct, dotProduct_single_one,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  ring

end QuantumLoops.Spin
