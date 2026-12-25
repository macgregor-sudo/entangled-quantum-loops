/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.SquareClosure.Invertible

/-! Kernels of left multiplication by nonzero null complexified octonions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Challenge.EntangledLoops QuantumLoops.Square
open QuantumLoops.Square.SqSpace (M2)

namespace QuantumLoops.SquareClosure

def conjC (u : OctC) : OctC := (u.1.adjugate, -u.2)

def polarC (u v : OctC) : ℂ := octCNorm (u + v) - octCNorm u - octCNorm v

@[simp] theorem conjC_conjC (u : OctC) : conjC (conjC u) = u := by
  obtain ⟨a, b⟩ := u
  simp [conjC, SqSpace.adjugate_adjugate_two]

@[simp] theorem octCNorm_conjC (u : OctC) : octCNorm (conjC u) = octCNorm u := by
  simp [conjC, octCNorm, SqSpace.det_adjugate_two, Matrix.det_neg]

@[simp] theorem octCNorm_smul (t : ℂ) (u : OctC) : octCNorm (t • u) = t ^ 2 * octCNorm u := by
  simp [octCNorm, mul_add]

theorem conjC_add (u v : OctC) : conjC (u + v) = conjC u + conjC v := by
  exact Prod.ext (SqSpace.adj2.map_add u.1 v.1) (neg_add _ _)

theorem octCMul_add_left (u v w : OctC) : octCMul (u + v) w = octCMul u w + octCMul v w := by
  apply Prod.ext <;> simp [octCMul, Matrix.add_mul, Matrix.mul_add] <;> abel

theorem octCMul_add_right (u v w : OctC) : octCMul u (v + w) = octCMul u v + octCMul u w := by
  have hadj (a b : M2) : (a + b).adjugate = a.adjugate + b.adjugate := SqSpace.adj2.map_add a b
  apply Prod.ext <;> simp [octCMul, hadj, Matrix.add_mul, Matrix.mul_add] <;> abel

theorem octCMul_smul_right (t : ℂ) (u v : OctC) : octCMul u (t • v) = t • octCMul u v := by
  have hadj (a : M2) : (t • a).adjugate = t • a.adjugate := SqSpace.adj2.map_smul t a
  apply Prod.ext <;> simp [octCMul, hadj, smul_add, smul_sub]

theorem octCMul_smul_left (t : ℂ) (u v : OctC) : octCMul (t • u) v = t • octCMul u v := by
  apply Prod.ext <;> simp [octCMul, smul_add, smul_sub]

@[simp] theorem octCMul_zero_right (u : OctC) : octCMul u 0 = 0 := by
  simpa using octCMul_smul_right 0 u 0

@[simp] theorem octCMul_one_right (u : OctC) :
    octCMul u ((1 : M2), 0) = u := by
  obtain ⟨a, b⟩ := u
  simp [octCMul, show (0 : M2).adjugate = 0 by exact SqSpace.adj2.map_zero]

theorem octCMul_conjC_mul (u v : OctC) :
    octCMul u (octCMul (conjC u) v) = octCNorm u • v := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [octCMul, conjC, octCNorm, Matrix.adjugate_fin_two, Matrix.det_fin_two,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

theorem octCMul_conjC_left (u v : OctC) :
    octCMul (conjC u) (octCMul u v) = octCNorm u • v := by
  simpa using octCMul_conjC_mul (conjC u) v

private theorem octCMul_polar (u w v : OctC) :
    octCMul (conjC u) (octCMul w v) + octCMul (conjC w) (octCMul u v) =
      polarC u w • v := by
  have h := octCMul_conjC_left (u + w) v
  rw [conjC_add, octCMul_add_left (u := u), octCMul_add_left (u := conjC u),
    octCMul_add_right, octCMul_add_right, octCMul_conjC_left, octCMul_conjC_left] at h
  rw [polarC, sub_smul, sub_smul, ← h]
  abel

theorem det_add_smul_single (A : M2) (t : ℂ) (i j : Fin 2) :
    (A + t • Matrix.single i j (1 : ℂ)).det = A.det + t * A.adjugate j i := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.add_apply] <;> ring

theorem exists_adjugate_entry_ne_zero (A : M2) (hA : A ≠ 0) :
    ∃ i j : Fin 2, A.adjugate j i ≠ 0 := by
  by_contra! h
  have hz : A.adjugate = 0 := Matrix.ext fun i j => h j i
  apply hA
  rw [← SqSpace.adjugate_adjugate_two A, hz]
  exact SqSpace.adj2.map_zero

private theorem exists_polarC_ne_zero (u : OctC) (hu : u ≠ 0) :
    ∃ w, polarC u w ≠ 0 := by
  obtain ⟨a, b⟩ := u
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by intro h; exact hu (Prod.ext ha h)
    obtain ⟨i, j, hij⟩ := exists_adjugate_entry_ne_zero b hb
    refine ⟨(0, Matrix.single i j 1), ?_⟩
    have hdet : (Matrix.single i j (1 : ℂ)).det = 0 := by
      fin_cases i <;> fin_cases j <;> simp [Matrix.det_fin_two]
    have h := det_add_smul_single b 1 i j
    rw [one_smul, one_mul] at h
    simpa [polarC, octCNorm, hdet, h] using hij
  · obtain ⟨i, j, hij⟩ := exists_adjugate_entry_ne_zero a ha
    refine ⟨(Matrix.single i j 1, 0), ?_⟩
    have hdet : (Matrix.single i j (1 : ℂ)).det = 0 := by
      fin_cases i <;> fin_cases j <;> simp [Matrix.det_fin_two]
    have h := det_add_smul_single a 1 i j
    rw [one_smul, one_mul] at h
    have he : polarC (a, b) (Matrix.single i j 1, 0) = a.adjugate j i := by
      simp [polarC, octCNorm, hdet, h]
    rwa [he]

theorem exists_octCMul_conjC_of_mul_eq_zero (u v : OctC) (hu : u ≠ 0) (h : octCMul u v = 0) :
    ∃ w, v = octCMul (conjC u) w := by
  obtain ⟨w, hw⟩ := exists_polarC_ne_zero u hu
  have hp := octCMul_polar u w v
  rw [h, octCMul_zero_right, add_zero] at hp
  refine ⟨(polarC u w)⁻¹ • octCMul w v, ?_⟩
  rw [octCMul_smul_right, hp, inv_smul_smul₀ hw]

end QuantumLoops.SquareClosure
