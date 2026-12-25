/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.SquareClosure.SpinorKernel
public import Mathlib.Topology.Algebra.Group.Matrix

/-! Curves approaching null complexified octonions with invertible first matrix components. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Set QuantumLoops.Square
open scoped Topology

namespace QuantumLoops.SquareClosure

open Square.SqSpace (M2)

@[fun_prop] theorem continuous_adjugate_two : Continuous (fun A : M2 => A.adjugate) := by
  apply continuous_pi fun i => continuous_pi fun j => ?_
  have h (i j : Fin 2) : Continuous (fun A : M2 => A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  fin_cases i <;> fin_cases j
  · simpa [Matrix.adjugate_fin_two] using h 1 1
  · simpa [Matrix.adjugate_fin_two] using (h 0 1).neg
  · simpa [Matrix.adjugate_fin_two] using (h 1 0).neg
  · simpa [Matrix.adjugate_fin_two] using h 0 0

@[fun_prop] theorem continuous_conjC : Continuous conjC := by
  exact (continuous_adjugate_two.comp continuous_fst).prodMk continuous_snd.neg

@[fun_prop] theorem continuous_octCMul : Continuous (fun p : OctC × OctC => octCMul p.1 p.2) := by
  unfold octCMul
  fun_prop

private theorem det_add_smul (A B : M2) (t : ℂ) :
    (A + t • B).det = A.det + (A.adjugate * B).trace * t + B.det * t ^ 2 := by
  simp [Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply]
  ring

theorem eventually_det_add_smul_ne_zero (A B : M2) (hB : B.det ≠ 0) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, (A + t • B).det ≠ 0 := by
  have ht : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  by_cases ha : A.det = 0
  · by_cases hp : (A.adjugate * B).trace = 0
    · filter_upwards [ht] with t ht
      simpa [det_add_smul, ha, hp] using mul_ne_zero hB (pow_ne_zero 2 ht)
    · have hc : Continuous (fun t : ℂ => (A.adjugate * B).trace + B.det * t) := by fun_prop
      have hn : ∀ᶠ t : ℂ in 𝓝 0, (A.adjugate * B).trace + B.det * t ≠ 0 :=
        hc.continuousAt.eventually_ne (by simpa using hp)
      filter_upwards [ht, hn.filter_mono nhdsWithin_le_nhds] with t ht hn
      rw [det_add_smul, ha, zero_add, pow_two, ← mul_assoc, ← add_mul]
      exact mul_ne_zero hn ht
  · have hc : Continuous (fun t : ℂ => (A + t • B).det) := by fun_prop
    exact (hc.continuousAt.eventually_ne (by simpa using ha)).filter_mono
      nhdsWithin_le_nhds

theorem exists_null_curve (u : OctC) (hu : u ≠ 0) (hn : octCNorm u = 0) :
    ∃ f : ℂ → OctC, Continuous f ∧ f 0 = u ∧ (∀ t, octCNorm (f t) = 0) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), (f t).1.det ≠ 0 := by
  obtain ⟨a, b⟩ := u
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun h => hu (Prod.ext h hb)
    have had : a.det = 0 := by simpa [octCNorm, hb] using hn
    obtain ⟨i, j, hij⟩ := exists_adjugate_entry_ne_zero a ha
    let f : ℂ → OctC := fun t =>
      (a + (-(t ^ 2) / a.adjugate j i) • Matrix.single i j (1 : ℂ), t • (1 : M2))
    have hdet (t : ℂ) : (f t).1.det = -(t ^ 2) := by
      rw [show (f t).1 = _ from rfl, det_add_smul_single, had, zero_add,
        div_mul_cancel₀ _ hij]
    refine ⟨f, by unfold f; fun_prop, by simp [f, hb], fun t => ?_, ?_⟩
    · rw [octCNorm, hdet]
      simp [f]
    · filter_upwards [self_mem_nhdsWithin (s := {0}ᶜ) (a := (0 : ℂ))] with t ht
      rw [hdet]
      exact neg_ne_zero.mpr (pow_ne_zero 2 ht)
  · obtain ⟨i, j, hij⟩ := exists_adjugate_entry_ne_zero b hb
    let f : ℂ → OctC := fun t =>
      (a + t • (1 : M2), b + ((-(a + t • (1 : M2)).det - b.det) / b.adjugate j i) •
        Matrix.single i j (1 : ℂ))
    have heq : -a.det - b.det = 0 := by
      have hsum : a.det + b.det = 0 := hn
      linear_combination -hsum
    refine ⟨f, by unfold f; fun_prop, by simp [f, heq], fun t => ?_, ?_⟩
    · change (a + t • (1 : M2)).det +
        (b + ((-(a + t • (1 : M2)).det - b.det) / b.adjugate j i) •
          Matrix.single i j (1 : ℂ)).det = 0
      rw [det_add_smul_single, div_mul_cancel₀ _ hij]
      ring
    · exact eventually_det_add_smul_ne_zero a 1 (by simp)

end QuantumLoops.SquareClosure
