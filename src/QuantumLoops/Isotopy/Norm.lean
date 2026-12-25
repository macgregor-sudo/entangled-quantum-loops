/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.AlbertCoordinates

/-!
# The octonion norm is determined by multiplication

A nonscalar octonion determines the two coefficients of the quadratic equation
it satisfies. An algebra isomorphism preserves these coefficients. On scalars
the conclusion follows because the map preserves the identity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Challenge.EntangledLoops QuantumLoops.Measure

namespace QuantumLoops.Isotopy

private theorem unit_mul (x : Octonion) : octMul (octScalar 1) x = x := by
  simp [octMul, octScalar]

private theorem mul_unit (x : Octonion) : octMul x (octScalar 1) = x := by
  simp [octMul, octScalar]

private theorem oct_square (x : Octonion) :
    octMul x x = (2 * x.1.re) • x - octNormSq x • octScalar 1 := by
  ext <;> simp [octMul, octNormSq, octScalar, Quaternion.normSq_def'] <;> ring

theorem oct_equiv_unit (f : Octonion ≃ₗ[ℝ] Octonion)
    (hm : ∀ x y, f (octMul x y) = octMul (f x) (f y)) :
    f (octScalar 1) = octScalar 1 := by
  obtain ⟨y, hy⟩ := f.surjective (octScalar 1)
  calc
    f (octScalar 1) = octMul (f (octScalar 1)) (octScalar 1) := (mul_unit _).symm
    _ = f (octMul (octScalar 1) y) := by rw [hm, hy]
    _ = octScalar 1 := by rw [unit_mul, hy]

/-- A real algebra isomorphism of the octonions preserves the octonion norm. -/
theorem octNormSq_equiv (f : Octonion ≃ₗ[ℝ] Octonion)
    (hm : ∀ x y, f (octMul x y) = octMul (f x) (f y)) (x : Octonion) :
    octNormSq (f x) = octNormSq x := by
  have h1 := oct_equiv_unit f hm
  have h := hm x x
  rw [oct_square, oct_square, map_sub, map_smul, map_smul, h1] at h
  by_cases hr : 2 * x.1.re = 2 * (f x).1.re
  · rw [hr] at h
    have hs := (sub_right_inj.mp h).symm
    simpa [octScalar] using congrArg (fun z : Octonion => z.1.re) hs
  · have hs : (2 * x.1.re - 2 * (f x).1.re) • f x =
        (octNormSq x - octNormSq (f x)) • octScalar 1 := by
      rw [sub_smul, sub_smul]
      rw [← sub_eq_zero]
      rw [show (2 * x.1.re) • f x - (2 * (f x).1.re) • f x -
          (octNormSq x • octScalar 1 - octNormSq (f x) • octScalar 1) =
          ((2 * x.1.re) • f x - octNormSq x • octScalar 1) -
          ((2 * (f x).1.re) • f x - octNormSq (f x) • octScalar 1) by abel, h, sub_self]
    obtain ⟨r, hfx⟩ : ∃ r : ℝ, f x = r • octScalar 1 := by
      refine ⟨(2 * x.1.re - 2 * (f x).1.re)⁻¹ * (octNormSq x - octNormSq (f x)), ?_⟩
      rw [mul_smul, ← hs, inv_smul_smul₀ (sub_ne_zero.mpr hr)]
    have hx : x = r • octScalar 1 := f.injective (by rw [map_smul, h1, hfx])
    exact congrArg octNormSq (hfx.trans hx.symm)

end QuantumLoops.Isotopy
