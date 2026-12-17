/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Isotopy.ProductC

/-! The product identification as three complex linear equivalences. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Challenge.EntangledLoops
open QuantumLoops.Waves QuantumLoops.Square
open scoped Matrix

namespace QuantumLoops.Isotopy

/-- A complex trace-zero mode. -/
def traceZero : Submodule ℂ Mat3 where
  carrier := {A | A.trace = 0}
  zero_mem' := Matrix.trace_zero _ _
  add_mem' {A B} hA hB := by
    change A.trace = 0 at hA
    change B.trace = 0 at hB
    change (A + B).trace = 0
    rw [Matrix.trace_add, hA, hB, add_zero]
  smul_mem' c A hA := by
    change A.trace = 0 at hA
    change (c • A).trace = 0
    rw [Matrix.trace_smul, hA, smul_zero]

def coordsLinear : traceZero →ₗ[ℂ] Coords where
  toFun A := coords A
  map_add' A B := by
    funext k
    fin_cases k <;> simp [coords, Matrix.add_apply] <;> ring
  map_smul' c A := by
    funext k
    fin_cases k <;> simp [coords, Matrix.smul_apply] <;> ring

def octOfLinear : Coords →ₗ[ℂ] OctC where
  toFun := octOf
  map_add' a b := by
    apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [octOf, quatMatrix, Pi.add_apply] <;> ring
  map_smul' c a := by
    apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [octOf, quatMatrix, Pi.smul_apply] <;> ring

def twistLinear (s : ℂ) : Coords →ₗ[ℂ] Coords where
  toFun := twist s
  map_add' a b := by
    funext k
    fin_cases k <;> simp [twist, Pi.add_apply] <;> ring
  map_smul' c a := by
    funext k
    fin_cases k <;> simp [twist, Pi.smul_apply] <;> ring

def coordsEquiv : traceZero ≃ₗ[ℂ] Coords :=
  LinearEquiv.ofBijective coordsLinear ⟨by
    intro A B hab
    change coords (A : Mat3) = coords (B : Mat3) at hab
    apply Subtype.ext
    rw [← matrixOf_coords _ A.property, ← matrixOf_coords _ B.property, hab],
    fun a => ⟨⟨matrixOf a, matrixOf_trace a⟩, coords_matrixOf a⟩⟩

def octOfEquiv : Coords ≃ₗ[ℂ] OctC :=
  LinearEquiv.ofBijective octOfLinear ⟨octOf_injective, octOf_surjective⟩

def twistEquiv (s : ℂ) (hs : s ^ 2 = 3) : Coords ≃ₗ[ℂ] Coords :=
  LinearEquiv.ofBijective (twistLinear s) <| Function.bijective_iff_has_inverse.mpr
    ⟨twist (-s), twist_inv s hs, fun a => by
      change twist s (twist (-s) a) = a
      simpa only [neg_neg] using twist_inv (-s) (by rw [neg_sq, hs]) a⟩

/-- Output factor of the complex-linear identification. -/
def outputEquivC : traceZero ≃ₗ[ℂ] OctC := LinearEquiv.trans coordsEquiv octOfEquiv

/-- First input factor of the complex-linear identification. -/
def rightInputEquivC : traceZero ≃ₗ[ℂ] OctC :=
  LinearEquiv.trans coordsEquiv (LinearEquiv.trans (twistEquiv sqrt3 Waves.sqrt3_sq) octOfEquiv)

/-- Second input factor of the complex-linear identification. -/
def leftInputEquivC : traceZero ≃ₗ[ℂ] OctC :=
  LinearEquiv.trans coordsEquiv
    (LinearEquiv.trans (twistEquiv (-sqrt3) (by rw [neg_sq, Waves.sqrt3_sq])) octOfEquiv)

@[simp] theorem outputEquivC_apply (A : traceZero) : outputEquivC A = outputC A := rfl

@[simp] theorem rightInputEquivC_apply (A : traceZero) : rightInputEquivC A = rightInputC A := by
  change octOf (twist sqrt3 (coords A)) = rightInputC A
  have hA := matrixOf_coords _ A.property
  exact (rightInputC_matrixOf (coords A)).symm.trans (congrArg rightInputC hA)

@[simp] theorem leftInputEquivC_apply (A : traceZero) : leftInputEquivC A = leftInputC A := by
  change octOf (twist (-sqrt3) (coords A)) = leftInputC A
  have hA := matrixOf_coords _ A.property
  exact (leftInputC_matrixOf (coords A)).symm.trans (congrArg leftInputC hA)

end QuantumLoops.Isotopy
