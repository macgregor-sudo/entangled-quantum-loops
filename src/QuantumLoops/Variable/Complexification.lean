/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Variable.Triple
public import QuantumLoops.Isotopy.Linear
public import QuantumLoops.SquareClosure.SpinorKernel

/-! Extension of compact octonion isometries to their complex coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open Challenge.EntangledLoops QuantumLoops.Measure QuantumLoops.Isotopy QuantumLoops.Square

namespace QuantumLoops.Variable

abbrev RealCoords := Fin 8 → ℝ

/-- Real quaternion-pair components in the basis used by `octOf`. -/
def realCoords : Octonion ≃ₗ[ℝ] RealCoords where
  toFun a := ![a.1.re, a.1.imI, a.1.imJ, a.1.imK, a.2.re, a.2.imI, a.2.imJ, a.2.imK]
  invFun a := (⟨a 0, a 1, a 2, a 3⟩, ⟨a 4, a 5, a 6, a 7⟩)
  left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl
  right_inv a := by funext k; fin_cases k <;> rfl
  map_add' a b := by funext k; fin_cases k <;> rfl
  map_smul' c a := by funext k; fin_cases k <;> rfl

theorem octNormSq_realCoords (a : Octonion) : ∑ k, realCoords a k ^ 2 = octNormSq a := by
  simp [realCoords, octNormSq, Quaternion.normSq_def', Fin.sum_univ_eight]
  ring

theorem octEmbedding_eq_octOf (a : Octonion) :
    octEmbedding a = octOf (fun k => (realCoords a k : ℂ)) := by
  rfl

def coordRe (a : Coords) : RealCoords := fun k => (a k).re

def coordIm (a : Coords) : RealCoords := fun k => (a k).im

theorem coords_ext {a b : Coords} (hr : coordRe a = coordRe b) (hi : coordIm a = coordIm b) :
    a = b := by
  funext k
  exact Complex.ext (congrFun hr k) (congrFun hi k)

/-- A real matrix acts on the real and imaginary parts of each coordinate. -/
def extendCoordsL (f : RealCoords →ₗ[ℝ] RealCoords) : Coords →ₗ[ℂ] Coords where
  toFun a k := (f (coordRe a) k : ℂ) + (f (coordIm a) k : ℂ) * Complex.I
  map_add' a b := by
    have hr : coordRe (a + b) = coordRe a + coordRe b := rfl
    have hi : coordIm (a + b) = coordIm a + coordIm b := rfl
    funext k
    change (f (coordRe (a + b)) k : ℂ) + (f (coordIm (a + b)) k : ℂ) * Complex.I =
      ((f (coordRe a) k : ℂ) + (f (coordIm a) k : ℂ) * Complex.I) +
      ((f (coordRe b) k : ℂ) + (f (coordIm b) k : ℂ) * Complex.I)
    rw [hr, hi, map_add, map_add]
    simp only [Pi.add_apply]
    push_cast
    ring
  map_smul' c a := by
    have hr : coordRe (c • a) = c.re • coordRe a - c.im • coordIm a := by
      funext k
      exact Complex.mul_re c (a k)
    have hi : coordIm (c • a) = c.re • coordIm a + c.im • coordRe a := by
      funext k
      exact Complex.mul_im c (a k)
    funext k
    change (f (coordRe (c • a)) k : ℂ) + (f (coordIm (c • a)) k : ℂ) * Complex.I =
      c * ((f (coordRe a) k : ℂ) + (f (coordIm a) k : ℂ) * Complex.I)
    rw [hr, hi, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

@[simp] theorem coordRe_extendCoordsL (f : RealCoords →ₗ[ℝ] RealCoords) (a : Coords) :
    coordRe (extendCoordsL f a) = f (coordRe a) := by
  funext k
  simp [coordRe, extendCoordsL, Complex.mul_re]

@[simp] theorem coordIm_extendCoordsL (f : RealCoords →ₗ[ℝ] RealCoords) (a : Coords) :
    coordIm (extendCoordsL f a) = f (coordIm a) := by
  funext k
  simp [coordIm, extendCoordsL, Complex.mul_im]

def extendCoords (f : RealCoords ≃ₗ[ℝ] RealCoords) : Coords ≃ₗ[ℂ] Coords :=
  { extendCoordsL f.toLinearMap with
    invFun := extendCoordsL f.symm.toLinearMap
    left_inv a := by apply coords_ext <;> simp
    right_inv a := by apply coords_ext <;> simp }

theorem extendCoords_ofReal (f : RealCoords ≃ₗ[ℝ] RealCoords) (a : RealCoords) :
    extendCoords f (fun k => (a k : ℂ)) = fun k => (f a k : ℂ) := by
  have hr : coordRe (fun k => (a k : ℂ)) = a := by funext k; simp [coordRe]
  have hi : coordIm (fun k => (a k : ℂ)) = 0 := by funext k; simp [coordIm]
  funext k
  change ((f (coordRe (fun j => (a j : ℂ))) k : ℝ) : ℂ) +
    (f (coordIm (fun j => (a j : ℂ))) k : ℂ) * Complex.I = (f a k : ℂ)
  simp [hr, hi]

def inRealCoords (f : Octonion ≃ₗ[ℝ] Octonion) : RealCoords ≃ₗ[ℝ] RealCoords :=
  (realCoords.symm.trans f).trans realCoords

/-- The complex-linear extension on pairs of two-by-two complex matrices. -/
def extendOct (f : Octonion ≃ₗ[ℝ] Octonion) : OctC ≃ₗ[ℂ] OctC :=
  (octOfEquiv.symm.trans (extendCoords (inRealCoords f))).trans octOfEquiv

theorem extendOct_octOf (f : Octonion ≃ₗ[ℝ] Octonion) (a : Coords) :
    extendOct f (octOf a) = octOf (extendCoords (inRealCoords f) a) := by
  change _ = octOfEquiv _
  rw [extendOct]
  change octOfEquiv (extendCoords (inRealCoords f) (octOfEquiv.symm (octOfEquiv a))) = _
  simp

@[simp] theorem extendOct_octEmbedding (f : Octonion ≃ₗ[ℝ] Octonion) (a : Octonion) :
    extendOct f (octEmbedding a) = octEmbedding (f a) := by
  rw [octEmbedding_eq_octOf, extendOct_octOf, extendCoords_ofReal, octEmbedding_eq_octOf]
  simp [inRealCoords]

theorem exists_real_imag (u : OctC) :
    ∃ a b : Octonion, u = octEmbedding a + Complex.I • octEmbedding b := by
  obtain ⟨z, rfl⟩ := octOf_surjective u
  refine ⟨realCoords.symm (coordRe z), realCoords.symm (coordIm z), ?_⟩
  simp only [octEmbedding_eq_octOf, LinearEquiv.apply_symm_apply]
  change octOfEquiv z = octOfEquiv _ + Complex.I • octOfEquiv _
  rw [← map_smul, ← map_add]
  congr 1
  funext k
  change z k = ((z k).re : ℂ) + Complex.I * (z k).im
  simpa [mul_comm] using (Complex.re_add_im (z k)).symm

theorem extendOct_mul (T : IsometricTriple) (u v : OctC) :
    octCMul (extendOct T.A u) (extendOct T.B v) = extendOct T.C (octCMul u v) := by
  obtain ⟨a, b, rfl⟩ := exists_real_imag u
  obtain ⟨c, d, rfl⟩ := exists_real_imag v
  simp only [map_add, map_smul, extendOct_octEmbedding, SquareClosure.octCMul_add_left,
    SquareClosure.octCMul_add_right, SquareClosure.octCMul_smul_left,
    SquareClosure.octCMul_smul_right, ← octEmbedding_mul, T.mul]

end QuantumLoops.Variable
