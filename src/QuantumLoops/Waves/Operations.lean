/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EntangledLoops.Definitions
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Fourier coefficients and the Okubo product on the three-link matrix space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix
open Challenge.EntangledLoops

namespace QuantumLoops.Waves

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

def sqrt3 : ℂ := (Real.sqrt 3 : ℂ)

theorem sqrt3_sq : sqrt3 ^ 2 = 3 := by
  unfold sqrt3
  exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

theorem sqrt3_ne_zero : sqrt3 ≠ 0 := by
  intro hz
  have hw := sqrt3_sq
  rw [hz] at hw
  norm_num at hw

@[simp] theorem star_sqrt3 : star sqrt3 = sqrt3 := by
  simp [sqrt3]

/-- The primitive cube root with positive imaginary part. -/
def omega : ℂ := (-1 + sqrt3 * Complex.I) / 2

theorem omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  have hI := Complex.I_sq
  unfold omega
  linear_combination (Complex.I ^ 2 / 4) * sqrt3_sq + (3 / 4 : ℂ) * hI

theorem omega_cube : omega ^ 3 = 1 := by
  linear_combination (omega - 1) * omega_sq_add_omega_add_one

theorem omega_ne_one : omega ≠ 1 := by
  intro h
  have h' := omega_sq_add_omega_add_one
  rw [h] at h'
  norm_num at h'

theorem omega_isPrimitiveRoot : IsPrimitiveRoot omega 3 := by
  rw [IsPrimitiveRoot.iff_orderOf]
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact orderOf_eq_prime omega_cube omega_ne_one

theorem omega_eq_exp : omega = Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I) := by
  rw [show (2 * Real.pi / 3 : ℂ) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, omega, sqrt3]
  push_cast
  ring

@[simp] theorem star_omega : star omega = omega ^ 2 := by
  rw [omega, star_div₀, star_add, star_neg, star_one, star_mul, star_sqrt3]
  change (-1 + (star Complex.I) * sqrt3) / star (2 : ℂ) = _
  simp only [Complex.star_def, Complex.conj_I, map_ofNat]
  have hI := Complex.I_sq
  linear_combination -(Complex.I ^ 2 / 4) * sqrt3_sq - (3 / 4 : ℂ) * hI

theorem one_sub_omega_sq_div_sqrt3 : (1 - omega ^ 2) / sqrt3 = (sqrt3 + Complex.I) / 2 := by
  apply (div_eq_iff sqrt3_ne_zero).2
  have hI := Complex.I_sq
  unfold omega
  linear_combination (-(Complex.I ^ 2) / 4 - 1 / 2) * sqrt3_sq - (3 / 4 : ℂ) * hI

theorem sixth_root_eq_exp :
    (sqrt3 + Complex.I) / 2 = Complex.exp ((Real.pi / 6 : ℂ) * Complex.I) := by
  rw [show (Real.pi / 6 : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) by push_cast; rfl,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_six,
    Real.sin_pi_div_six, sqrt3]
  push_cast
  ring

theorem inverse_sixth_root_eq_exp :
    (sqrt3 - Complex.I) / 2 = Complex.exp (-(Real.pi / 6 : ℂ) * Complex.I) := by
  rw [show (Real.pi / 6 : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) by push_cast; rfl,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six, sqrt3]
  push_cast
  ring

theorem one_sub_omega_div_sqrt3 : (1 - omega) / sqrt3 = (sqrt3 - Complex.I) / 2 := by
  apply (div_eq_iff sqrt3_ne_zero).2
  unfold omega
  linear_combination -(1 / 2 : ℂ) * sqrt3_sq

/-- The Fourier phase `ω^(j s)` in link row `j` and mode column `s`. -/
def phase (j s : Fin 3) : ℂ := (![![1, 1, 1], ![1, omega, omega ^ 2],
  ![1, omega ^ 2, omega]] : Fin 3 → Fin 3 → ℂ) j s

/-- The normalized discrete Fourier transform on the link blocks. -/
def mode (x : Space 3 3) (s : Fin 3) : Mat3 :=
  sqrt3⁻¹ • ∑ j, star (phase j s) • block x j

/-- The inverse Fourier sum sending mode matrices to the three link blocks. -/
def ofModes (M : Fin 3 → Mat3) : Space 3 3 :=
  ofBlocks fun j => sqrt3⁻¹ • ∑ s, phase j s • M s

@[simp] theorem block_ofModes (M : Fin 3 → Mat3) (j : Fin 3) :
    block (ofModes M) j = sqrt3⁻¹ • ∑ s, phase j s • M s := rfl

/-- Orthogonal projection onto the trace-zero matrices in the Frobenius form. -/
def traceless (A : Mat3) : Mat3 := A - (A.trace / 3) • 1

/-- Coefficient of the unit Frobenius vector `I/√3` in Fourier mode `s`. -/
def alpha (x : Space 3 3) (s : Fin 3) : ℂ := (mode x s).trace / sqrt3

/-- The trace-zero part of Fourier mode `s`. -/
def U (x : Space 3 3) (s : Fin 3) : Mat3 := traceless (mode x s)

/-- The complex quadratic form on a trace-zero mode. -/
def nu (A : Mat3) : ℂ := (A * A).trace / 2

/-- Okubo multiplication in the Hermitian matrix convention of the Fourier coordinates. -/
def okubo (A B : Mat3) : Mat3 :=
  ((1 - omega ^ 2) / sqrt3) • traceless (A * B) +
  ((1 - omega) / sqrt3) • traceless (B * A)

theorem okubo_eq_coeff (A B : Mat3) :
    okubo A B = ((sqrt3 + Complex.I) / 2) • traceless (A * B) +
      ((sqrt3 - Complex.I) / 2) • traceless (B * A) := by
  rw [okubo, one_sub_omega_sq_div_sqrt3, one_sub_omega_div_sqrt3]

theorem okubo_eq_exponential (A B : Mat3) :
    okubo A B = Complex.exp ((Real.pi / 6 : ℂ) * Complex.I) • traceless (A * B) +
      Complex.exp (-(Real.pi / 6 : ℂ) * Complex.I) • traceless (B * A) := by
  rw [okubo_eq_coeff, sixth_root_eq_exp, inverse_sixth_root_eq_exp]

@[simp] theorem trace_one : (1 : Mat3).trace = 3 := by
  simp [Matrix.trace_one]

@[simp] theorem trace_traceless (A : Mat3) : (traceless A).trace = 0 := by
  rw [traceless, Matrix.trace_sub, Matrix.trace_smul, trace_one, smul_eq_mul]
  ring

@[simp] theorem trace_okubo (A B : Mat3) : (okubo A B).trace = 0 := by
  simp [okubo, Matrix.trace_add, Matrix.trace_smul]

theorem traceless_add (A B : Mat3) : traceless (A + B) = traceless A + traceless B := by
  rw [traceless, Matrix.trace_add, add_div, add_smul, traceless, traceless]
  abel

theorem traceless_smul (c : ℂ) (A : Mat3) : traceless (c • A) = c • traceless A := by
  rw [traceless, Matrix.trace_smul, smul_eq_mul, traceless, smul_sub, smul_smul, mul_div_assoc]

theorem traceless_eq_self (A : Mat3) (hA : A.trace = 0) : traceless A = A := by
  simp [traceless, hA]

end QuantumLoops.Waves
