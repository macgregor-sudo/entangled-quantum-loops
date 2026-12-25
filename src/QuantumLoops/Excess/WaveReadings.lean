/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Excess.Details
public import QuantumLoops.Waves.Identification
public import QuantumLoops.Cubic.Plane
public import QuantumLoops.Isotopy.Product

/-! The real mode coordinates, and the probabilities `R₊` and `R₋` in square coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix
open Challenge.EntangledLoops QuantumLoops.Waves QuantumLoops.Cubic QuantumLoops.Measure

namespace QuantumLoops.Excess

private theorem alpha_tauMap (x : Space 3 3) (s : Fin 3) :
    alpha (tauMap x) s = star (alpha x s) := by
  simp only [alpha, mode_tauMap, Matrix.trace_conjTranspose, star_div₀, star_sqrt3]

private theorem U_tauMap (x : Space 3 3) (s : Fin 3) :
    U (tauMap x) s = (U x s)ᴴ := by
  simp only [U, mode_tauMap, traceless, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, star_div₀, Matrix.trace_conjTranspose, star_ofNat]

theorem tau_fixed_iff_modes (x : Space 3 3) :
    tauMap x = x ↔ ∀ s : Fin 3, (alpha x s).im = 0 ∧ (U x s).IsHermitian := by
  constructor
  · intro h s
    refine ⟨Complex.conj_eq_iff_im.mp ?_, ?_⟩
    · change star (alpha x s) = alpha x s
      rw [← alpha_tauMap, h]
    · change (U x s)ᴴ = U x s
      rw [← U_tauMap, h]
  · intro h
    apply eq_of_fourier_coordinates <;> funext s
    · rw [alpha_tauMap]
      exact Complex.conj_eq_iff_im.mpr (h s).1
    · rw [U_tauMap]
      exact (h s).2

theorem square_readings_on_Tp (v : Tp) :
    Rplus p v = (16 / 45) * detectionProbability Pi10 (tangentToSquare v) ∧
      Rminus p v = (16 / 45) * detectionProbability Pi10 (tangentToSquare v) := by
  obtain ⟨hplus, hminus⟩ := readings_on_Tp v.2
  rw [hplus, hminus, rDet_tangentToSquare v]
  constructor <;> ring

/-- The traceless Hermitian matrices with real scalar multiplication. -/
def realTraceZero : Submodule ℝ Waves.Mat3 where
  carrier := {x | x.trace = 0 ∧ x.IsHermitian}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨htA, hA⟩ ⟨htB, hB⟩
    exact ⟨by rw [Matrix.trace_add, htA, htB, add_zero], hA.add hB⟩
  smul_mem' := by
    rintro r A ⟨htA, hA⟩
    have hr : r • A = (r : ℂ) • A := (algebraMap_smul ℂ r A).symm
    refine ⟨by rw [hr, Matrix.trace_smul, htA, smul_zero], ?_⟩
    rw [hr, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

/-- The explicitly chosen octonion coordinates give eight real coordinates on the traceless
Hermitian matrices. -/
def hermitianModeEquiv : realTraceZero ≃ₗ[ℝ] Octonion := by
  let F : realTraceZero →ₗ[ℝ] Octonion :=
    { toFun := fun A => Isotopy.output A.1
      map_add' := fun A B => Isotopy.output_add A.1 B.1
      map_smul' := fun c A => by
        change Isotopy.output (c • A.1) = c • Isotopy.output A.1
        rw [← algebraMap_smul ℂ c A.1]
        exact Isotopy.output_smul c A.1 }
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · intro A B h
    exact Subtype.ext (Isotopy.output_injOn A.2 B.2 h)
  · intro u
    obtain ⟨A, ht, hA, h⟩ := Isotopy.output_onto u
    exact ⟨⟨A, ht, hA⟩, h⟩

theorem finrank_realTraceZero : Module.finrank ℝ realTraceZero = 8 := by
  rw [hermitianModeEquiv.finrank_eq]
  simp [Module.finrank_prod, Quaternion.finrank_eq_four]

theorem frobSq_okubo_hermitian (A B : Waves.Mat3)
    (hA : A ∈ realTraceZero) (hB : B ∈ realTraceZero) :
    frobSq (okubo A B) = frobSq A * frobSq B / 2 := by
  have hA' : A.trace = 0 ∧ A.IsHermitian := hA
  have hB' : B.trace = 0 ∧ B.IsHermitian := hB
  have h := Isotopy.frob_eq_two_nu (okubo A B) (trace_okubo _ _)
    (Isotopy.okubo_isHermitian hA'.2 hB'.2)
  have ha := Isotopy.frob_eq_two_nu A hA'.1 hA'.2
  have hb := Isotopy.frob_eq_two_nu B hB'.1 hB'.2
  rw [nu_okubo _ _ hA'.1 hB'.1] at h
  change (frobSq (okubo A B) : ℂ) = 2 * (nu A * nu B) at h
  change (frobSq A : ℂ) = 2 * nu A at ha
  change (frobSq B : ℂ) = 2 * nu B at hb
  have hh : (frobSq (okubo A B) : ℂ) = (frobSq A : ℂ) * (frobSq B : ℂ) / 2 := by
    rw [ha, hb, h]
    ring
  exact_mod_cast hh

end QuantumLoops.Excess
