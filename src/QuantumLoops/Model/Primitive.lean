/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EntangledLoops.Definitions
public import Bridge.Atoms

/-! # Primitive idempotents of the real Albert algebra -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Challenge.EntangledLoops

namespace QuantumLoops.Model

/-- A primitive idempotent has no decomposition as a sum of two nonzero
orthogonal idempotents. Orthogonality is zero Jordan product. -/
def IsPrimitiveIdempotent (p : Hermitian3) : Prop :=
  jordanMul p p = p ∧ p ≠ 0 ∧
    ¬ ∃ q r : Hermitian3, jordanMul q q = q ∧ jordanMul r r = r ∧ q ≠ 0 ∧ r ≠ 0 ∧
      jordanMul q r = 0 ∧ p = q + r

private theorem hermitianMatrix_eq (x : Hermitian3) :
    hermitianMatrix x = AlbertChallenge.albertMatrix x := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem jordanMul_eq (x y : Hermitian3) :
    jordanMul x y = AlbertChallenge.jordanMul x y := by
  unfold jordanMul AlbertChallenge.jordanMul
  rw [hermitianMatrix_eq, hermitianMatrix_eq]
  simp only [AlbertChallenge.albertCoordinates, AlbertChallenge.octRe]
  apply Prod.ext
  · funext i
    rfl
  · funext i
    fin_cases i <;> rfl

private def toSequential (p : Hermitian3) : AlbertChallenge.Albert := p

private theorem toSequential_inj (p q : Hermitian3) : toSequential p = toSequential q ↔ p = q :=
  Iff.rfl

private theorem toSequential_ne (p q : Hermitian3) : toSequential p ≠ toSequential q ↔ p ≠ q :=
  not_congr (toSequential_inj p q)

private theorem toSequential_surj : Function.Surjective toSequential :=
  fun p => ⟨p, rfl⟩

private theorem toSequential_zero : toSequential 0 = 0 := rfl

private theorem toSequential_add (p q : Hermitian3) :
    toSequential (p + q) = toSequential p + toSequential q := rfl

private theorem toSequential_mul (p q : Hermitian3) :
    AlbertChallenge.jordanMul (toSequential p) (toSequential q) = toSequential (jordanMul p q) :=
  (jordanMul_eq p q).symm

private theorem toSequential_trace (p : Hermitian3) :
    AlbertChallenge.albertTrace (toSequential p) = jordanTrace p := rfl

/-- In compact `H₃(𝕆)`, primitive idempotents are exactly the
idempotents of trace one. The package albert-sequential-measurements proves primitivity from
diagonalization and splitting of diagonal idempotents. The coordinate comparison above identifies
the Jordan products used in its theorem and in the triangle model. -/
theorem primitive_idempotent_iff_trace_one (p : Hermitian3) :
    IsPrimitiveIdempotent p ↔ jordanMul p p = p ∧ jordanTrace p = 1 := by
  have h := (AlbertChallenge.Bridge.isAtom_iff_primitive_bridge (toSequential p)).symm
  rw [toSequential_surj.exists₂ (p := fun q r =>
    AlbertChallenge.jordanMul q q = q ∧ AlbertChallenge.jordanMul r r = r ∧ q ≠ 0 ∧
      r ≠ 0 ∧ AlbertChallenge.jordanMul q r = 0 ∧ toSequential p = q + r)] at h
  simpa only [IsPrimitiveIdempotent, AlbertChallenge.IsAtom, toSequential_mul,
    ← toSequential_zero, ← toSequential_add, toSequential_inj, toSequential_ne, toSequential_trace] using h

end QuantumLoops.Model
