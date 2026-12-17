/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Variable.Triple
public import QuantumLoops.Model.Fourier

/-! The real Albert determinant identification for any isometric triple. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators InnerProductSpace
open Challenge.EntangledLoops QuantumLoops.Isotopy QuantumLoops.Measure

namespace QuantumLoops.Variable

@[simp] theorem octConj_octConj (x : Octonion) : octConj (octConj x) = x := by
  ext <;> simp [octConj]

@[simp] theorem octNormSq_octConj (x : Octonion) : octNormSq (octConj x) = octNormSq x := by
  simp [octNormSq, octConj]

def octConjEquiv : Octonion ≃ₗ[ℝ] Octonion where
  toFun := octConj
  invFun := octConj
  left_inv := octConj_octConj
  right_inv := octConj_octConj
  map_add' a b := by simp [octConj, star_add, add_comm]
  map_smul' r a := by simp [octConj]

/-- The upper entries are in positions 01, 02, and 12, with the conjugations of the Fourier model. -/
def rotateSlot (T : IsometricTriple) (i : Fin 3) : Octonion ≃ₗ[ℝ] Octonion :=
  ![T.B, (octConjEquiv.trans T.A).trans octConjEquiv, (octConjEquiv.trans T.C).trans octConjEquiv] i

def rotateOffDiagonal (T : IsometricTriple) : (Fin 3 → Octonion) ≃ₗ[ℝ] (Fin 3 → Octonion) where
  toFun a i := rotateSlot T i (a i)
  invFun a i := (rotateSlot T i).symm (a i)
  left_inv a := by funext i; exact (rotateSlot T i).symm_apply_apply (a i)
  right_inv a := by funext i; exact (rotateSlot T i).apply_symm_apply (a i)
  map_add' a b := by funext i; exact (rotateSlot T i).map_add (a i) (b i)
  map_smul' r a := by funext i; exact (rotateSlot T i).map_smul r (a i)

/-- Change the three octonion coordinates while keeping the diagonal fixed. -/
def rotateHermitian (T : IsometricTriple) : Hermitian3 ≃ₗ[ℝ] Hermitian3 :=
  LinearEquiv.prodCongr (LinearEquiv.refl ℝ (Fin 3 → ℝ)) (rotateOffDiagonal T)

theorem rotateHermitian_apply (T : IsometricTriple) (a : Hermitian3) :
    rotateHermitian T a =
      (a.1, ![T.B (a.2 0), octConj (T.A (octConj (a.2 1))), octConj (T.C (octConj (a.2 2)))]) := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> rfl

@[simp] theorem rotateHermitian_fst (T : IsometricTriple) (a : Hermitian3) :
    (rotateHermitian T a).1 = a.1 := rfl

theorem rotateHermitian_diagonal (T : IsometricTriple) (d : Fin 3 → ℝ) :
    rotateHermitian T (d, 0) = (d, 0) := by
  rw [rotateHermitian_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  have hz : octConj (0 : Octonion) = 0 := by simp [octConj]
  fin_cases i <;> simp only [Pi.zero_apply, hz, map_zero] <;> rfl

theorem rotateHermitian_one (T : IsometricTriple) : rotateHermitian T hermitianOne = hermitianOne :=
  rotateHermitian_diagonal T _

theorem rotateHermitian_trace (T : IsometricTriple) (a : Hermitian3) :
    jordanTrace (rotateHermitian T a) = jordanTrace a := rfl

private theorem octPair_from_norm (a b : Octonion) :
    2 * (octMul a (octConj b)).1.re = octNormSq (a + b) - octNormSq a - octNormSq b := by
  simp [octMul, octConj, octNormSq, Quaternion.normSq_def']
  ring

private theorem octPair_preserved (f : Octonion ≃ₗ[ℝ] Octonion)
    (hf : ∀ a, octNormSq (f a) = octNormSq a) (a b : Octonion) :
    (octMul (f a) (octConj (f b))).1.re = (octMul a (octConj b)).1.re := by
  have h := octPair_from_norm (f a) (f b)
  rw [← map_add, hf, hf, hf, ← octPair_from_norm] at h
  linarith

private theorem octTriple_cycle (a b c : Octonion) :
    (octMul (octMul b (octConj c)) a).1.re = (octMul (octMul a b) (octConj c)).1.re := by
  simp [octMul, octConj]
  ring

private theorem rotateHermitian_cubic_term (T : IsometricTriple) (a : Hermitian3) :
    let b := rotateHermitian T a
    (octMul (octMul (b.2 0) (b.2 2)) (octConj (b.2 1))).1.re =
      (octMul (octMul (a.2 0) (a.2 2)) (octConj (a.2 1))).1.re := by
  have h := octPair_preserved T.C T.norm_C (octMul (octConj (a.2 1)) (a.2 0)) (octConj (a.2 2))
  rw [← T.mul] at h
  rw [← octTriple_cycle, ← octTriple_cycle, octConj_octConj] at h
  dsimp only
  simpa only [rotateHermitian_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, octConj_octConj] using h

theorem rotateHermitian_norm_entry (T : IsometricTriple) (a : Hermitian3) (i : Fin 3) :
    octNormSq ((rotateHermitian T a).2 i) = octNormSq (a.2 i) := by
  rw [rotateHermitian_apply]
  fin_cases i <;> simp [T.norm_A, T.norm_B, T.norm_C]

theorem rotateHermitian_det (T : IsometricTriple) (a : Hermitian3) :
    albertDet (rotateHermitian T a) = albertDet a := by
  unfold albertDet
  rw [rotateHermitian_cubic_term]
  simp only [rotateHermitian_fst, rotateHermitian_norm_entry]

private theorem trace_jordanSq (a : Hermitian3) :
    jordanTrace (jordanMul a a) = (∑ i, a.1 i ^ 2) + 2 * ∑ i, octNormSq (a.2 i) := by
  simp [jordanTrace, jordanMul, octMatrixMul, hermitianMatrix, octScalar, octMul, octConj,
    Fin.sum_univ_three, octNormSq, Quaternion.normSq_def', pow_two]
  ring

theorem rotateHermitian_self_pairing (T : IsometricTriple) (a : Hermitian3) :
    jordanTrace (jordanMul (rotateHermitian T a) (rotateHermitian T a)) = jordanTrace (jordanMul a a) := by
  rw [trace_jordanSq, trace_jordanSq]
  simp only [rotateHermitian_fst, rotateHermitian_norm_entry]

theorem rotateHermitian_norm (T : IsometricTriple) (a : Hermitian3) :
    ‖albertCoord (rotateHermitian T a)‖ = ‖albertCoord a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_albertCoord, inner_albertCoord,
    rotateHermitian_self_pairing]

/-- The compact Fourier model in the octonion coordinates selected by the triple. -/
def thetaReal (T : IsometricTriple) (x : Space 3 3) : Hermitian3 :=
  rotateHermitian T (Model.thetaReal x)

theorem thetaReal_apply (T : IsometricTriple) (x : Space 3 3) :
    thetaReal T x = (fun s => (Waves.alpha x s).re,
      ![T.B (leftInput (Waves.U x 2)), octConj (T.A (rightInput (Waves.U x 1))),
        octConj (T.C (output (Waves.U x 0)))]) := by
  rw [thetaReal, rotateHermitian_apply, Model.thetaReal]
  simp

theorem thetaReal_det (T : IsometricTriple) {x : Space 3 3} (hx : x ∈ Jset) :
    (albertDet (thetaReal T x) : ℂ) = Ncubic x := by
  rw [thetaReal, rotateHermitian_det, Model.thetaReal_det hx]

theorem thetaReal_norm (T : IsometricTriple) {x : Space 3 3} (hx : x ∈ Jset) :
    ‖albertCoord (thetaReal T x)‖ = ‖x‖ := by
  rw [thetaReal, rotateHermitian_norm, Model.thetaReal_norm hx]

theorem thetaReal_trace (T : IsometricTriple) {x : Space 3 3} (hx : x ∈ Jset) :
    (jordanTrace (thetaReal T x) : ℂ) = ⟪one, x⟫_ℂ := by
  rw [thetaReal, rotateHermitian_trace, Model.thetaReal_trace hx]

theorem thetaReal_one (T : IsometricTriple) : thetaReal T one = hermitianOne := by
  rw [thetaReal, Model.thetaReal_one, rotateHermitian_one]

theorem thetaReal_pPhase (T : IsometricTriple) (s : Fin 3) :
    thetaReal T (Waves.pPhase s) = (fun t => if t = s then 1 else 0, fun _ => 0) := by
  rw [thetaReal, Model.thetaReal_pPhase]
  exact rotateHermitian_diagonal T _

def thetaRealLinear (T : IsometricTriple) : Space 3 3 →ₗ[ℝ] Hermitian3 :=
  (rotateHermitian T).toLinearMap.comp Model.thetaRealLinear

theorem thetaReal_bijOn (T : IsometricTriple) : Set.BijOn (thetaReal T) Jset Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro x hx y hy h
    exact Model.thetaReal_bijOn.injOn hx hy ((rotateHermitian T).injective h)
  · intro a _
    obtain ⟨x, hx, he⟩ := Model.thetaReal_bijOn.surjOn (Set.mem_univ ((rotateHermitian T).symm a))
    exact ⟨x, hx, by rw [thetaReal, he, LinearEquiv.apply_symm_apply]⟩

end QuantumLoops.Variable
