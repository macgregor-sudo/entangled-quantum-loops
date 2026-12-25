/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Cubic.Diagonal
public import QuantumLoops.Model.Characteristic
public import QuantumLoops.Measure.Transport

@[expose] public section
noncomputable section
open scoped InnerProductSpace Matrix
open Challenge.EntangledLoops QuantumLoops.Waves

namespace QuantumLoops.Cubic

/-- The real form of the Fourier model is exactly the fixed space of the involution. -/
theorem tauMap_eq_self_iff_fourier (x : Space 3 3) :
    tauMap x = x ↔ (∀ s, star (alpha x s) = alpha x s) ∧ (∀ s, (U x s).IsHermitian) := by
  constructor
  · intro hx
    have hm (s : Fin 3) : (mode x s)ᴴ = mode x s := by rw [← mode_tauMap, hx]
    have ht (s : Fin 3) : star (mode x s).trace = (mode x s).trace := by
      rw [← Matrix.trace_conjTranspose, hm]
    refine ⟨fun s => by simp [alpha, ht], fun s => ?_⟩
    change (U x s)ᴴ = U x s
    simp [U, traceless, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hm, ht]
  · rintro ⟨ha, hu⟩
    have hm : mode (tauMap x) = mode x := by
      funext s
      rw [mode_tauMap, mode_eq_split]
      simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, ha, (hu s).eq]
    exact (ofModes_mode _).symm.trans ((congrArg ofModes hm).trans (ofModes_mode _))

/-- The Fréchet differential is covariant under a cubic symmetry and a scalar phase. -/
theorem fderiv_phase_covariant (c : ℂ) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3)
    (hg : g ∈ compactE6) (x y : Space 3 3) :
    fderiv ℂ Ncubic (c • g x) (c • g y) = c ^ 3 * fderiv ℂ Ncubic x y := by
  simp only [(Model.hasFDerivAt_Ncubic _).fderiv, Model.cubicDifferential_apply]
  have h1 := Triangle.hasDerivAt_Ncubic (c • g x) (c • g y)
  have h2 := (Triangle.hasDerivAt_Ncubic x y).const_mul (c ^ 3)
  have he : (fun t : ℂ => Ncubic (c • g x + t • c • g y)) = fun t => c ^ 3 * Ncubic (x + t • y) := by
    funext t
    rw [smul_comm t c, ← smul_add, ← map_smul, ← map_add, Measure.Ncubic_smul, hg]
  rw [he] at h1
  exact h1.unique h2

/-- The squared operator norm of the cubic derivative equals the squared Hilbert
norm of the sharp map in the particular complexified Albert model. -/
theorem fderiv_norm_sq_albertAdjoint (x : Space 3 3) :
    ‖fderiv ℂ Ncubic x‖ ^ 2 = (Measure.complexAlbertInner
      (Model.albertAdjoint (Model.thetaComplex x)) (Model.albertAdjoint (Model.thetaComplex x))).re := by
  rw [(Model.hasFDerivAt_Ncubic x).fderiv, Model.cubicDifferential_norm, ← Model.thetaComplex_sharp,
    Model.thetaComplex_inner, ← Measure.norm_sharpMap]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (sharpMap x)).symm

end QuantumLoops.Cubic
