/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Cubic.LinkSymmetries
public import QuantumLoops.Model.Fourier
public import QuantumLoops.Measure.RealBase
public import QuantumLoops.Measure.Null
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
noncomputable section
open scoped BigOperators Matrix InnerProductSpace
open Challenge.EntangledLoops QuantumLoops.Waves QuantumLoops.Model QuantumLoops.Measure QuantumLoops.Measure.Null

namespace QuantumLoops.Cubic

/-- The diagonal vector in the orthonormal basis of the reference states `p₀, p₁, p₂` (`pPhase`). -/
def fourierDiagonal (l : Fin 3 → ℝ) : Space 3 3 := ∑ s, (l s : ℂ) • pPhase s

theorem thetaIsometry_pPhase (i : Fin 3) : thetaIsometry (pPhase i) = unitEl i := by
  rw [thetaIsometry_of_real (pPhase_mem_Jset i), thetaReal_pPhase]
  ext ⟨j, a, b⟩
  change albertCoord (fun t => if t = i then 1 else 0, fun _ => 0) (j, a, b) = unitEl i (j, a, b)
  rw [albertCoord_apply, unitEl, Core.ofBlocks_apply]
  fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases i <;>
    simp [titsBlockA, titsBlockB, titsHead, titsTail, Matrix.single, Matrix.conjTranspose_apply,
      Complex.ext_iff]

theorem thetaIsometry_fourierDiagonal (l : Fin 3 → ℝ) :
    thetaIsometry (fourierDiagonal l) = diagState l := by
  rw [fourierDiagonal, map_sum]
  simp only [map_smul, thetaIsometry_pPhase]
  ext ⟨j, a, b⟩
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, unitEl, diagState, PiLp.smul_apply, Core.ofBlocks_apply,
      Matrix.single]

/-- The unit zeros are the vectors `ζ g p` with `‖ζ‖ = 1`, `g ∈ compactE6` and `p` the reference
state `pPhase 0`. -/
theorem isCoherent_iff_orbit_pPhase (x : Space 3 3) :
    IsCoherent x ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, x = ζ • g (pPhase 0) := by
  rw [Measure.Null.isCoherent_iff_orbit_E11]
  have hu : thetaIsometry ∈ compactE6 := thetaIsometry_Ncubic
  have hb : thetaIsometry (pPhase 0) = E11 := thetaIsometry_pPhase 0
  constructor
  · rintro ⟨ζ, hζ, g, hg, hx⟩
    refine ⟨ζ, hζ, thetaIsometry.trans g, compactE6_trans hu hg, ?_⟩
    simpa only [LinearIsometryEquiv.trans_apply, hb] using hx
  · rintro ⟨ζ, hζ, g, hg, hx⟩
    refine ⟨ζ, hζ, thetaIsometry.symm.trans g, compactE6_trans (compactE6_symm hu) hg, ?_⟩
    simpa only [LinearIsometryEquiv.trans_apply, ← hb, LinearIsometryEquiv.symm_apply_apply] using hx

/-- The real idempotents of trace one form a single orbit through the reference state `p`,
under the subgroup fixing `e₀`. -/
theorem trace_one_idempotent_iff_real_orbit_pPhase (x : Space 3 3) :
    (x ∈ Jset ∧ jmul x x = x ∧ ⟪one, x⟫_ℂ = 1) ↔
      ∃ g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3, g ∈ compactE6 ∧ g e0 = e0 ∧ x = g (pPhase 0) := by
  rw [quoted_c]
  have hu : thetaIsometry ∈ compactE6 := thetaIsometry_Ncubic
  have hb : thetaIsometry (pPhase 0) = E11 := thetaIsometry_pPhase 0
  have he : thetaIsometry e0 = e0 := by
    change thetaIsometry (sqrt3⁻¹ • one) = sqrt3⁻¹ • one
    rw [map_smul, thetaIsometry_one]
  constructor
  · rintro ⟨g, hg, hge, hx⟩
    refine ⟨thetaIsometry.trans g, compactE6_trans hu hg, ?_, ?_⟩
    · simpa only [LinearIsometryEquiv.trans_apply, he] using hge
    · simpa only [LinearIsometryEquiv.trans_apply, hb] using hx
  · rintro ⟨g, hg, hge, hx⟩
    refine ⟨thetaIsometry.symm.trans g, compactE6_trans (compactE6_symm hu) hg, ?_, ?_⟩
    · have hs : thetaIsometry.symm e0 = e0 := by
        simpa only [LinearIsometryEquiv.symm_apply_apply] using (congrArg thetaIsometry.symm he).symm
      simpa only [LinearIsometryEquiv.trans_apply, hs] using hge
    · simpa only [LinearIsometryEquiv.trans_apply, ← hb, LinearIsometryEquiv.symm_apply_apply] using hx

private theorem perm_three_cases : ∀ π : Equiv.Perm (Fin 3),
    ∃ k : Fin 3, (∀ s, π s = s + k) ∨ (∀ s, π s = -s + k) := by decide

private def phasePower (k : Fin 3) : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3 :=
  ![LinearIsometryEquiv.refl ℂ (Space 3 3), kappaUnitary, kappaUnitary.trans kappaUnitary] k

private theorem phasePower_mem (k : Fin 3) : phasePower k ∈ compactE6 := by
  fin_cases k
  · exact compactE6_refl
  · exact kappa_mem_compactE6
  · exact compactE6_trans kappa_mem_compactE6 kappa_mem_compactE6

private theorem phasePower_pPhase (k s : Fin 3) : phasePower k (pPhase s) = pPhase (s + k) := by
  fin_cases k
  · change pPhase s = pPhase (s + 0); rw [add_zero]
  · exact kappa_pPhase s
  · change kappa (kappa (pPhase s)) = pPhase (s + 2)
    rw [kappa_pPhase, kappa_pPhase, add_assoc]
    rfl

/-- The cube-root phase shift and `transposeReverse` realize every permutation of `p₀, p₁, p₂`. -/
theorem exists_permute_fourier_frame (π : Equiv.Perm (Fin 3)) :
    ∃ g ∈ compactE6, ∀ s, g (pPhase s) = pPhase (π s) := by
  obtain ⟨k, hk | hk⟩ := perm_three_cases π
  · exact ⟨phasePower k, phasePower_mem k, fun s => by rw [phasePower_pPhase, hk]⟩
  · refine ⟨transposeReverseUnitary.trans (phasePower k),
      compactE6_trans transposeReverse_mem_compactE6 (phasePower_mem k), ?_⟩
    intro s
    change phasePower k (transposeReverse (pPhase s)) = pPhase (π s)
    rw [transposeReverse_pPhase, phasePower_pPhase, hk]

/-- Yokota's diagonal normal form (`thm:diagonal`) in the basis `p₀, p₁, p₂`, with sorted
coefficients. -/
theorem exists_ordered_fourier_diagonal (x : Space 3 3) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, ∃ l : Fin 3 → ℝ,
      (∀ s, 0 ≤ l s) ∧ Antitone l ∧ x = ζ • g (fourierDiagonal l) := by
  obtain ⟨ζ, hζ, g, hg, l, hl, hx⟩ := quoted_a x
  let π := Tuple.sortDesc l
  obtain ⟨u, hu, hπ⟩ := exists_permute_fourier_frame π
  have hu' : u (fourierDiagonal (l ∘ π)) = fourierDiagonal l := by
    simp only [fourierDiagonal, map_sum, map_smul, Function.comp_apply, hπ]
    exact Equiv.sum_comp π (fun s => (l s : ℂ) • pPhase s)
  refine ⟨ζ, hζ, u.trans (thetaIsometry.trans g),
    compactE6_trans hu (compactE6_trans thetaIsometry_Ncubic hg), l ∘ π, fun s => hl (π s),
    Tuple.antitone_sortDesc l, ?_⟩
  simpa only [LinearIsometryEquiv.trans_apply, hu', thetaIsometry_fourierDiagonal, diagState] using hx

/-- The detection probability on diagonal vectors in the basis `p₀, p₁, p₂`, normalized or not. -/
theorem rDet_fourierDiagonal (l : Fin 3 → ℝ) :
    rDet (fourierDiagonal l) = (2 / 5) * ((l 0 * l 1) ^ 2 + (l 0 * l 2) ^ 2 + (l 1 * l 2) ^ 2) := by
  rw [← rDet_phase (g := thetaIsometry) thetaIsometry_Ncubic (ζ := 1) (by simp),
    one_smul, thetaIsometry_fourierDiagonal, rDet_diagState]
  ring

/-- The detection probability of a unit diagonal vector in its fourth-power form. -/
theorem rDet_unit_fourierDiagonal (l : Fin 3 → ℝ) (hl : ‖fourierDiagonal l‖ = 1) :
    rDet (fourierDiagonal l) = (1 / 5) * (1 - (l 0 ^ 4 + l 1 ^ 4 + l 2 ^ 4)) := by
  have hn := norm_sq_diagState l
  rw [← thetaIsometry_fourierDiagonal, thetaIsometry.norm_map, hl, one_pow] at hn
  have h := congrArg (fun t : ℝ => t ^ 2) hn
  rw [rDet_fourierDiagonal]
  nlinarith only [h]

end QuantumLoops.Cubic
