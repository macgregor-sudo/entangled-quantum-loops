/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Variable.ExtensionTheta
public import QuantumLoops.Maximum.Reconstruction

/-! The specified isotope conjugation and the corresponding reconstructed Albert isomorphism. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace Matrix
open Challenge.EntangledLoops QuantumLoops.Measure QuantumLoops.Excess QuantumLoops.Triality
open QuantumLoops.Waves (alpha)

namespace QuantumLoops.Variable

/-- Octonion conjugation on the Hermitian isotope, using its identity element and the matrix
trace. -/
def isotopeConj (h A : realTraceZero) : realTraceZero :=
  ((A.1 * (realOkubo h h).1).trace).re • realOkubo h h - A

private theorem polar_octNormSq (a b : Octonion) :
    2 * (octMul (octConj a) b).1.re = octNormSq (a + b) - octNormSq a - octNormSq b := by
  simp [octMul, octConj, octNormSq, Quaternion.normSq_def']
  ring

private theorem polar_modeNormSq (A B : realTraceZero) :
    (A.1 * B.1).trace.re = modeNormSq (A + B) - modeNormSq A - modeNormSq B := by
  rw [← Isotopy.octInner_output A.1 B.1 A.2.1 B.2.1 A.2.2 B.2.2, polar_octNormSq]
  change octNormSq (hermitianModeEquiv A + hermitianModeEquiv B) -
      octNormSq (hermitianModeEquiv A) - octNormSq (hermitianModeEquiv B) = _
  rw [← map_add]
  rfl

private theorem octConj_eq_re_smul_sub (a : Octonion) :
    octConj a = (2 * a.1.re) • octScalar 1 - a := by
  ext <;> simp [octConj, octScalar]; ring

section Isotope

variable (h : realTraceZero) (hh : modeNormSq h = 1)
  (ψ : realTraceZero ≃ₗ[ℝ] Octonion)
  (hψ : ∀ A B, ψ (hProduct h hh A B) = octMul (ψ A) (ψ B))

include hh hψ in
theorem isotope_equiv_unit : ψ (realOkubo h h) = octScalar 1 := by
  obtain ⟨A, hA⟩ := ψ.surjective (octScalar 1)
  have he := hψ (realOkubo h h) A
  rw [(hProduct_unit h hh A).1, hA, Triality.mul_one] at he
  exact he.symm

include hh hψ in
theorem isotope_equiv_conj (A : realTraceZero) :
    ψ (isotopeConj h A) = octConj (ψ A) := by
  let e := realOkubo h h
  have he : ψ e = octScalar 1 := isotope_equiv_unit h hh ψ hψ
  have hn := isotope_equiv_norm h hh ψ hψ
  have hp := polar_octNormSq (ψ A) (ψ e)
  rw [← map_add, hn, hn, hn, he, Triality.mul_one] at hp
  have hc : (A.1 * e.1).trace.re = 2 * (ψ A).1.re := by
    rw [polar_modeNormSq A e, ← hp]
    simp [octConj]
  rw [isotopeConj, map_sub, map_smul, show (realOkubo h h) = e from rfl, he, hc,
    octConj_eq_re_smul_sub]

/-- The upper entries in `thm:determinant` have the paper's literal conjugation before
applying the chosen isomorphism. -/
theorem isotope_thetaReal_literal (x : Space 3 3) (hx : x ∈ Jset) :
    let U₀ := hermitianWave x 0 (hermitian_wave_of_mem_Jset hx 0)
    let U₁ := hermitianWave x 1 (hermitian_wave_of_mem_Jset hx 1)
    let U₂ := hermitianWave x 2 (hermitian_wave_of_mem_Jset hx 2)
    thetaReal (isotopeTriple h hh ψ hψ) x =
      (fun s => (alpha x s).re,
        ![ψ (leftH h hh U₂), ψ (isotopeConj h (rightH h hh U₁)), ψ (isotopeConj h U₀)]) := by
  dsimp only
  rw [isotope_thetaReal_apply h hh ψ hψ x hx,
    isotope_equiv_conj h hh ψ hψ, isotope_equiv_conj h hh ψ hψ]

end Isotope

/-- Transport the reconstructed algebra back to the unit maximizer `e₀`, then apply
the particular octonion coordinates of the modes selected by the triple. -/
def toAlbert (T : IsometricTriple) (ζ : ℂ) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) :
    Space 3 3 →ₗ[ℝ] Hermitian3 :=
  (rotateHermitian T).toLinearMap.comp (Maximum.toAlbert ζ g)

theorem toAlbert_phase (T : IsometricTriple) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (x : Space 3 3) :
    toAlbert T ζ g (ζ • g x) = thetaReal T x := by
  change rotateHermitian T (Maximum.toAlbert ζ g (ζ • g x)) = _
  rw [Maximum.toAlbert_phase hζ]
  rfl

/-- The product reconstructed at the unit maximizer is identified using these exact octonion
coordinates. -/
theorem albert_isomorphism (T : IsometricTriple) {ζ : ℂ} {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3}
    (hζ : ‖ζ‖ = 1) (hg : g ∈ compactE6) :
    let a := ζ • g e0
    let F := toAlbert T ζ g
    Set.BijOn F (Maximum.realSpan a) Set.univ ∧ F (oneE a) = hermitianOne ∧
      ∀ x ∈ Maximum.realSpan a, ∀ y ∈ Maximum.realSpan a,
        jmulE a x y ∈ Maximum.realSpan a ∧
          F (jmulE a x y) = jordanMul (F x) (F y) ∧
          (jordanTrace (jordanMul (F x) (F y)) : ℂ) = ⟪x, y⟫_ℂ := by
  obtain ⟨hbij, hunit, hmul⟩ := Maximum.albert_isomorphism hζ hg
  dsimp only at hbij hunit hmul ⊢
  refine ⟨⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy he
    exact hbij.injOn hx hy ((rotateHermitian T).injective he)
  · intro y _
    obtain ⟨x, hx, he⟩ := hbij.surjOn (Set.mem_univ ((rotateHermitian T).symm y))
    exact ⟨x, hx, by
      change rotateHermitian T (Maximum.toAlbert ζ g x) = y
      rw [he, LinearEquiv.apply_symm_apply]⟩
  · change rotateHermitian T (Maximum.toAlbert ζ g (oneE _)) = _
    rw [hunit, rotateHermitian_one]
  · intro x hx y hy
    obtain ⟨hm, hp, ht⟩ := hmul x hx y hy
    refine ⟨hm, ?_, ?_⟩
    · change rotateHermitian T (Maximum.toAlbert ζ g (jmulE _ x y)) =
        jordanMul (rotateHermitian T (Maximum.toAlbert ζ g x))
          (rotateHermitian T (Maximum.toAlbert ζ g y))
      rw [hp, rotateHermitian_jmul]
    · change (jordanTrace (jordanMul (rotateHermitian T (Maximum.toAlbert ζ g x))
          (rotateHermitian T (Maximum.toAlbert ζ g y))) : ℂ) = _
      rw [← rotateHermitian_jmul, rotateHermitian_trace, ht]

/-- Every unit maximizer admits this transport for each given Fourier identification. -/
theorem albert_isomorphism_at (T : IsometricTriple) {a : Space 3 3}
    (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15) :
    ∃ (ζ : ℂ) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3),
      ‖ζ‖ = 1 ∧ g ∈ compactE6 ∧ a = ζ • g e0 ∧
      let F := toAlbert T ζ g
      (∀ x, F (ζ • g x) = thetaReal T x) ∧
        Set.BijOn F (Maximum.realSpan a) Set.univ ∧ F (oneE a) = hermitianOne ∧
        ∀ x ∈ Maximum.realSpan a, ∀ y ∈ Maximum.realSpan a,
          jmulE a x y ∈ Maximum.realSpan a ∧
            F (jmulE a x y) = jordanMul (F x) (F y) ∧
            (jordanTrace (jordanMul (F x) (F y)) : ℂ) = ⟪x, y⟫_ℂ := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max ha hr
  exact ⟨ζ, g, hζ, hg, rfl, toAlbert_phase T hζ g, albert_isomorphism T hζ hg⟩

end QuantumLoops.Variable
