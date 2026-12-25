/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Variable.Theta
public import QuantumLoops.Variable.Transport
public import QuantumLoops.Triality.Isotope

/-! The Fourier maps for every admissible `h` and `ψ`: `h` traceless Hermitian with `ν(h) = 1`, and
`ψ` an isomorphism of the isotope, the product made unital by means of `h`, onto the octonions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Matrix
open Challenge.EntangledLoops QuantumLoops.Isotopy QuantumLoops.Excess
open QuantumLoops.Triality QuantumLoops.Waves

namespace QuantumLoops.Variable

variable (h : realTraceZero) (hh : modeNormSq h = 1)
  (ψ : realTraceZero ≃ₗ[ℝ] Octonion)
  (hψ : ∀ A B, ψ (hProduct h hh A B) = octMul (ψ A) (ψ B))

/-- The isometric triple taking the fixed Fourier identification to the one chosen by `h` and
`ψ`. -/
def isotopeTriple : IsometricTriple :=
  Classical.choose (exists_triality_of_isotope_equiv h hh ψ hψ)

theorem isotopeTriple_factors :
    (∀ A, (isotopeTriple h hh ψ hψ).A (rightInput A.1) = ψ (rightH h hh A)) ∧
    (∀ B, (isotopeTriple h hh ψ hψ).B (leftInput B.1) = ψ (leftH h hh B)) ∧
    (∀ C, (isotopeTriple h hh ψ hψ).C (output C.1) = ψ C) :=
  Classical.choose_spec (exists_triality_of_isotope_equiv h hh ψ hψ)

/-- The traceless part `U_s` of mode `s`, when Hermitian, as a real traceless mode. -/
def hermitianWave (x : Space 3 3) (s : Fin 3) (hx : (U x s).IsHermitian) : realTraceZero :=
  ⟨U x s, trace_traceless _, hx⟩

theorem hermitian_wave_of_mem_Jset {x : Space 3 3} (hx : x ∈ Jset) (s : Fin 3) :
    (U x s).IsHermitian := by
  have hm : (mode x s)ᴴ = mode x s := by
    rw [← mode_tauMap, show tauMap x = x from hx]
  rw [Matrix.IsHermitian, U, traceless, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, star_div₀, ← Matrix.trace_conjTranspose, hm]
  simp only [star_ofNat]

theorem isotope_spinorU (x : Tp) (hx : (U x 1).IsHermitian) :
    Square.spinorU (tangentToSquare (isotopeTriple h hh ψ hψ) x) =
      octEmbedding (ψ (rightH h hh (hermitianWave x 1 hx))) := by
  rw [spinorU_tangentToSquare_real _ x hx]
  exact congrArg octEmbedding ((isotopeTriple_factors h hh ψ hψ).1 (hermitianWave x 1 hx))

theorem isotope_spinorV (x : Tp) (hx : (U x 2).IsHermitian) :
    Square.spinorV (tangentToSquare (isotopeTriple h hh ψ hψ) x) =
      octEmbedding (ψ (leftH h hh (hermitianWave x 2 hx))) := by
  rw [spinorV_tangentToSquare_real _ x hx]
  exact congrArg octEmbedding ((isotopeTriple_factors h hh ψ hψ).2.1 (hermitianWave x 2 hx))

/-- In the coordinates chosen by any admissible `h` and `ψ`, the triangle compression is the
square test `Π₁₀` scaled by four fifths, with the two prescribed eigenspace dimensions. -/
theorem isotope_compression :
    let T := isotopeTriple h hh ψ hψ
    (∀ x : Tp, rDet x = 4 / 5 * detectionProbability Pi10 (tangentToSquare T x)) ∧
    Compression.compressed (squareToTangent T) = (4 / 5 : ℂ) • Pi10 ∧
    Module.finrank ℂ (Module.End.eigenspace
      (Compression.onSym (Compression.compressed (squareToTangent T))) (4 / 5 : ℂ)) = 10 ∧
    Module.finrank ℂ (Module.End.eigenspace
      (Compression.onSym (Compression.compressed (squareToTangent T))) 0) = 126 :=
  ⟨rDet_tangentToSquare _, compressed_squareToTangent _, squareToTangent_multiplicities _⟩

/-- The same choices identify the determinant, with the particular three upper entries. -/
theorem isotope_thetaReal_apply (x : Space 3 3) (hx : x ∈ Jset) :
    thetaReal (isotopeTriple h hh ψ hψ) x = (
      fun s => (alpha x s).re,
      ![ψ (leftH h hh (hermitianWave x 2 (hermitian_wave_of_mem_Jset hx 2))),
        octConj (ψ (rightH h hh (hermitianWave x 1 (hermitian_wave_of_mem_Jset hx 1)))),
        octConj (ψ (hermitianWave x 0 (hermitian_wave_of_mem_Jset hx 0)))]) := by
  have hR := (isotopeTriple_factors h hh ψ hψ).1
    (hermitianWave x 1 (hermitian_wave_of_mem_Jset hx 1))
  have hL := (isotopeTriple_factors h hh ψ hψ).2.1
    (hermitianWave x 2 (hermitian_wave_of_mem_Jset hx 2))
  have hO := (isotopeTriple_factors h hh ψ hψ).2.2
    (hermitianWave x 0 (hermitian_wave_of_mem_Jset hx 0))
  rw [thetaReal_apply]
  simp only [hermitianWave] at hR hL hO
  rw [hR, hL, hO]
  rfl

theorem isotope_thetaReal_det (x : Space 3 3) (hx : x ∈ Jset) :
    (Measure.albertDet (thetaReal (isotopeTriple h hh ψ hψ) x) : ℂ) = Ncubic x :=
  thetaReal_det _ hx

end QuantumLoops.Variable
