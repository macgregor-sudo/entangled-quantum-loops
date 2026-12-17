/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Variable.Arbitrary
public import QuantumLoops.Variable.Extension
public import QuantumLoops.Model.Cartan

/-! # The complex determinant identification for every admissible isometric triple -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

open Challenge.EntangledLoops QuantumLoops.Waves

namespace QuantumLoops.Variable

/-- Apply the chosen real octonion coordinates separately to the real and imaginary
parts of the complexified Albert matrix. -/
def thetaComplex (T : IsometricTriple) (x : Space 3 3) : Measure.AlbertC :=
  extendAlbert (rotateHermitian T) (Model.thetaComplex x)

theorem thetaComplex_re_im (T : IsometricTriple) (x : Space 3 3) :
    thetaComplex T x = (thetaReal T (Measure.jRe x), thetaReal T (Measure.jIm x)) := rfl

/-- The variable Fourier identification as a complex linear isometry in the
Hilbert coordinates of `Measure.albertCoordC`. -/
def thetaIsometry (T : IsometricTriple) : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3 :=
  Model.thetaIsometry.trans
    (extendAlbertUnitary (rotateHermitian T) (rotateHermitian_self_pairing T))

theorem albertCoordC_thetaComplex (T : IsometricTriple) (x : Space 3 3) :
    Measure.albertCoordC (thetaComplex T x) = thetaIsometry T x := by
  rw [thetaComplex, albertCoordC_extendAlbert, Model.albertCoordC_thetaComplex]
  rfl

theorem thetaComplex_bijective (T : IsometricTriple) : Function.Bijective (thetaComplex T) :=
  (extendAlbert_bijective (rotateHermitian T)).comp Model.thetaComplex_bijective

theorem thetaComplex_of_real (T : IsometricTriple) {x : Space 3 3} (hx : x ∈ Jset) :
    thetaComplex T x = (thetaReal T x, 0) := by
  rw [thetaComplex, Model.thetaComplex_of_real hx]
  simp [thetaReal, extendAlbert]

/-- `thm:determinant` for the complex extension of the chosen real coordinates. -/
theorem thetaComplex_det (T : IsometricTriple) (x : Space 3 3) :
    Measure.complexAlbertDet (thetaComplex T x) = Ncubic x := by
  rw [thetaComplex, extendAlbert_det _ (rotateHermitian_det T), Model.thetaComplex_det]

theorem thetaComplex_inner (T : IsometricTriple) (x y : Space 3 3) :
    Measure.complexAlbertInner (thetaComplex T x) (thetaComplex T y) = ⟪x, y⟫_ℂ := by
  rw [thetaComplex, thetaComplex, extendAlbert_inner _ (rotateHermitian_self_pairing T),
    Model.thetaComplex_inner]

theorem thetaComplex_one (T : IsometricTriple) :
    thetaComplex T one = (hermitianOne, 0) := by
  rw [thetaComplex_of_real T Measure.tauMap_one, thetaReal_one]

theorem thetaComplex_pPhase (T : IsometricTriple) (s : Fin 3) :
    thetaComplex T (pPhase s) = ((fun t => if t = s then 1 else 0, fun _ => 0), 0) := by
  rw [thetaComplex_of_real T (Model.pPhase_mem_Jset s), thetaReal_pPhase]

theorem thetaComplex_trace (T : IsometricTriple) (x : Space 3 3) :
    Measure.complexAlbertTrace (thetaComplex T x) = ⟪one, x⟫_ℂ := by
  rw [thetaComplex]
  have h (z : Measure.AlbertC) :
      Measure.complexAlbertTrace (extendAlbert (rotateHermitian T) z) =
        Measure.complexAlbertTrace z := by
    simp only [Measure.complexAlbertTrace, extendAlbert, rotateHermitian_trace]
  rw [h, Model.thetaComplex_trace]

theorem thetaComplex_conj (T : IsometricTriple) (x : Space 3 3) :
    thetaComplex T (tauMap x) = Measure.complexAlbertConj (thetaComplex T x) := by
  rw [thetaComplex, thetaComplex, Model.thetaComplex_conj]
  simp [extendAlbert, Measure.complexAlbertConj]

theorem thetaComplex_jmul (T : IsometricTriple) (x y : Space 3 3) :
    thetaComplex T (jmul x y) = Measure.complexAlbertMul (thetaComplex T x) (thetaComplex T y) := by
  rw [thetaComplex, thetaComplex, thetaComplex, Model.thetaComplex_jmul,
    extendAlbert_jmul _ (rotateHermitian_det T) (rotateHermitian_self_pairing T) (rotateHermitian_one T)]

theorem rotateHermitian_jmul (T : IsometricTriple) (x y : Hermitian3) :
    rotateHermitian T (jordanMul x y) = jordanMul (rotateHermitian T x) (rotateHermitian T y) :=
  realAlbert_jmul _ (rotateHermitian_det T) (rotateHermitian_self_pairing T) (rotateHermitian_one T) x y

theorem thetaReal_jmul (T : IsometricTriple) {x y : Space 3 3} (hx : x ∈ Jset) (hy : y ∈ Jset) :
    thetaReal T (jmul x y) = jordanMul (thetaReal T x) (thetaReal T y) := by
  rw [thetaReal, thetaReal, thetaReal, Model.thetaReal_jmul hx hy, rotateHermitian_jmul]

theorem thetaReal_inner (T : IsometricTriple) {x y : Space 3 3} (hx : x ∈ Jset) (hy : y ∈ Jset) :
    (jordanTrace (jordanMul (thetaReal T x) (thetaReal T y)) : ℂ) = ⟪x, y⟫_ℂ := by
  rw [← thetaReal_jmul T hx hy, thetaReal_trace T (Measure.jmul_mem_Jset hx hy),
    Measure.inner_one_jmul, show tauMap x = x from hx]

theorem thetaReal_sqrt3_e0 (T : IsometricTriple) : thetaReal T (sqrt3 • e0) = hermitianOne := by
  rw [thetaReal, Model.thetaReal_sqrt3_e0, rotateHermitian_one]

theorem trace_cube_rotateHermitian (T : IsometricTriple) (x : Hermitian3) :
    Model.traceJordanCube (rotateHermitian T x) = Model.traceJordanCube x := by
  rw [Model.traceJordanCube, Model.traceJordanCube, ← rotateHermitian_jmul,
    ← rotateHermitian_jmul, rotateHermitian_trace]

/-- `thm:maximum` (b) for the same octonion coordinates as the variable tangent identification. -/
theorem contrast_thetaReal_trace_cube (T : IsometricTriple) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6)
    {v : Space 3 3} (hv : v ∈ J0) (hn : ‖v‖ = 1) :
    Maximum.contrast (ζ • g e0) (ζ • g v) =
      Real.sqrt 6 * Model.traceJordanCube (thetaReal T v) := by
  rw [thetaReal, trace_cube_rotateHermitian]
  exact Model.contrast_thetaReal_trace_cube hζ hg hv hn

section Isotope

open QuantumLoops.Isotopy QuantumLoops.Triality QuantumLoops.Excess

variable (h : realTraceZero) (hh : modeNormSq h = 1)
  (ψ : realTraceZero ≃ₗ[ℝ] Octonion)
  (hψ : ∀ A B, ψ (hProduct h hh A B) = octMul (ψ A) (ψ B))

/-- The complex identification for the literal choices of the unit mode and
octonion isomorphism in the compression and determinant theorems. -/
theorem isotope_thetaComplex_identification :
    let T := isotopeTriple h hh ψ hψ
    Function.Bijective (thetaComplex T) ∧
      (∀ x, Measure.albertCoordC (thetaComplex T x) = thetaIsometry T x) ∧
      (∀ x, Measure.complexAlbertDet (thetaComplex T x) = Ncubic x) ∧
      (∀ x y, Measure.complexAlbertInner (thetaComplex T x) (thetaComplex T y) = ⟪x, y⟫_ℂ) ∧
      (∀ x, x ∈ Jset → thetaComplex T x = (thetaReal T x, 0)) ∧
      (∀ s, thetaComplex T (pPhase s) = ((fun t => if t = s then 1 else 0, fun _ => 0), 0)) ∧
      thetaComplex T one = (hermitianOne, 0) :=
  ⟨thetaComplex_bijective _, albertCoordC_thetaComplex _, thetaComplex_det _, thetaComplex_inner _,
    fun _ => thetaComplex_of_real _, thetaComplex_pPhase _, thetaComplex_one _⟩

/-- The transported contrast as a trace cube for every admissible choice `h, ψ`. -/
theorem isotope_contrast_trace_cube {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6)
    {v : Space 3 3} (hv : v ∈ J0) (hn : ‖v‖ = 1) :
    Maximum.contrast (ζ • g e0) (ζ • g v) =
      Real.sqrt 6 * Model.traceJordanCube (thetaReal (isotopeTriple h hh ψ hψ) v) :=
  contrast_thetaReal_trace_cube _ hζ hg hv hn

end Isotope

end QuantumLoops.Variable
