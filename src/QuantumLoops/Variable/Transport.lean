/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Variable.Norms
public import QuantumLoops.Waves.Identification

/-! The compression to the traceless nonconstant modes for each real isometric triple. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators InnerProductSpace Matrix
open Challenge.EntangledLoops QuantumLoops.Square QuantumLoops.Isotopy

namespace QuantumLoops.Variable

open Waves (Mat3 U okubo nu)

/-- The two ordered octonion coordinates of a square state. -/
def spinorCoordinates : Space 4 2 ≃ₗ[ℂ] OctC × OctC :=
  LinearEquiv.ofBijective (Waves.spinorUL.prod Waves.spinorVL) spinor_bijective

def transportL (T : IsometricTriple) : Space 4 2 ≃ₗ[ℂ] Space 4 2 :=
  (spinorCoordinates.trans (LinearEquiv.prodCongr (extendOct T.A) (extendOct T.B))).trans
    spinorCoordinates.symm

theorem spinorCoordinates_transportL (T : IsometricTriple) (x : Space 4 2) :
    spinorCoordinates (transportL T x) = (extendOct T.A (spinorU x), extendOct T.B (spinorV x)) := by
  change spinorCoordinates (spinorCoordinates.symm _) = _
  simp only [LinearEquiv.apply_symm_apply]
  rfl

private theorem spinorU_transportL (T : IsometricTriple) (x : Space 4 2) :
    spinorU (transportL T x) = extendOct T.A (spinorU x) :=
  congrArg Prod.fst (spinorCoordinates_transportL T x)

private theorem spinorV_transportL (T : IsometricTriple) (x : Space 4 2) :
    spinorV (transportL T x) = extendOct T.B (spinorV x) :=
  congrArg Prod.snd (spinorCoordinates_transportL T x)

private theorem spinor_frob_add (x : Space 4 2) :
    octFrobSq (spinorU x) + octFrobSq (spinorV x) = ‖x‖ ^ 2 := by
  rw [octFrobSq, octFrobSq, ← add_assoc, frob_spinor]

/-- Apply the two input isometries separately in the ordered square coordinates. -/
def spinorTransport (T : IsometricTriple) : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2 :=
  ⟨transportL T, fun x => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← spinor_frob_add (transportL T x), ← spinor_frob_add x,
      spinorU_transportL, spinorV_transportL, extendOct_octFrobSq T.A T.norm_A,
      extendOct_octFrobSq T.B T.norm_B]⟩

@[simp] theorem spinorU_transport (T : IsometricTriple) (x : Space 4 2) :
    spinorU (spinorTransport T x) = extendOct T.A (spinorU x) :=
  spinorU_transportL T x

@[simp] theorem spinorV_transport (T : IsometricTriple) (x : Space 4 2) :
    spinorV (spinorTransport T x) = extendOct T.B (spinorV x) :=
  spinorV_transportL T x

private theorem frob_i_adjugate (R : Matrix (Fin 2) (Fin 2) ℂ) :
    frob (Complex.I • R.adjugate) = frob R := by
  simp [frob, Matrix.adjugate_fin_two, Fin.sum_univ_two, Matrix.smul_apply]
  ring

private theorem detectionProbability_spinor (x : Space 4 2) :
    detectionProbability Pi10 x =
      (octFrobSq (octCMul (spinorU x) (spinorV x)) +
        ‖octCNorm (spinorU x)‖ ^ 2 + ‖octCNorm (spinorV x)‖ ^ 2) / 2 := by
  rw [detectionProbability_Pi10, octCMul_spinor, octCNorm_spinorU, octCNorm_spinorV]
  simp [octFrobSq, frob_i_adjugate]

theorem detectionProbability_spinorTransport (T : IsometricTriple) (x : Space 4 2) :
    detectionProbability Pi10 (spinorTransport T x) = detectionProbability Pi10 x := by
  rw [detectionProbability_spinor (spinorTransport T x), detectionProbability_spinor x,
    spinorU_transport, spinorV_transport, extendOct_mul T, extendOct_octFrobSq T.C T.norm_C,
    extendOct_octCNorm T.A T.norm_A, extendOct_octCNorm T.B T.norm_B]

/-- The tangent-to-square unitary for any chosen isometric triple. -/
def tangentToSquare (T : IsometricTriple) : Excess.Tp ≃ₗᵢ[ℂ] Space 4 2 :=
  Waves.tangentToSquare.trans (spinorTransport T)

private theorem original_spinorU (x : Space 4 2) :
    spinorU x = rightInputC (U (Waves.squareToTangent x) 1) := by
  have hmode : Waves.mode (Waves.squareToTangent x) 1 = (Waves.squareA x : Mat3) :=
    Waves.mode_ofModes (Waves.squareModes x) 1
  rw [U, hmode, Waves.traceless_eq_self _ (Waves.squareA x).property, ← rightInputEquivC_apply]
  exact (rightInputEquivC.apply_symm_apply (spinorU x)).symm

private theorem original_spinorV (x : Space 4 2) :
    spinorV x = leftInputC (U (Waves.squareToTangent x) 2) := by
  have hmode : Waves.mode (Waves.squareToTangent x) 2 = (Waves.squareB x : Mat3) :=
    Waves.mode_ofModes (Waves.squareModes x) 2
  rw [U, hmode, Waves.traceless_eq_self _ (Waves.squareB x).property, ← leftInputEquivC_apply]
  exact (leftInputEquivC.apply_symm_apply (spinorV x)).symm

theorem spinorU_tangentToSquare (T : IsometricTriple) (x : Excess.Tp) :
    spinorU (tangentToSquare T x) = extendOct T.A (rightInputC (U x 1)) := by
  change spinorU (spinorTransport T (Waves.tangentToSquare x)) = _
  rw [spinorU_transport, original_spinorU, Waves.squareToTangent_tangentToSquare]

theorem spinorV_tangentToSquare (T : IsometricTriple) (x : Excess.Tp) :
    spinorV (tangentToSquare T x) = extendOct T.B (leftInputC (U x 2)) := by
  change spinorV (spinorTransport T (Waves.tangentToSquare x)) = _
  rw [spinorV_transport, original_spinorV, Waves.squareToTangent_tangentToSquare]

theorem spinorU_tangentToSquare_real (T : IsometricTriple) (x : Excess.Tp)
    (hx : (U x 1).IsHermitian) :
    spinorU (tangentToSquare T x) = octEmbedding (T.A (rightInput (U x 1))) := by
  rw [spinorU_tangentToSquare, rightInputC, rightInput,
    ← outputC_eq_octEmbedding _ (okubo_isHermitian hx h_isHermitian), extendOct_octEmbedding]

theorem spinorV_tangentToSquare_real (T : IsometricTriple) (x : Excess.Tp)
    (hx : (U x 2).IsHermitian) :
    spinorV (tangentToSquare T x) = octEmbedding (T.B (leftInput (U x 2))) := by
  rw [spinorV_tangentToSquare, leftInputC, leftInput,
    ← outputC_eq_octEmbedding _ (okubo_isHermitian h_isHermitian hx), extendOct_octEmbedding]

theorem tangentToSquare_terms (T : IsometricTriple) (x : Excess.Tp) :
    octCNorm (spinorU (tangentToSquare T x)) = nu (U x 1) ∧
    octCNorm (spinorV (tangentToSquare T x)) = nu (U x 2) ∧
    octCMul (spinorU (tangentToSquare T x)) (spinorV (tangentToSquare T x)) =
      extendOct T.C (outputC (okubo (U x 1) (U x 2))) := by
  obtain ⟨hU, hV, hP⟩ := Waves.tangentToSquare_terms x
  change octCNorm (spinorU (spinorTransport T (Waves.tangentToSquare x))) = _ ∧
    octCNorm (spinorV (spinorTransport T (Waves.tangentToSquare x))) = _ ∧
    octCMul (spinorU (spinorTransport T (Waves.tangentToSquare x)))
      (spinorV (spinorTransport T (Waves.tangentToSquare x))) = _
  rw [spinorU_transport, spinorV_transport, extendOct_mul T, extendOct_octCNorm T.A T.norm_A,
    extendOct_octCNorm T.B T.norm_B, hU, hV, hP]
  exact ⟨rfl, rfl, rfl⟩

theorem tangentToSquare_product_real (T : IsometricTriple) (x : Excess.Tp)
    (hu : (U x 1).IsHermitian) (hv : (U x 2).IsHermitian) :
    octCMul (spinorU (tangentToSquare T x)) (spinorV (tangentToSquare T x)) =
      octEmbedding (T.C (output (okubo (U x 1) (U x 2)))) := by
  rw [(tangentToSquare_terms T x).2.2, ← outputC_eq_octEmbedding _ (okubo_isHermitian hu hv),
    extendOct_octEmbedding]

theorem rDet_tangentToSquare (T : IsometricTriple) (x : Excess.Tp) :
    rDet x = 4 / 5 * detectionProbability Pi10 (tangentToSquare T x) := by
  change rDet x = 4 / 5 * detectionProbability Pi10 (spinorTransport T (Waves.tangentToSquare x))
  rw [detectionProbability_spinorTransport, Waves.rDet_tangentToSquare]

/-- The inverse unitary followed by the inclusion into the triangle's Hilbert space. -/
def squareToTangent (T : IsometricTriple) : Space 4 2 →ₗᵢ[ℂ] Space 3 3 :=
  Waves.squareToTangent.comp (spinorTransport T).symm.toLinearIsometry

@[simp] theorem squareToTangent_tangentToSquare (T : IsometricTriple) (x : Excess.Tp) :
    squareToTangent T (tangentToSquare T x) = (x : Space 3 3) := by
  change Waves.squareToTangent ((spinorTransport T).symm
    (spinorTransport T (Waves.tangentToSquare x))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, Waves.squareToTangent_tangentToSquare]

theorem range_squareToTangent (T : IsometricTriple) :
    LinearMap.range (squareToTangent T).toLinearMap = Excess.Tp := by
  rw [← Waves.range_squareToTangent]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(spinorTransport T).symm y, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨spinorTransport T y, ?_⟩
    change Waves.squareToTangent ((spinorTransport T).symm (spinorTransport T y)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl

theorem rDet_squareToTangent (T : IsometricTriple) (x : Space 4 2) :
    rDet (squareToTangent T x) = 4 / 5 * detectionProbability Pi10 x := by
  change rDet (Waves.squareToTangent ((spinorTransport T).symm x)) = _
  rw [Waves.rDet_squareToTangent]
  have h := detectionProbability_spinorTransport T ((spinorTransport T).symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [h]

theorem compressed_squareToTangent (T : IsometricTriple) :
    Compression.compressed (squareToTangent T) = (4 / 5 : ℂ) • Pi10 :=
  Compression.compressed_eq_of_probability (squareToTangent T) (rDet_squareToTangent T)

theorem squareToTangent_multiplicities (T : IsometricTriple) :
    Module.finrank ℂ (Module.End.eigenspace
      (Compression.onSym (Compression.compressed (squareToTangent T))) (4 / 5 : ℂ)) = 10 ∧
    Module.finrank ℂ (Module.End.eigenspace
      (Compression.onSym (Compression.compressed (squareToTangent T))) 0) = 126 :=
  Compression.compressed_multiplicities _ (compressed_squareToTangent T)

end QuantumLoops.Variable
