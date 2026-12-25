/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Waves.Exact
public import QuantumLoops.Isotopy.Linear
public import QuantumLoops.Excess.Weighted
public import QuantumLoops.Compression.Operator

/-! The Fourier identification of the square with the tangent space at the reference state `p`. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators InnerProductSpace Matrix
open Challenge.EntangledLoops
open QuantumLoops.Isotopy

namespace QuantumLoops.Waves

theorem pPhase_zero_eq_p : pPhase 0 = Excess.p := by
  apply Core.ext_block
  intro j
  simp [Excess.p]

theorem tangent_iff_mem_Tp (x : Space 3 3) : Tangent x ↔ x ∈ Excess.Tp :=
  (Excess.mem_Tp_iff x).symm

def spinorUL : Space 4 2 →ₗ[ℂ] Square.OctC where
  toFun := Square.spinorU
  map_add' x y := by
    apply Prod.ext
    · exact Core.block_add x y 0
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Square.spinorU, Matrix.adjugate_fin_two,
        Matrix.add_apply, mul_add] <;> ring
  map_smul' c x := by
    apply Prod.ext
    · exact Core.block_smul c x 0
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Square.spinorU, Matrix.adjugate_fin_two,
        Matrix.smul_apply, smul_eq_mul] <;> ring

def spinorVL : Space 4 2 →ₗ[ℂ] Square.OctC where
  toFun := Square.spinorV
  map_add' x y := by
    apply Prod.ext
    · exact Core.block_add x y 1
    · simp [Square.spinorV, smul_add]
  map_smul' c x := by
    apply Prod.ext
    · exact Core.block_smul c x 1
    · simp [Square.spinorV, smul_comm c]

def squareA : Space 4 2 →ₗ[ℂ] traceZero :=
  rightInputEquivC.symm.toLinearMap.comp spinorUL

def squareB : Space 4 2 →ₗ[ℂ] traceZero :=
  leftInputEquivC.symm.toLinearMap.comp spinorVL

private theorem rightInput_squareA (x : Space 4 2) : rightInputC (squareA x) = Square.spinorU x := by
  rw [← rightInputEquivC_apply, squareA]
  exact rightInputEquivC.apply_symm_apply (Square.spinorU x)

private theorem leftInput_squareB (x : Space 4 2) : leftInputC (squareB x) = Square.spinorV x := by
  rw [← leftInputEquivC_apply, squareB]
  exact leftInputEquivC.apply_symm_apply (Square.spinorV x)

def squareModes (x : Space 4 2) : Fin 3 → Mat3 :=
  ![0, (squareA x : Mat3), (squareB x : Mat3)]

def squareToTangentL : Space 4 2 →ₗ[ℂ] Space 3 3 where
  toFun x := ofModes (squareModes x)
  map_add' x y := by
    have hm (s : Fin 3) : squareModes (x + y) s = squareModes x s + squareModes y s := by
      fin_cases s <;> simp [squareModes, Submodule.coe_add]
    apply Core.ext_block
    intro j
    simp only [Core.block_add, block_ofModes, hm, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    have hm (s : Fin 3) : squareModes (c • x) s = c • squareModes x s := by
      fin_cases s <;> simp [squareModes]
    apply Core.ext_block
    intro j
    simp only [Core.block_smul, block_ofModes, hm, Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_comm (phase j s) c, smul_comm sqrt3⁻¹ c]

private theorem normSq_ofModes (M : Fin 3 → Mat3) :
    ‖ofModes M‖ ^ 2 = ∑ s, frobSq (M s) := by
  have h := inner_ofModes M M
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [frob_frobSq] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

/-- The inverse of the Fourier and octonion identification, with values in the triangle space. -/
def squareToTangent : Space 4 2 →ₗᵢ[ℂ] Space 3 3 :=
  ⟨squareToTangentL, fun x => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖ofModes (squareModes x)‖ ^ 2 = ‖x‖ ^ 2
    rw [normSq_ofModes, Fin.sum_univ_three]
    change frobSq 0 + frobSq (squareA x) + frobSq (squareB x) = ‖x‖ ^ 2
    have ha := frob_rightInputC (squareA x) (squareA x).property
    have hb := frob_leftInputC (squareB x) (squareB x).property
    rw [rightInput_squareA] at ha
    rw [leftInput_squareB] at hb
    change _ = frobSq (squareA x) at ha
    change _ = frobSq (squareB x) at hb
    rw [← ha, ← hb, show frobSq 0 = 0 by simp [frobSq], zero_add]
    have h := Square.frob_spinor x
    linarith⟩

private theorem mode_squareToTangent (x : Space 4 2) (s : Fin 3) :
    mode (squareToTangent x) s = squareModes x s :=
  mode_ofModes _ _

private theorem squareModes_trace (x : Space 4 2) (s : Fin 3) : (squareModes x s).trace = 0 := by
  fin_cases s
  · exact Matrix.trace_zero _ _
  · exact (squareA x).property
  · exact (squareB x).property

private theorem U_squareToTangent (x : Space 4 2) (s : Fin 3) :
    U (squareToTangent x) s = squareModes x s := by
  rw [U, mode_squareToTangent, traceless_eq_self _ (squareModes_trace x s)]

theorem squareToTangent_tangent (x : Space 4 2) : Tangent (squareToTangent x) := by
  apply (tangent_iff _).mpr
  exact ⟨fun s => by rw [alpha, mode_squareToTangent, squareModes_trace, zero_div],
    U_squareToTangent x 0⟩

theorem range_squareToTangent : LinearMap.range squareToTangent.toLinearMap = Excess.Tp := by
  ext x
  rw [← tangent_iff_mem_Tp]
  constructor
  · rintro ⟨u, rfl⟩
    exact squareToTangent_tangent u
  · rintro hx
    let A : traceZero := ⟨U x 1, trace_traceless _⟩
    let B : traceZero := ⟨U x 2, trace_traceless _⟩
    obtain ⟨u, hu⟩ := Square.spinor_bijective.surjective (rightInputEquivC A, leftInputEquivC B)
    refine ⟨u, ?_⟩
    obtain ⟨ha, hb⟩ := (tangent_iff x).mp hx
    have hm (s : Fin 3) : mode x s = U x s := by simp [mode_eq_split x s, ha]
    have hA : squareA u = A := by
      apply rightInputEquivC.injective
      rw [rightInputEquivC_apply, rightInput_squareA]
      exact congrArg Prod.fst hu
    have hB : squareB u = B := by
      apply leftInputEquivC.injective
      rw [leftInputEquivC_apply, leftInput_squareB]
      exact congrArg Prod.snd hu
    change ofModes (squareModes u) = x
    conv_rhs => rw [← ofModes_mode x]
    congr 1
    funext s
    fin_cases s <;> simp [squareModes, hm, hA, hB, A, B, hb]

/-- The square coordinates, as a unitary equivalence onto the tangent subspace. -/
def squareTangentEquiv : Space 4 2 ≃ₗᵢ[ℂ] Excess.Tp :=
  LinearIsometryEquiv.ofSurjective
    ⟨squareToTangent.toLinearMap.codRestrict Excess.Tp (fun x =>
        (tangent_iff_mem_Tp _).mp (squareToTangent_tangent x)), squareToTangent.norm_map⟩
    (fun x => by
      have hx : (x : Space 3 3) ∈ LinearMap.range squareToTangent.toLinearMap := by
        rw [range_squareToTangent]
        exact x.property
      obtain ⟨u, hu⟩ := hx
      exact ⟨u, Subtype.ext hu⟩)

@[simp] theorem squareTangentEquiv_apply (x : Space 4 2) :
    (squareTangentEquiv x : Space 3 3) = squareToTangent x := rfl

/-- The paper's map `Φ` from the tangent directions to square states. -/
def tangentToSquare : Excess.Tp ≃ₗᵢ[ℂ] Space 4 2 := squareTangentEquiv.symm

@[simp] theorem squareToTangent_tangentToSquare (x : Excess.Tp) :
    squareToTangent (tangentToSquare x) = (x : Space 3 3) :=
  congrArg Subtype.val (squareTangentEquiv.apply_symm_apply x)

theorem squareToTangent_terms (x : Space 4 2) :
    Square.octCNorm (Square.spinorU x) = nu (U (squareToTangent x) 1) ∧
    Square.octCNorm (Square.spinorV x) = nu (U (squareToTangent x) 2) ∧
    Square.octCMul (Square.spinorU x) (Square.spinorV x) =
      outputC (okubo (U (squareToTangent x) 1) (U (squareToTangent x) 2)) := by
  rw [U_squareToTangent, U_squareToTangent]
  change _ = nu (squareA x) ∧ _ = nu (squareB x) ∧ _ = outputC (okubo (squareA x) (squareB x))
  rw [← rightInput_squareA, ← leftInput_squareB]
  exact ⟨octCNorm_rightInputC _ (squareA x).property, octCNorm_leftInputC _ (squareB x).property,
    (outputC_okubo _ _ (squareA x).property (squareB x).property).symm⟩

private theorem frob_i_adjugate (R : Matrix (Fin 2) (Fin 2) ℂ) :
    Challenge.EntangledLoops.frob (Complex.I • R.adjugate) =
      Challenge.EntangledLoops.frob R := by
  simp [Challenge.EntangledLoops.frob, Matrix.adjugate_fin_two, Fin.sum_univ_two,
    Matrix.smul_apply]
  ring

theorem rDet_squareToTangent (x : Space 4 2) :
    rDet (squareToTangent x) = 4 / 5 * detectionProbability Pi10 x := by
  obtain ⟨hU, hV, hP⟩ := squareToTangent_terms x
  have hf := frob_outputC (okubo (U (squareToTangent x) 1) (U (squareToTangent x) 2)) (trace_okubo _ _)
  rw [← hP, Square.octCMul_spinor, frob_i_adjugate] at hf
  change _ = frobSq (okubo _ _) at hf
  rw [rDet_on_tangent _ (squareToTangent_tangent x), ← hU, ← hV, ← hf,
    Square.octCNorm_spinorU, Square.octCNorm_spinorV, Square.detectionProbability_Pi10]
  ring

theorem tangentToSquare_terms (x : Excess.Tp) :
    Square.octCNorm (Square.spinorU (tangentToSquare x)) = nu (U x 1) ∧
    Square.octCNorm (Square.spinorV (tangentToSquare x)) = nu (U x 2) ∧
    Square.octCMul (Square.spinorU (tangentToSquare x)) (Square.spinorV (tangentToSquare x)) =
      outputC (okubo (U x 1) (U x 2)) := by
  simpa only [squareToTangent_tangentToSquare] using squareToTangent_terms (tangentToSquare x)

theorem rDet_tangentToSquare (x : Excess.Tp) :
    rDet x = 4 / 5 * detectionProbability Pi10 (tangentToSquare x) := by
  simpa only [squareToTangent_tangentToSquare] using rDet_squareToTangent (tangentToSquare x)

theorem compressed_squareToTangent :
    Compression.compressed squareToTangent = (4 / 5 : ℂ) • Pi10 :=
  Compression.compressed_eq_of_probability squareToTangent rDet_squareToTangent

theorem squareToTangent_multiplicities :
    Module.finrank ℂ (Module.End.eigenspace
      (Compression.onSym (Compression.compressed squareToTangent)) (4 / 5 : ℂ)) = 10 ∧
    Module.finrank ℂ (Module.End.eigenspace
      (Compression.onSym (Compression.compressed squareToTangent)) 0) = 126 :=
  Compression.compressed_multiplicities _ compressed_squareToTangent

end QuantumLoops.Waves
