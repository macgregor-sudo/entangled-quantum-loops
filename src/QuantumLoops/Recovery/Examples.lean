/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Recovery.Triangle
public import QuantumLoops.Waves.Modes
public import QuantumLoops.Measure.Real
public import QuantumLoops.Measure.Symmetry
public import QuantumLoops.Model.Fourier
public import QuantumLoops.Model.Primitive
public import QuantumLoops.Maximum.Reconstruction

/-! # The reflection along `e₀` and the reversal of a link: the states attaining the bounds
differ -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops
open QuantumLoops.Waves

namespace QuantumLoops.Recovery

/-- The reflection along `a`, for a unit vector `a` the reflection in the hyperplane orthogonal to
`a`, used in `thm:reflection`. -/
def reflectComponent (a c : Space 3 3) : Space 3 3 := c - (2 * ⟪a, c⟫_ℂ) • a

/-- A ray of the compact Cayley plane of a unit maximizer has a representative
which is an idempotent of trace one in that maximizer's real Albert algebra. -/
def cayleyRayAt (a c : Space 3 3) : Prop :=
  ∃ (ζ : ℂ) (p : Space 3 3), ‖ζ‖ = 1 ∧ c = ζ • p ∧
    tauE a p = p ∧ jmulE a p p = p ∧ trE a p = 1

/-- `thm:reflection`, including its equality characterization by the compact Cayley plane. -/
theorem triangle_reflection {a c : Space 3 3}
    (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15) (hc : IsCoherent c) :
    let t := ‖⟪a, c⟫_ℂ‖ ^ 2
    t ≤ 1 / 3 ∧ rDet (reflectComponent a c) = 8 / 15 * t * (1 - t) ∧
      rDet (reflectComponent a c) ≤ 16 / 135 ∧
      (rDet (reflectComponent a c) = 16 / 135 ↔ cayleyRayAt a c) := by
  obtain ⟨η, hη, g, hg, hag⟩ := Measure.exists_phase_of_rDet_max ha hr
  obtain ⟨hformula, hmax, heq⟩ := Measure.reflection hg hη a hag
  have ht : ‖⟪a, c⟫_ℂ‖ ^ 2 ≤ 1 / 3 := hag ▸ Measure.overlap_phase_le hg hη hc
  have hle : rDet (reflectComponent a c) ≤ 16 / 135 := hmax.2 ⟨c, hc, rfl⟩
  refine ⟨ht, hformula c hc, hle, ?_⟩
  rw [reflectComponent, heq c hc]
  constructor
  · intro he
    let t := (Real.sqrt 3 : ℂ)⁻¹
    let α := ⟪a, c⟫_ℂ
    have ht0 : t ≠ 0 := by simp [t]
    have hnorm : ‖α‖ = ‖t‖ := by
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
      exact he.trans Measure.norm_sqrt3_inv_sq.symm
    have hα0 : α ≠ 0 := by
      intro h
      rw [h, norm_zero] at hnorm
      exact ht0 (norm_eq_zero.mp hnorm.symm)
    let ζ := α / t
    have hζ : ‖ζ‖ = 1 := by rw [show ζ = α / t from rfl, norm_div, hnorm, div_self (norm_ne_zero_iff.mpr ht0)]
    have hζ0 : ζ ≠ 0 := div_ne_zero hα0 ht0
    let p := ζ⁻¹ • c
    have hp : IsCoherent p := Measure.isCoherent_smul (by rw [norm_inv, hζ, inv_one]) hc
    have hpair : ⟪a, p⟫_ℂ = t := by
      rw [show p = ζ⁻¹ • c from rfl, inner_smul_right]
      change (α / t)⁻¹ * α = t
      field_simp
    have hid := (Measure.idempotent_iff_coherent_e ha hr p).mpr ⟨hp, hpair⟩
    refine ⟨ζ, p, hζ, ?_, hid⟩
    rw [show p = ζ⁻¹ • c from rfl, smul_smul, mul_inv_cancel₀ hζ0, one_smul]
  · rintro ⟨ζ, p, hζ, rfl, hp⟩
    obtain ⟨-, ht⟩ := (Measure.idempotent_iff_coherent_e ha hr p).mp hp
    rw [inner_smul_right, norm_mul, hζ, one_mul, ht, Measure.norm_sqrt3_inv_sq]

/-- At the unit maximizer `e₀`, the Fourier image of a real representative is
a primitive idempotent exactly when its ray belongs to the compact Cayley plane. -/
theorem cayleyRayAt_e0_iff_fourier_primitive (c : Space 3 3) :
    cayleyRayAt e0 c ↔
      ∃ (ζ : ℂ) (p : Space 3 3), ‖ζ‖ = 1 ∧ c = ζ • p ∧
        p ∈ Jset ∧ Model.IsPrimitiveIdempotent (Model.thetaReal p) := by
  constructor
  · rintro ⟨ζ, p, hζ, hp, hfix, hsq, ht⟩
    rw [Measure.tauE_e0] at hfix
    rw [Measure.jmulE_e0] at hsq
    rw [Measure.trE_e0] at ht
    have hJ : p ∈ Jset := hfix
    refine ⟨ζ, p, hζ, hp, hJ, (Model.primitive_idempotent_iff_trace_one _).mpr ⟨?_, ?_⟩⟩
    · rw [← Model.thetaReal_jmul hJ hJ, hsq]
    · exact_mod_cast (Model.thetaReal_trace hJ).trans ht
  · rintro ⟨ζ, p, hζ, hc, hJ, hp⟩
    obtain ⟨hsq, ht⟩ := (Model.primitive_idempotent_iff_trace_one _).mp hp
    have hs : jmul p p = p := Model.thetaReal_bijOn.injOn (Measure.jmul_mem_Jset hJ hJ) hJ
      ((Model.thetaReal_jmul hJ hJ).trans hsq)
    have htr : ⟪one, p⟫_ℂ = 1 := by rw [← Model.thetaReal_trace hJ, ht, Complex.ofReal_one]
    exact ⟨ζ, p, hζ, hc, (Measure.tauE_e0 p).trans hJ,
      (Measure.jmulE_e0 p p).trans hs, (Measure.trE_e0 p).trans htr⟩

/-- At a transported maximizer, the real representative is primitive in the
Albert algebra reconstructed from the probabilities. -/
theorem cayleyRayAt_phase_iff_albert_primitive {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6) (c : Space 3 3) :
    cayleyRayAt (ξ • g e0) c ↔
      ∃ (η : ℂ) (p : Space 3 3), ‖η‖ = 1 ∧ c = η • p ∧
        p ∈ Maximum.realSpan (ξ • g e0) ∧
          Model.IsPrimitiveIdempotent (Maximum.toAlbert ξ g p) := by
  let a := ξ • g e0
  let T := Maximum.toAlbert ξ g
  have ha : ‖a‖ = 1 := by rw [Measure.norm_phase hξ, Measure.norm_e0]
  have hr : rDet a = 2 / 15 := by rw [Measure.rDet_phase hg hξ, Measure.rDet_e0]
  obtain ⟨hbij, hone, hmul⟩ := Maximum.albert_isomorphism hξ hg
  change T (oneE a) = hermitianOne at hone
  have hUnit : oneE a ∈ Maximum.realSpan a := by
    rw [show a = ξ • g e0 from rfl, Measure.oneE_phase, Maximum.span_phase hξ hg]
    exact Measure.tauMap_one
  have htrace {p : Space 3 3} (hp : p ∈ Maximum.realSpan a) :
      (jordanTrace (T p) : ℂ) = trE a p := by
    obtain ⟨-, hident, ht⟩ := hmul (oneE a) hUnit p hp
    rw [Maximum.unit_left ha hr, hone] at hident
    rw [hone, ← hident] at ht
    exact ht
  constructor
  · rintro ⟨η, p, hη, hc, hfix, hsq, ht⟩
    have hp : p ∈ Maximum.realSpan a := (Maximum.mem_realSpan ha hr).mpr hfix
    refine ⟨η, p, hη, hc, hp, (Model.primitive_idempotent_iff_trace_one _).mpr ⟨?_, ?_⟩⟩
    · rw [← (hmul p hp p hp).2.1, hsq]
    · exact_mod_cast (htrace hp).trans ht
  · rintro ⟨η, p, hη, hc, hp, hprim⟩
    obtain ⟨hsq, ht⟩ := (Model.primitive_idempotent_iff_trace_one _).mp hprim
    obtain ⟨hclosed, hprod, -⟩ := hmul p hp p hp
    refine ⟨η, p, hη, hc, (Maximum.mem_realSpan ha hr).mp hp,
      hbij.injOn hclosed hp (hprod.trans hsq), ?_⟩
    rw [← htrace hp, ht, Complex.ofReal_one]

/-- Equivalently, undo the common frame and phase before taking the Fourier model. -/
theorem cayleyRayAt_phase_iff_fourier_primitive {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6) (c : Space 3 3) :
    cayleyRayAt (ξ • g e0) c ↔
      ∃ (η : ℂ) (p : Space 3 3), ‖η‖ = 1 ∧ c = η • (ξ • g p) ∧
        p ∈ Jset ∧ Model.IsPrimitiveIdempotent (Model.thetaReal p) := by
  rw [cayleyRayAt_phase_iff_albert_primitive hξ hg]
  constructor
  · rintro ⟨η, w, hη, hc, hw, hprim⟩
    obtain ⟨p, rfl⟩ := Measure.exists_phase_eq hξ g w
    rw [Maximum.span_phase hξ hg] at hw
    rw [Maximum.toAlbert_phase hξ] at hprim
    exact ⟨η, p, hη, hc, hw, hprim⟩
  · rintro ⟨η, p, hη, hc, hp, hprim⟩
    refine ⟨η, ξ • g p, hη, hc, (Maximum.span_phase hξ hg p).mpr hp, ?_⟩
    simpa only [Maximum.toAlbert_phase hξ] using hprim

/-- For any unit maximizer, equality is membership in the primitive rays of
the Fourier real Albert model after simultaneous transport. -/
theorem triangle_reflection_primitive {a c : Space 3 3}
    (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15) (hc : IsCoherent c) :
    rDet (reflectComponent a c) = 16 / 135 ↔
      ∃ (ξ : ℂ) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3), ‖ξ‖ = 1 ∧ g ∈ compactE6 ∧
        a = ξ • g e0 ∧ ∃ (η : ℂ) (p : Space 3 3), ‖η‖ = 1 ∧ c = η • (ξ • g p) ∧
          p ∈ Jset ∧ Model.IsPrimitiveIdempotent (Model.thetaReal p) := by
  rw [(triangle_reflection ha hr hc).2.2.2]
  constructor
  · intro h
    obtain ⟨ξ, hξ, g, hg, rfl⟩ := Measure.exists_phase_of_rDet_max ha hr
    exact ⟨ξ, g, hξ, hg, rfl, (cayleyRayAt_phase_iff_fourier_primitive hξ hg c).mp h⟩
  · rintro ⟨ξ, g, hξ, hg, rfl, h⟩
    exact (cayleyRayAt_phase_iff_fourier_primitive hξ hg c).mpr h

/-- The state `E11`, whose only block is a rank-one first link, attains equality under the
reflection along `e₀` and has zero probability after reversal of that link. -/
theorem E11_two_operations :
    IsCoherent E11 ∧ cayleyRayAt e0 E11 ∧
      rDet (reflectComponent e0 E11) = 16 / 135 ∧ rDet (reverseFirst E11) = 0 := by
  have hc := Measure.isCoherent_E11
  have h := (triangle_reflection Measure.norm_e0 Measure.rDet_e0 hc).2.2.2
  have hreflect : rDet (reflectComponent e0 E11) = 16 / 135 :=
    (Measure.rDet_reflection_e0_eq_iff hc).mpr
      (by rw [Measure.inner_e0_E11, Measure.norm_sqrt3_inv_sq])
  have hflip : reverseFirst E11 = (-1 : ℂ) • E11 := by
    rw [neg_one_smul]
    apply Core.ext_block
    intro l
    fin_cases l <;> simp [reverseFirst, E11]
  refine ⟨hc, h.mp hreflect, hreflect, ?_⟩
  rw [hflip, Measure.rDet_smul, Triangle.rDet_eq, Measure.qMap_E11]
  simp

/-- The matrix obtained by reflecting the first-link coordinate of `E11` along `e0`. -/
theorem E11_componentReflection_blocks :
    reflectComponent e0 E11 =
      ofBlocks ![Matrix.diagonal ![1 / 3, -2 / 3, -2 / 3], 0, 0] := by
  have hc : 2 * (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ = 2 / 3 := by
    rw [mul_assoc, ← pow_two, Measure.sqrt3_inv_sq]
    ring
  rw [reflectComponent, Measure.inner_e0_E11]
  conv_lhs => rw [e0, smul_smul, hc]
  apply Core.ext_block
  intro l
  fin_cases l
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [E11, one, Matrix.single_apply, Matrix.diagonal_apply]
  · simp [E11, one]
  · simp [E11, one]

/-- The traceless special unitary diagonal link used in `rem:two-operations`. -/
def D : SpecialUnitary :=
  ⟨Matrix.diagonal ![1, omega, omega ^ 2], by
    have ho : omega * omega ^ 2 = 1 := by
      rw [show omega * omega ^ 2 = omega ^ 3 by ring, omega_cube]
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
    · change (Matrix.diagonal ![1, omega, omega ^ 2])ᴴ * Matrix.diagonal ![1, omega, omega ^ 2] = 1
      have hdiag : (Matrix.diagonal ![1, omega, omega ^ 2])ᴴ =
          Matrix.diagonal (fun i => star (![1, omega, omega ^ 2] i)) := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, Ne.symm]
      rw [hdiag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      fin_cases i <;> simp [ho, mul_comm]
    · rw [Matrix.det_diagonal, Fin.prod_univ_three]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, one_mul] using ho⟩

theorem D_trace : (D : Link).trace = 0 := by
  change (Matrix.diagonal ![1, omega, omega ^ 2]).trace = 0
  rw [Matrix.trace_diagonal, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination omega_sq_add_omega_add_one

/-- The reference state `(D,D†,I)/3`. -/
def Dtriangle : Space 3 3 := closedTriangle D D⁻¹

theorem Dtriangle_blocks :
    Dtriangle = (1 / 3 : ℂ) • ofBlocks ![(D : Link), (D : Link)ᴴ, 1] := by
  have h : (D : Link) * ((D⁻¹ : SpecialUnitary) : Link) = 1 := Core.su_mul_star_self D
  simp only [Dtriangle, closedTriangle, h, Matrix.conjTranspose_one]
  rfl

/-- The reflection along `e₀` fixes the zero `(D,D†,I)/3`. The reversal of its first link attains
the bound. -/
theorem Dtriangle_two_operations :
    IsCoherent Dtriangle ∧ ⟪e0, Dtriangle⟫_ℂ = 0 ∧
      reflectComponent e0 Dtriangle = Dtriangle ∧
      rDet (reflectComponent e0 Dtriangle) = 0 ∧
      rDet (reverseFirst Dtriangle) = 16 / 135 := by
  obtain ⟨g, hg⟩ := closedTriangle_refState D D⁻¹
  have hn : ‖Dtriangle‖ = 1 := by rw [Dtriangle, hg, Core.norm_refState (by decide) (by decide)]
  have hz : rDet Dtriangle = 0 := by rw [Dtriangle, hg, Triangle.rDet_refState]
  have hc : IsCoherent Dtriangle := by
    apply (Triangle.isCoherent_iff Dtriangle).mpr
    refine ⟨hn, ?_⟩
    rw [Triangle.rDet_eq] at hz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have ht := inner_e0_closedTriangle 1 D D⁻¹
  rw [one_smul, D_trace, mul_zero, mul_zero, mul_zero] at ht
  have hreflect : reflectComponent e0 Dtriangle = Dtriangle := by
    rw [reflectComponent, show ⟪e0, Dtriangle⟫_ℂ = 0 from ht, mul_zero, zero_smul, sub_zero]
  refine ⟨hc, ht, hreflect, (by rw [hreflect, hz]), (triangle_recovery hn hz).2.mpr ?_⟩
  exact ⟨1, D, D⁻¹, norm_one, (one_smul ℂ Dtriangle).symm⟩

end QuantumLoops.Recovery
