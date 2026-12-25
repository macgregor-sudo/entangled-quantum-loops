/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Maximum.Product
public import QuantumLoops.Model.Fourier

/-!
# The algebra determined by the probabilities

The scalar component and all traceless components separate points of the
real span. This gives uniqueness of the product before choosing coordinates.
The Fourier model then identifies it with the real Albert algebra.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate
open Challenge.EntangledLoops QuantumLoops.Measure QuantumLoops.Excess

namespace QuantumLoops.Maximum
open QuantumLoops.Model


/-- The real span of the real directions and the identity element at `a`. -/
def realSpan (a : Space 3 3) : Set (Space 3 3) :=
  {w | ∃ t : ℝ, ∃ v ∈ directions a, (t : ℂ) • oneE a + v = w}

variable {a w x y : Space 3 3} {ζ : ℂ} {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3}

theorem directions_phase (hζ : ‖ζ‖ = 1) (hg : g ∈ compactE6) (v : Space 3 3) :
    ζ • g v ∈ directions (ζ • g e0) ↔ v ∈ J0 := by
  have ha : ‖ζ • g e0‖ = 1 := by rw [norm_phase hζ, norm_e0]
  have hr : rDet (ζ • g e0) = 2 / 15 := by rw [rDet_phase hg hζ, rDet_e0]
  rw [mem_directions ha hr, inner_phase hζ, tauE_phase_eq_self_iff hg hζ]
  constructor
  · rintro ⟨h, hv⟩
    exact ⟨hv, by rw [inner_one_eq_mul_inner_e0, h, mul_zero]⟩
  · intro hv
    exact ⟨by rw [e0, inner_smul_left, hv.2, mul_zero], hv.1⟩

/-- The decomposition into the identity element and the traceless subspace at `e₀`. -/
theorem decompose (hw : w ∈ Jset) : ∃ t : ℝ, ∃ v ∈ J0, (t : ℂ) • one + v = w := by
  change tauMap w = w at hw
  have ht := Complex.conj_eq_iff_re.mp ((trUnit_tauMap w).symm.trans (congrArg trUnit hw))
  let t := (trUnit w).re / 3
  refine ⟨t, w - (t : ℂ) • one, ⟨?_, ?_⟩, add_sub_cancel _ _⟩
  · rw [tauMap_sub, tauMap_smul, Complex.conj_ofReal, tauMap_one, hw]
  · rw [inner_sub_right, inner_smul_right]
    change trUnit w - (t : ℂ) * trUnit one = 0
    rw [trUnit_one]
    unfold t
    push_cast
    rw [ht]
    ring

theorem span_phase (hζ : ‖ζ‖ = 1) (hg : g ∈ compactE6) (v : Space 3 3) :
    ζ • g v ∈ realSpan (ζ • g e0) ↔ v ∈ Jset := by
  constructor
  · rintro ⟨t, w, hw, heq⟩
    obtain ⟨y, rfl⟩ := exists_phase_eq hζ g w
    replace hw := (directions_phase hζ hg y).1 hw
    rw [oneE_phase, smul_comm _ ζ, ← map_smul, ← smul_add, ← map_add,
      phase_inj_iff hζ] at heq
    rw [← heq]
    change tauMap _ = _
    rw [tauMap_add, tauMap_smul, Complex.conj_ofReal, tauMap_one, hw.1]
  · intro hv
    obtain ⟨t, w, hw, rfl⟩ := decompose hv
    exact ⟨t, ζ • g w, (directions_phase hζ hg w).2 hw, by
      rw [oneE_phase, smul_comm _ ζ, ← map_smul, ← smul_add, ← map_add]⟩

theorem mem_realSpan (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15) :
    w ∈ realSpan a ↔ tauE a w = w := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max ha hr
  obtain ⟨v, rfl⟩ := exists_phase_eq hζ g w
  rw [span_phase hζ hg, tauE_phase_eq_self_iff hg hζ]
  rfl

/-- Components along the identity element and each real direction specify an element uniquely. -/
def components (a x y w : Space 3 3) : Prop :=
  w ∈ realSpan a ∧ (⟪oneE a, w⟫_ℂ).re = (⟪x, y⟫_ℂ).re ∧
    ∀ z ∈ directions a, (⟪z, w⟫_ℂ).re = measuredTriple a x y z

theorem components_product (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15)
    (hx : x ∈ directions a) (hy : y ∈ directions a) :
    components a x y (jmulE a x y) := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max ha hr
  obtain ⟨v, rfl⟩ := exists_phase_eq hζ g x
  obtain ⟨w, rfl⟩ := exists_phase_eq hζ g y
  replace hx := (directions_phase hζ hg v).1 hx
  replace hy := (directions_phase hζ hg w).1 hy
  rw [jmulE_phase hg hζ]
  refine ⟨(span_phase hζ hg _).2 (jmul_mem_Jset hx.1 hy.1), ?_, ?_⟩
  · rw [oneE_phase, inner_phase hζ, inner_one_jmul, hx.1, inner_phase hζ]
  · intro z hz
    obtain ⟨r, rfl⟩ := exists_phase_eq hζ g z
    rw [inner_phase hζ, measuredTriple_phase hζ hg hx hy ((directions_phase hζ hg _).1 hz)]

theorem components_unique {v : Space 3 3} (hv : components a x y v)
    (hw : components a x y w) : v = w := by
  have orth (z : Space 3 3) (hz : z ∈ realSpan a) :
      (⟪z, v - w⟫_ℂ).re = 0 := by
    obtain ⟨t, r, hr, rfl⟩ := hz
    rw [inner_add_left, inner_smul_left, Complex.conj_ofReal, Complex.add_re,
      Complex.re_ofReal_mul, inner_sub_right, inner_sub_right, Complex.sub_re,
      Complex.sub_re, hv.2.1, hw.2.1, hv.2.2 r hr, hw.2.2 r hr]
    ring
  have eq : (⟪v - w, v - w⟫_ℂ).re = 0 := by
    rw [inner_sub_left, Complex.sub_re, orth v hv.1, orth w hw.1, sub_zero]
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at eq
  exact eq

/-- The defining conditions in `thm:maximum` (c) have exactly one solution. -/
theorem product_unique (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15)
    (hx : x ∈ directions a) (hy : y ∈ directions a) :
    ∃! w, components a x y w :=
  ⟨_, components_product ha hr hx hy, fun _ h =>
    components_unique h (components_product ha hr hx hy)⟩


theorem jmul_unit (z : Space 3 3) : jmul one z = z := by
  have add : sharpMap (one + z) = sharpMap one + sharpMap z + (trUnit z • one - z) := by
    rw [← sharpPol_one_left, sharpPol]
    abel
  have tr : ⟪one, one⟫_ℂ = 3 := trUnit_one
  rw [jmul, jsq, jsq, jsq, add]
  simp only [inner_add_right, inner_sub_right, inner_smul_right, tr, trUnit]
  module

theorem unit_left (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15) (x : Space 3 3) :
    jmulE a (oneE a) x = x := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max ha hr
  obtain ⟨v, rfl⟩ := exists_phase_eq hζ g x
  rw [oneE_phase, jmulE_phase hg hζ, jmul_unit]

/-- Undo the symmetry taking `e₀` to the given maximizer and apply the
mode coordinates. Its restriction to the real span is the required isomorphism. -/
def toAlbert (ζ : ℂ) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) : Space 3 3 →ₗ[ℝ] Hermitian3 :=
  thetaRealLinear.comp
    ((ζ⁻¹ • g.symm.toLinearEquiv.toLinearMap).restrictScalars ℝ)

theorem toAlbert_phase (hζ : ‖ζ‖ = 1) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (x : Space 3 3) :
    toAlbert ζ g (ζ • g x) = thetaReal x := by
  have hn : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; norm_num)
  change thetaReal (ζ⁻¹ • g.symm (ζ • g x)) = _
  rw [map_smul, g.symm_apply_apply, inv_smul_smul₀ hn]

/-- A real linear bijection carrying the identity element to the identity matrix and preserving
the multiplication and trace form. -/
theorem albert_isomorphism (hζ : ‖ζ‖ = 1) (hg : g ∈ compactE6) :
    let a := ζ • g e0
    let T := toAlbert ζ g
    Set.BijOn T (realSpan a) Set.univ ∧ T (oneE a) = hermitianOne ∧
    ∀ x ∈ realSpan a, ∀ y ∈ realSpan a,
      jmulE a x y ∈ realSpan a ∧ T (jmulE a x y) = jordanMul (T x) (T y) ∧
        (jordanTrace (jordanMul (T x) (T y)) : ℂ) = ⟪x, y⟫_ℂ := by
  dsimp only
  refine ⟨⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy h
    obtain ⟨v, rfl⟩ := exists_phase_eq hζ g x
    obtain ⟨w, rfl⟩ := exists_phase_eq hζ g y
    rw [toAlbert_phase hζ, toAlbert_phase hζ] at h
    rw [phase_inj_iff hζ]
    exact thetaReal_bijOn.injOn ((span_phase hζ hg _).1 hx) ((span_phase hζ hg _).1 hy) h
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := thetaReal_bijOn.surjOn hy
    exact ⟨_, (span_phase hζ hg v).2 hv, toAlbert_phase hζ _ _⟩
  · rw [oneE_phase, toAlbert_phase hζ, thetaReal_one]
  · intro x hx y hy
    obtain ⟨v, rfl⟩ := exists_phase_eq hζ g x
    obtain ⟨w, rfl⟩ := exists_phase_eq hζ g y
    replace hx := (span_phase hζ hg _).1 hx
    replace hy := (span_phase hζ hg _).1 hy
    rw [jmulE_phase hg hζ, span_phase hζ hg, toAlbert_phase hζ, toAlbert_phase hζ,
      toAlbert_phase hζ, inner_phase hζ]
    exact ⟨jmul_mem_Jset hx hy, thetaReal_jmul hx hy, thetaReal_inner hx hy⟩

end QuantumLoops.Maximum
