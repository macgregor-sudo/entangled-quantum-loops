/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Excess.Weighted
public import QuantumLoops.Measure.Symmetry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The two signs at a maximizer

The real directions and the cubic are defined from the test. The involution
serves to identify those directions with the traceless real subspace. The two
angles with tangent `±√2` give the required weights in the probability formula.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate
open Challenge.EntangledLoops QuantumLoops.Measure QuantumLoops.Excess

namespace QuantumLoops.Maximum

/-- The real directions `L_a` at `a`, using only the probabilities of normalized inputs. -/
def directions (a : Space 3 3) : Set (Space 3 3) :=
  {v | ⟪a, v⟫_ℂ = 0 ∧ (v = 0 ∨ excess a ((‖v‖ : ℂ)⁻¹ • v) = 0)}

/-- The signed difference of the two measured probabilities, normalized by the optimal power. On
unit vectors of `L_a` it is the cubic `F_a` of the paper, here called the contrast. -/
def contrast (a v : Space 3 3) : ℝ := 135 / 16 * (Rminus a v - Rplus a v)

variable {a v : Space 3 3}

theorem tauE_zero (a : Space 3 3) : tauE a 0 = 0 := by
  simpa using tauE_smul a 0 0

/-- At a maximizer the real directions are precisely the orthogonal vectors
fixed by the involution associated with that maximizer. -/
theorem mem_directions (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15) :
    v ∈ directions a ↔ ⟪a, v⟫_ℂ = 0 ∧ tauE a v = v := by
  change (_ ∧ _) ↔ _
  refine and_congr_right fun h0 => ?_
  by_cases hz : v = 0
  · simp [hz, tauE_zero]
  have hn : (‖v‖ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hz)
  have hperp : ⟪a, (‖v‖ : ℂ)⁻¹ • v⟫_ℂ = 0 := by rw [inner_smul_right, h0, mul_zero]
  rw [or_iff_right hz, excess_eq_fourPoint, mul_eq_zero, or_iff_right (by norm_num : (2:ℝ)/9 ≠ 0),
    fourPoint_maximizer_eq_zero_iff ha hr hperp, tauE_smul, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, smul_right_inj hn]

/-- The directions form a 26-dimensional real vector space. -/
theorem directions_dimension (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15) :
    ∃ L : Submodule ℝ (Space 3 3), (L : Set (Space 3 3)) = directions a ∧
      Module.finrank ℝ L = 26 := by
  obtain ⟨I, hI, hD, -⟩ := exists_fourPoint_zero_set ha hr
  refine ⟨LinearMap.range I.toLinearMap, ?_, hD⟩
  change Set.range I = _
  rw [hI]
  ext v
  rw [Set.mem_ofPred_eq, mem_directions ha hr]
  exact and_congr_right (fun hv => fourPoint_maximizer_eq_zero_iff ha hr hv)

/-- The two angles giving weights one and two have the same cosine
and opposite sines. -/
private theorem angles : ∃ t : ℝ, Real.cos t = (Real.sqrt 3)⁻¹ ∧
    Real.sin t = (Real.sqrt 3)⁻¹ * Real.sqrt 2 := by
  refine ⟨Real.arctan (Real.sqrt 2), ?_, ?_⟩
  · rw [Real.cos_arctan, Real.sq_sqrt (by norm_num), one_div]
    norm_num
  · rw [Real.sin_arctan, Real.sq_sqrt (by norm_num), div_eq_inv_mul]
    norm_num

/-- At a unit real direction the sum is fixed and the difference gives
the real part of the cubic defined by the sharp map. -/
theorem readings_eq (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15)
    (hv : v ∈ directions a) (h1 : ‖v‖ = 1) :
    Rplus a v = 8 / 135 * (1 - (FE a v).re) ∧
    Rminus a v = 8 / 135 * (1 + (FE a v).re) := by
  obtain ⟨h0, hfix⟩ := (mem_directions ha hr).1 hv
  have h := (FE_angular_e ha hr v hfix h0 h1).2
  obtain ⟨t, hc, hs⟩ := angles
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h3' : Real.sqrt 3 ≠ 0 := by positivity
  constructor
  · have hp := h t
    rw [hc, hs, Complex.ofReal_mul, Complex.ofReal_inv,
      mul_smul, ← smul_add] at hp
    rw [Rplus, hp]
    field_simp
    ring_nf
    norm_num [show (Real.sqrt 2)^4 = 4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, h2]; norm_num,
      show (Real.sqrt 3)^4 = 9 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, h3]; norm_num]
    ring
  · have hm := h (-t)
    rw [Real.cos_neg, Real.sin_neg, hc, hs, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_inv, neg_smul, mul_smul, ← sub_eq_add_neg, ← smul_sub] at hm
    rw [Rminus, hm]
    field_simp
    ring_nf
    norm_num [show (Real.sqrt 2)^4 = 4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, h2]; norm_num,
      show (Real.sqrt 3)^4 = 9 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, h3]; norm_num]
    ring

/-- On the unit sphere the contrast agrees with the algebraic cubic. -/
theorem contrast_eq (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15)
    (hv : v ∈ directions a) (h1 : ‖v‖ = 1) :
    contrast a v = (FE a v).re := by
  obtain ⟨hp, hm⟩ := readings_eq ha hr hv h1
  rw [contrast, hp, hm]
  ring

/-- The sum and both detection probabilities in terms of their normalized difference. -/
theorem readings (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15)
    (hv : v ∈ directions a) (h1 : ‖v‖ = 1) :
    Rplus a v + Rminus a v = 16 / 135 ∧
    Rplus a v = 8 / 135 * (1 - contrast a v) ∧
    Rminus a v = 8 / 135 * (1 + contrast a v) := by
  rw [contrast_eq ha hr hv h1]
  obtain ⟨hp, hm⟩ := readings_eq ha hr hv h1
  exact ⟨by rw [hp, hm]; ring, hp, hm⟩


/-- Transport to `J ∩ e₀⊥` preserves the contrast.
Only the transported vector enters the cubic on the right. -/
theorem contrast_transport {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6)
    (hv : v ∈ J0) (hn : ‖v‖ = 1) :
    contrast (ζ • g e0) (ζ • g v) = (3 * (Real.sqrt 6 : ℂ) * Ncubic v).re := by
  have ha : ‖ζ • g e0‖ = 1 := by rw [norm_phase hζ, norm_e0]
  have hr : rDet (ζ • g e0) = 2 / 15 := by rw [rDet_phase hg hζ, rDet_e0]
  have hd : ζ • g v ∈ directions (ζ • g e0) := by
    rw [mem_directions ha hr, inner_phase hζ, tauE_phase_eq_self_iff hg hζ]
    exact ⟨by rw [e0, inner_smul_left, hv.2, mul_zero], hv.1⟩
  rw [contrast_eq ha hr hd (by rw [norm_phase hζ, hn]), FE_phase hg hζ, FE_e0_eq]

/-- The contrast attains exactly the values in the closed interval
from `-1` to `1`. -/
theorem contrast_range (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15) :
    contrast a '' {v | v ∈ directions a ∧ ‖v‖ = 1} = Set.Icc (-1) 1 := by
  rw [← image_FE_e ha hr]
  ext r
  constructor
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    obtain ⟨h0, hfix⟩ := (mem_directions ha hr).1 hx
    exact ⟨x, ⟨hfix, h0, hn⟩, (contrast_eq ha hr hx hn).symm⟩
  · rintro ⟨x, ⟨hfix, h0, hn⟩, rfl⟩
    have hx := (mem_directions ha hr).2 ⟨h0, hfix⟩
    exact ⟨x, ⟨hx, hn⟩, contrast_eq ha hr hx hn⟩

end QuantumLoops.Maximum
