/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Maximum.Reconstruction

/-!
# The measured symmetric trilinear form

The finite difference formula is symmetric on the whole ambient space.
On the measured real directions it is also real-linear in each slot.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate
open Challenge.EntangledLoops QuantumLoops.Measure QuantumLoops.Excess

namespace QuantumLoops.Maximum
open QuantumLoops.Model


variable {a x y z w : Space 3 3}

theorem triple_swap₁ (a x y z : Space 3 3) :
    measuredTriple a x y z = measuredTriple a y x z := by
  unfold measuredTriple
  rw [add_comm x y]
  ring

theorem triple_swap₂ (a x y z : Space 3 3) :
    measuredTriple a x y z = measuredTriple a x z y := by
  unfold measuredTriple
  rw [add_right_comm x y z, add_comm y z]
  ring

theorem triple_linear (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15)
    (hx : x ∈ directions a) (hy : y ∈ directions a)
    (hz : z ∈ directions a) (hw : w ∈ directions a) (t : ℝ) :
    measuredTriple a x y (t • z + w) =
      t * measuredTriple a x y z + measuredTriple a x y w := by
  have hd : t • z + w ∈ directions a := by
    rw [mem_directions ha hr] at hz hw ⊢
    rw [← Complex.coe_smul, inner_add_right, inner_smul_right, hz.1, hw.1,
      tauE_add, tauE_smul, Complex.star_def, Complex.conj_ofReal, hz.2, hw.2]
    simp
  have h := (components_product ha hr hx hy).2.2
  rw [← h _ hd, ← h _ hz, ← h _ hw, ← Complex.coe_smul,
    inner_add_left, inner_smul_left, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul]

theorem cubic_smul (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15)
    (hx : x ∈ directions a) (t : ℝ) :
    measuredCubic a (t • x) = t ^ 3 * measuredCubic a x := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max ha hr
  obtain ⟨v, rfl⟩ := exists_phase_eq hζ g x
  replace hx := (directions_phase hζ hg v).1 hx
  have eq : t • ζ • g v = ζ • g (t • v) := by
    rw [smul_comm t, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  rw [eq, measuredCubic_phase hζ hg (J0.smul_mem t hx),
    measuredCubic_phase hζ hg hx, ← Complex.coe_smul, Ncubic_smul, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]
  ring

theorem triple_diagonal (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15)
    (hx : x ∈ directions a) : measuredTriple a x x x = measuredCubic a x / Real.sqrt 6 := by
  have h2 : x + x = (2 : ℝ) • x := (two_smul ℝ _).symm
  have h3 : x + x + x = (3 : ℝ) • x := by module
  rw [measuredTriple, h3, h2, cubic_smul ha hr hx, cubic_smul ha hr hx]
  ring

/-- A scalar unitary belongs to both factors in the symmetry theorem precisely
when the scalar is a cube root of unity. -/
theorem phase_intersection (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    phaseIso ζ hζ ∈ compactE6 ↔ ζ ^ 3 = 1 := by
  change (∀ x, Ncubic (ζ • x) = Ncubic x) ↔ _
  constructor
  · intro h
    simpa only [Ncubic_smul, Ncubic_one, mul_one] using h one
  · intro h x
    rw [Ncubic_smul, h, one_mul]

end QuantumLoops.Maximum
