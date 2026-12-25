/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Square.Blocks
public import QuantumLoops.Measure.Structure
public import QuantumLoops.Measure.AlbertCoordinates
public import QuantumLoops.Square.Forms
public import QuantumLoops.Triangle.Q
public import QuantumLoops.Measure.Extremes

/-!
# The Peirce zero space at `(E₁₁, 0, 0)` and the ten forms

Let
`p = (E₁₁, 0, 0)`, a primitive idempotent of `(J, ∘)`. The Peirce space of `ℂ²⁷` on which `p` acts by
zero is ten-dimensional, and for every tangent direction `x` at `p` (a vector with `dq(p) x = 0` and
`⟪p, x⟫ = 0`, that is `x = ι y` for `y ∈ H_{4,2}`) the sharp `x^#` lies in it, with the ten forms of
the square as its coordinates.

## Main results

* `jmul_E11_apply`: the Jordan product `p ∘ z` in coordinates.
* `jmul_E11_eq_zero_iff`: `p ∘ z = 0` exactly when `z = S j w` for some `w ∈ ℂ¹⁰`, with `S` the
  exchange of blocks 1 and 2 and `j` the placement of the ten coordinates in `ℂ²⁷` (`jPlace`);
  `S ∘ j` is an isometry (`norm_swapBlocks_jPlace`), so this Peirce space is a copy of `ℂ¹⁰`.
* `sharpMap_iotaE11`: `(ι y)^# = S j (P, R, ρ₁, ρ₂)`.
* `jmul_E11_sharpMap_iotaE11`: `p ∘ (ι y)^# = 0`.
* `sharp_of_tangent_E11`: the same for every `h` with `p ♯ h = 0` and `⟪p, h⟫ = 0`, written with the
  polarized sharp map: such an `h` is `ι y`, and `h^# = S j (P, R, ρ₁, ρ₂)(y)` lies in the Peirce zero
  space.
* `jmul_E11_one_sub_E11`: `𝟏 − p` lies in the Peirce zero space.
* `rDet_cos_smul_E11_add_sin_smul_iotaE11_eq`: along a tangent direction `v = ι y` at the unit zero
  `p`, `r(cos t · p + sin t · v) = (4/5) sin⁴ t · r₁₀(y)`; the steps are
  `qMap_smul_E11_add_smul_iotaE11` (`q(a p + b ι y) = b² q(ι y)`), the general great-circle formula
  `Measure.rDet_cos_smul_add_sin_smul` and `rDet_iotaE11`.
* `qMap_polar_E11_eq_zero_iff`, `finrank_span_E11_sup_range_iotaE11`: the kernel of the polarized
  map `h ↦ q(p + h) − q(p) − q(h)` is `span{p} ⊕ range ι`, of dimension `17`.

This calculation concerns the Peirce space of one point. It requires no finite configuration.

## References

* P.-E. Chaput and J. Maubon, *Maximal representations of cocompact complex hyperbolic lattices,
  a uniform approach* (2019), Sect. 5.2.1. The grading `1 + 16 + 10` at `(E₁₁, 0, 0)` is computed here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops
open QuantumLoops.Square QuantumLoops.Measure

namespace QuantumLoops.Outlook

/-- The Jordan product with `p = (E₁₁, 0, 0)` in coordinates: on `z = (X, Y, Z)` it keeps `X₀₀`,
halves the rest of the first row and column of `X` and kills its lower right block, keeps half of
rows `1, 2` of `Y` and half of columns `1, 2` of `Z`. -/
theorem jmul_E11_apply (z : Space 3 3) :
    jmul E11 z = ofBlocks ![
      !![z (0, 0, 0), (1 / 2 : ℂ) * z (0, 0, 1), (1 / 2 : ℂ) * z (0, 0, 2);
        (1 / 2 : ℂ) * z (0, 1, 0), 0, 0;
        (1 / 2 : ℂ) * z (0, 2, 0), 0, 0],
      !![0, 0, 0;
        (1 / 2 : ℂ) * z (1, 1, 0), (1 / 2 : ℂ) * z (1, 1, 1), (1 / 2 : ℂ) * z (1, 1, 2);
        (1 / 2 : ℂ) * z (1, 2, 0), (1 / 2 : ℂ) * z (1, 2, 1), (1 / 2 : ℂ) * z (1, 2, 2)],
      !![0, (1 / 2 : ℂ) * z (2, 0, 1), (1 / 2 : ℂ) * z (2, 0, 2);
        0, (1 / 2 : ℂ) * z (2, 1, 1), (1 / 2 : ℂ) * z (2, 1, 2);
        0, (1 / 2 : ℂ) * z (2, 2, 1), (1 / 2 : ℂ) * z (2, 2, 2)]] := by
  ext ⟨l, i, j⟩
  simp only [jmul, jsq, inner_one_eq, sharpMap, E11, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [ofBlocks, one, block, Matrix.adjugate_fin_three, Matrix.single_apply, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> ring

/-- The coordinates in `ℂ¹⁰` of a vector of the Peirce zero space, read off so that
`z = S j w` (`jmul_E11_eq_zero_iff`). -/
def peirceZeroCoords (z : Space 3 3) : EuclideanSpace ℂ Var10 :=
  WithLp.toLp 2 fun v => match v with
    | Sum.inl (Sum.inl (i, j)) => -z (0, i.succ, j.succ)
    | Sum.inl (Sum.inr (i, j)) =>
        if j = 0 then z (2, i.succ, 0) else if i = 0 then -z (1, 0, 2) else z (1, 0, 1)
    | Sum.inr k => if k = 0 then z (2, 0, 0) else z (1, 0, 0)

/-- The Peirce space of `p = (E₁₁, 0, 0)` for the eigenvalue `0` is the image of `ℂ¹⁰` under the
placement `j` (`jPlace`) of the ten coordinates followed by the exchange `S` of blocks 1 and 2. -/
theorem jmul_E11_eq_zero_iff (z : Space 3 3) :
    jmul E11 z = 0 ↔ ∃ w : EuclideanSpace ℂ Var10, z = swapBlocks (jPlace w) := by
  constructor
  · intro h
    have e : ∀ l i j : Fin 3, (jmul E11 z) (l, i, j) = 0 := fun l i j => by rw [h]; rfl
    simp only [jmul_E11_apply] at e
    -- the seventeen coordinates outside the ten placed positions vanish
    have c000 := e 0 0 0
    have c001 := e 0 0 1
    have c002 := e 0 0 2
    have c010 := e 0 1 0
    have c020 := e 0 2 0
    have c110 := e 1 1 0
    have c111 := e 1 1 1
    have c112 := e 1 1 2
    have c120 := e 1 2 0
    have c121 := e 1 2 1
    have c122 := e 1 2 2
    have c201 := e 2 0 1
    have c202 := e 2 0 2
    have c211 := e 2 1 1
    have c212 := e 2 1 2
    have c221 := e 2 2 1
    have c222 := e 2 2 2
    simp [ofBlocks] at c000 c001 c002 c010 c020 c110 c111 c112 c120
    simp [ofBlocks] at c121 c122 c201 c202 c211 c212 c221 c222
    refine ⟨peirceZeroCoords z, ?_⟩
    ext ⟨l, i, j⟩
    fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp [swapBlocks, jPlace_apply, jFun, peirceZeroCoords, ofBlocks, block, *]
  · rintro ⟨w, rfl⟩
    rw [jmul_E11_apply]
    ext ⟨l, i, j⟩
    fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp [swapBlocks, jPlace_apply, jFun, ofBlocks, block]

/-- `S ∘ j` is an isometry, so the Peirce zero space at `p` is ten-dimensional. -/
theorem norm_swapBlocks_jPlace (w : EuclideanSpace ℂ Var10) : ‖swapBlocks (jPlace w)‖ = ‖w‖ := by
  rw [norm_swapBlocks, LinearIsometry.norm_map]

/-- In the coordinates of the
restriction to `(E₁₁, 0, 0)`, the sharp of a tangent direction `ι y` is `S j (P, R, ρ₁, ρ₂)`; its
components are the ten forms of the square. -/
theorem sharpMap_iotaE11 (y : Space 4 2) :
    sharpMap (iotaE11 y) = swapBlocks (jPlace (formsVec10 y)) := by
  rw [sharpMap_eq_swap_qMap, qMap_iotaE11_eq_jPlace]

/-- The identity `p ∘ (ι y)^# = 0` shows that the
sharp of every tangent direction at `p = (E₁₁, 0, 0)` lies in the Peirce space on which `p` acts by
zero. -/
theorem jmul_E11_sharpMap_iotaE11 (y : Space 4 2) : jmul E11 (sharpMap (iotaE11 y)) = 0 :=
  (jmul_E11_eq_zero_iff _).2 ⟨formsVec10 y, sharpMap_iotaE11 y⟩

/-- The general form: every `h` with `p ♯ h = 0` (the polarized sharp map at `p = (E₁₁, 0, 0)`) and
`⟪p, h⟫ = 0` is `ι y` for some `y ∈ H_{4,2}`, and `h^# = S j (P, R, ρ₁, ρ₂)(y)` lies in the Peirce
zero space of `p`. -/
theorem sharp_of_tangent_E11 (h : Space 3 3) (hq : sharpPol E11 h = 0) (hi : ⟪E11, h⟫_ℂ = 0) :
    ∃ y : Space 4 2, h = iotaE11 y ∧ sharpMap h = swapBlocks (jPlace (formsVec10 y)) ∧
      jmul E11 (sharpMap h) = 0 := by
  -- `p ♯ h` is `q(p + h) − q(p) − q(h)` with blocks 1 and 2 exchanged
  have hs : sharpPol E11 h = swapBlocks (qMap (E11 + h) - qMap E11 - qMap h) := by
    simp only [sharpPol, sharpMap_eq_swap_qMap]
    ext ⟨l, i, j⟩
    fin_cases l <;> simp [swapBlocks, ofBlocks, block]
  have hq' : qMap (E11 + h) - qMap E11 - qMap h = 0 := by
    rw [hs] at hq
    rw [← swapBlocks_swapBlocks (qMap (E11 + h) - qMap E11 - qMap h), hq]
    ext ⟨l, i, j⟩
    fin_cases l <;> simp [swapBlocks, ofBlocks]
  -- so `h` is a tangent direction, the image of some `y` under `ι`
  obtain ⟨y, rfl⟩ := (mem_range_iotaE11_iff h).2 ⟨hq', hi⟩
  exact ⟨y, rfl, sharpMap_iotaE11 y, jmul_E11_sharpMap_iotaE11 y⟩

/-- `𝟏 − p` lies in the Peirce zero space of `p = (E₁₁, 0, 0)`. -/
theorem jmul_E11_one_sub_E11 : jmul E11 (one - E11) = 0 := by
  rw [jmul_E11_apply]
  ext ⟨l, i, j⟩
  fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [one, E11, ofBlocks]

/-! ## The detection probability along a tangent direction at `(E₁₁, 0, 0)` -/

/-- On the plane spanned by `p = (E₁₁, 0, 0)` and a tangent direction `ι y`, the quadratic map `q`
sees only the tangent part: `q(a p + b ι y) = b² q(ι y)`. This holds because `q(p) = 0` and the
polarization `q(p, ι y)` vanishes. -/
theorem qMap_smul_E11_add_smul_iotaE11 (a b : ℂ) (y : Space 4 2) :
    qMap (a • E11 + b • iotaE11 y) = b ^ 2 • qMap (iotaE11 y) := by
  ext ⟨l, i, j⟩
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [iotaE11_apply, qMap, E11, iotaFun, ofBlocks, block, Matrix.adjugate_fin_three,
      Matrix.single_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- `r(ι y) = (4/5) r₁₀(y)`: the triangle's detection probability at a tangent direction at
`(E₁₁, 0, 0)` is `4/5` of the square's detection probability of `Π₁₀` (`cor:compression-everywhere` on the
diagonal). -/
theorem rDet_iotaE11 (y : Space 4 2) : rDet (iotaE11 y) = 4 / 5 * detectionProbability Pi10 y := by
  rw [Triangle.rDet_eq, norm_sq_qMap_iotaE11, detectionProbability_Pi10]
  ring

/-- The formula along a tangent direction at the unit zero: with `p = (E₁₁, 0, 0)` and `v = ι y`,
`r(cos t · p + sin t · v) = (4/5) sin⁴ t · r₁₀(y)`. -/
theorem rDet_cos_smul_E11_add_sin_smul_iotaE11_eq (y : Space 4 2) (t : ℝ) :
    rDet ((Real.cos t : ℂ) • E11 + (Real.sin t : ℂ) • iotaE11 y) =
      4 / 5 * Real.sin t ^ 4 * detectionProbability Pi10 y := by
  have hB : qPolarization E11 (iotaE11 y) = 0 := by
    have h := qMap_smul_E11_add_smul_iotaE11 1 1 y
    rw [one_smul, one_smul, one_pow, one_smul] at h
    rw [qPolarization, h, Measure.qMap_E11]
    abel
  rw [rDet_cos_smul_add_sin_smul Measure.qMap_E11 hB t, rDet_iotaE11]
  ring

/-! ## The kernel of the polarization at `(E₁₁, 0, 0)` -/

/-- The polarization `h ↦ q(p + h) − q(p) − q(h)` at `p = (E₁₁, 0, 0)` does not see the component
of `h` along `p`. -/
theorem qMap_polar_E11_sub_smul (h : Space 3 3) (a : ℂ) :
    qMap (E11 + (h - a • E11)) - qMap E11 - qMap (h - a • E11) =
      qMap (E11 + h) - qMap E11 - qMap h := by
  ext ⟨l, i, j⟩
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [qMap, E11, ofBlocks, block, Matrix.adjugate_fin_three, Matrix.single_apply,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The kernel of the polarized map `h ↦ q(p + h) − q(p) − q(h)` at `p = (E₁₁, 0, 0)` is
`span{p} ⊕ range ι`. -/
theorem qMap_polar_E11_eq_zero_iff (h : Space 3 3) :
    qMap (E11 + h) - qMap E11 - qMap h = 0 ↔
      h ∈ Submodule.span ℂ {E11} ⊔ LinearMap.range iotaE11.toLinearMap := by
  constructor
  · intro hq
    -- remove the component `a = ⟪p, h⟫` along `p`; the rest is tangent
    set a := ⟪E11, h⟫_ℂ
    have hq' := (qMap_polar_E11_sub_smul h a).trans hq
    have hi : ⟪E11, h - a • E11⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, Measure.inner_E11_self, mul_one, sub_self]
    have hr := (mem_range_iotaE11_iff _).2 ⟨hq', hi⟩
    have : h = a • E11 + (h - a • E11) := by abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) hr
  · intro hmem
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    obtain ⟨y, rfl⟩ := hw
    have h1 := qMap_polar_E11_sub_smul (a • E11 + iotaE11 y) a
    rw [add_sub_cancel_left] at h1
    change qMap (E11 + (a • E11 + iotaE11 y)) - qMap E11 - qMap (a • E11 + iotaE11 y) = 0
    rw [← h1]
    exact qMap_polar_E11_iotaE11 y

/-- The kernel `span{p} ⊕ range ι` of the polarization at `p = (E₁₁, 0, 0)` has dimension `17`. -/
theorem finrank_span_E11_sup_range_iotaE11 :
    Module.finrank ℂ (Submodule.span ℂ {E11} ⊔ LinearMap.range iotaE11.toLinearMap :
      Submodule ℂ (Space 3 3)) = 17 := by
  have hinf : Submodule.span ℂ {E11} ⊓ LinearMap.range iotaE11.toLinearMap = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, y, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx
    have h0 := inner_E11_iotaE11 y
    change ⟪E11, iotaE11 y⟫_ℂ = 0 at h0
    have ha' : a • E11 = iotaE11 y := ha
    rw [Submodule.mem_bot]
    change iotaE11 y = 0
    rw [← ha', inner_smul_right, Measure.inner_E11_self, mul_one] at h0
    rw [← ha', h0, zero_smul]
  have h1 : Module.finrank ℂ (Submodule.span ℂ {E11}) = 1 :=
    finrank_span_singleton (by
      intro h; have := Measure.inner_E11_self; rw [h, inner_zero_left] at this; exact zero_ne_one this)
  have h16 : Module.finrank ℂ (LinearMap.range iotaE11.toLinearMap) = 16 := by
    rw [LinearMap.finrank_range_of_inj iotaE11.injective, finrank_euclideanSpace]
    rfl
  have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ {E11})
    (LinearMap.range iotaE11.toLinearMap)
  rw [hinf, finrank_bot, h1, h16] at this
  omega

end QuantumLoops.Outlook
