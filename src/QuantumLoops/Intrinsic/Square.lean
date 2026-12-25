/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Square.Optimal
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Recovering the ten forms from the eight entries of the product differences

At a common zero of the eight entries of the product differences `P` and `R`, their differential
fails to be onto exactly when the two determinant differences `ρ₁`, `ρ₂` vanish. We call such zeros
the critical zeros. The quadratic forms vanishing on them recover the square test `Π₁₀`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Matrix

open Challenge.EntangledLoops QuantumLoops.Core QuantumLoops.Square

namespace QuantumLoops.Intrinsic

/-- A complex two by two matrix. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The eight-dimensional space of pairs of product differences `(P, R)`. -/
abbrev RoutePair := M2 × M2

/-- The pair `(P, R)` of product differences of the square. -/
def routeMap (x : Space 4 2) : RoutePair := (pForm x, rForm x)

/-- The term linear in the variation of a product of two blocks. -/
def blockProductDerivative (x h : Space 4 2) (i j : Fin 4) : M2 :=
  block x i * block h j + block h i * block x j

/-- The directional differential of the two product differences at x. -/
def routeDerivative (x : Space 4 2) : Space 4 2 →ₗ[ℂ] RoutePair where
  toFun h := (blockProductDerivative x h 0 1 - (blockProductDerivative x h 2 3).adjugate,
    blockProductDerivative x h 1 2 - (blockProductDerivative x h 3 0).adjugate)
  map_add' h k := by
    apply Prod.ext <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [blockProductDerivative, block, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  map_smul' c h := by
    apply Prod.ext <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [blockProductDerivative, block, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two,  smul_eq_mul] <;> ring

/-- Exact Taylor expansion along a direction, with the derivative as the coefficient of t. -/
theorem routeMap_add_direction (x h : Space 4 2) (t : ℂ) :
    routeMap (x + t • h) = routeMap x + t • routeDerivative x h + t ^ 2 • routeMap h := by
  apply Prod.ext <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [routeMap, routeDerivative, blockProductDerivative, pForm, rForm, block,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
       smul_eq_mul] <;> ring

/-- Each entry of the directional differential is the complex derivative along the line. -/
theorem routeDerivative_hasDerivAt (x h : Space 4 2) (i j : Fin 2) :
    HasDerivAt (fun t : ℂ => pForm (x + t • h) i j) ((routeDerivative x h).1 i j) 0 ∧
      HasDerivAt (fun t : ℂ => rForm (x + t • h) i j) ((routeDerivative x h).2 i j) 0 := by
  have hp (a b c : ℂ) : HasDerivAt (fun t : ℂ => a + t * b + t ^ 2 * c) b 0 := by
    convert ((hasDerivAt_const 0 a).add ((hasDerivAt_id 0).mul_const b)).add
      (((hasDerivAt_id (0 : ℂ)).pow 2).mul_const c) using 1 <;> first | rfl | simp
  constructor
  · have heq : (fun t : ℂ => pForm (x + t • h) i j) =
        (fun t => pForm x i j + t * (routeDerivative x h).1 i j + t ^ 2 * pForm h i j) := by
      funext t
      exact congrArg (fun y : RoutePair => y.1 i j) (routeMap_add_direction x h t)
    rw [heq]
    exact hp _ _ _
  · have heq : (fun t : ℂ => rForm (x + t • h) i j) =
        (fun t => rForm x i j + t * (routeDerivative x h).2 i j + t ^ 2 * rForm h i j) := by
      funext t
      exact congrArg (fun y : RoutePair => y.2 i j) (routeMap_add_direction x h t)
    rw [heq]
    exact hp _ _ _

/-- The order-two determinant polar form, with no factor of one half. -/
def detPolar (A B : M2) : ℂ :=
  A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0

/-- The linear coefficient of the difference of determinants on two blocks. -/
def detDifferenceDerivative (x : Space 4 2) (i j : Fin 4) : Space 4 2 →ₗ[ℂ] ℂ where
  toFun h := detPolar (block x i) (block h i) - detPolar (block x j) (block h j)
  map_add' h k := by simp [detPolar, block]; ring
  map_smul' c h := by simp [detPolar, block,  smul_eq_mul]; ring

/-- The difference `det P − det R` of a pair `(P, R)`. -/
def routeDet (y : RoutePair) : ℂ := y.1.det - y.2.det

/-- The bilinear polarization of `routeDet`. -/
def routeDetPolar (y z : RoutePair) : ℂ := detPolar y.1 z.1 - detPolar y.2 z.2

theorem routeDet_add (y z : RoutePair) :
    routeDet (y + z) = routeDet y + routeDet z + routeDetPolar y z := by
  simp [routeDet, routeDetPolar, detPolar, Matrix.det_fin_two, Matrix.add_apply]
  ring

theorem routeDet_neg (y : RoutePair) : routeDet (-y) = routeDet y := by
  simp [routeDet, Matrix.det_neg]

theorem routeDetPolar_eq_zero_imp_zero (y : RoutePair)
    (hy : ∀ z, routeDetPolar y z = 0) : y = 0 := by
  apply Prod.ext <;> ext a b <;> fin_cases a <;> fin_cases b
  · simpa [routeDetPolar, detPolar] using hy (!![0, 0; 0, 1], 0)
  · simpa [routeDetPolar, detPolar] using hy (!![0, 0; 1, 0], 0)
  · simpa [routeDetPolar, detPolar] using hy (!![0, 1; 0, 0], 0)
  · simpa [routeDetPolar, detPolar] using hy (!![1, 0; 0, 0], 0)
  · simpa [routeDetPolar, detPolar] using hy (0, !![0, 0; 0, 1])
  · simpa [routeDetPolar, detPolar] using hy (0, !![0, 0; 1, 0])
  · simpa [routeDetPolar, detPolar] using hy (0, !![0, 1; 0, 0])
  · simpa [routeDetPolar, detPolar] using hy (0, !![1, 0; 0, 0])

/-- Along a line at x, the linear coefficient of rho1 is its directional derivative. -/
theorem rho1_add_direction (x h : Space 4 2) (t : ℂ) :
    rho1 (x + t • h) = rho1 x + t * detDifferenceDerivative x 0 2 h + t ^ 2 * rho1 h := by
  simp [rho1, detDifferenceDerivative, detPolar, Matrix.det_fin_two, block,
      smul_eq_mul]
  ring

/-- Along a line at x, the linear coefficient of rho2 is its directional derivative. -/
theorem rho2_add_direction (x h : Space 4 2) (t : ℂ) :
    rho2 (x + t • h) = rho2 x + t * detDifferenceDerivative x 1 3 h + t ^ 2 * rho2 h := by
  simp [rho2, detDifferenceDerivative, detPolar, Matrix.det_fin_two, block,
      smul_eq_mul]
  ring

/-- At a common zero of `P` and `R`, the quadratic coefficient of the determinant relation. -/
theorem routeDet_derivative_at_zero (x h : Space 4 2) (hx : routeMap x = 0) :
    routeDet (routeDerivative x h) =
      rho1 x * rho2 h + detDifferenceDerivative x 0 2 h * detDifferenceDerivative x 1 3 h +
        rho1 h * rho2 x := by
  have rel (z : Space 4 2) : routeDet (routeMap z) = rho1 z * rho2 z :=
    det_pForm_sub_det_rForm z
  have hp := rel (x + (1 : ℂ) • h)
  have hm := rel (x + (-1 : ℂ) • h)
  have hz := rel x
  have hh := rel h
  rw [routeMap_add_direction, rho1_add_direction, rho2_add_direction, hx] at hp hm
  simp only [zero_add, one_smul, one_pow, one_mul, neg_one_smul, neg_one_mul, even_two,
    Even.neg_pow, routeDet_add, routeDet_neg] at hp hm
  rw [hx] at hz
  simp only [routeDet, Prod.fst_zero, Prod.snd_zero, Matrix.det_zero, sub_self] at hz
  have hneg (a b : RoutePair) : routeDetPolar (-a) b = -routeDetPolar a b := by
    simp [routeDetPolar, detPolar]
    ring
  rw [hneg] at hm
  linear_combination (hp + hm) / 2 - hh - hz

/-- Insert a pair of varying blocks in either of the two opposite positions. -/
def oppositeVariation (odd : Bool) : RoutePair →ₗ[ℂ] Space 4 2 where
  toFun y := if odd then ofBlocks ![0, y.1, 0, y.2] else ofBlocks ![y.1, 0, y.2, 0]
  map_add' y z := by
    ext ⟨l, a, b⟩
    cases odd <;> fin_cases l <;> simp [ofBlocks]
  map_smul' c y := by
    ext ⟨l, a, b⟩
    cases odd <;> fin_cases l <;> simp [ofBlocks]

private theorem onto_of_routeDet_on_opposite (x : Space 4 2) (odd : Bool)
    {c : ℂ} (hc : c ≠ 0)
    (hdet : ∀ y, routeDet (routeDerivative x (oppositeVariation odd y)) = c * routeDet y) :
    Function.Surjective (routeDerivative x) := by
  let D := (routeDerivative x).comp (oppositeVariation odd)
  have hinj : Function.Injective D := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm ?_ bot_le
    intro y hy
    change y = 0
    have hy0 : D y = 0 := hy
    have hdet0 (z : RoutePair) : routeDet (D z) = c * routeDet z := hdet z
    have hz0 : c * routeDet y = 0 := by simpa [hy0, routeDet] using (hdet0 y).symm
    apply routeDetPolar_eq_zero_imp_zero
    intro z
    have h := hdet0 (y + z)
    rw [map_add, hy0, zero_add, hdet0 z, routeDet_add] at h
    apply (mul_eq_zero.mp ?_).resolve_left hc
    linear_combination -h - hz0
  have hs := (LinearMap.injective_iff_surjective.mp hinj)
  intro y
  obtain ⟨z, hz⟩ := hs y
  exact ⟨oppositeVariation odd z, hz⟩

private theorem onto_of_nonzero_rho1 (x : Space 4 2) (hx : routeMap x = 0)
    (h1 : rho1 x ≠ 0) : Function.Surjective (routeDerivative x) := by
  refine onto_of_routeDet_on_opposite x true h1 fun y => ?_
  rw [routeDet_derivative_at_zero _ _ hx]
  simp [oppositeVariation, rho1, rho2, detDifferenceDerivative, detPolar,
    routeDet, block, ofBlocks, Matrix.det_fin_two]

private theorem onto_of_nonzero_rho2 (x : Space 4 2) (hx : routeMap x = 0)
    (h2 : rho2 x ≠ 0) : Function.Surjective (routeDerivative x) := by
  refine onto_of_routeDet_on_opposite x false h2 fun y => ?_
  rw [routeDet_derivative_at_zero _ _ hx]
  simp [oppositeVariation, rho1, rho2, detDifferenceDerivative, detPolar,
    routeDet, block, ofBlocks, Matrix.det_fin_two, mul_comm]

private theorem not_onto_of_rhos_zero (x : Space 4 2) (hx : routeMap x = 0)
    (h1 : rho1 x = 0) (h2 : rho2 x = 0) : ¬ Function.Surjective (routeDerivative x) := by
  intro hs
  let D := routeDerivative x
  let d1 := detDifferenceDerivative x 0 2
  let d2 := detDifferenceDerivative x 1 3
  let T := d1.prod d2
  have hp (h : Space 4 2) : routeDet (D h) = d1 h * d2 h := by
    simpa [D, d1, d2, h1, h2] using routeDet_derivative_at_zero x h hx
  have hker : LinearMap.ker T ≤ LinearMap.ker D := by
    intro h hh
    change D h = 0
    have hT : T h = 0 := hh
    have hh1 : d1 h = 0 := congrArg Prod.fst hT
    have hh2 : d2 h = 0 := congrArg Prod.snd hT
    apply routeDetPolar_eq_zero_imp_zero
    intro y
    obtain ⟨k, rfl⟩ := hs y
    change routeDetPolar (D h) (D k) = 0
    have hadd := hp (h + k)
    rw [map_add, routeDet_add, hp, hp, map_add, map_add, hh1, hh2] at hadd
    linear_combination hadd
  have h₁ := D.finrank_range_add_finrank_ker
  have h₂ := T.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono hker
  have hD : Module.finrank ℂ D.range = 8 := by
    have hs' : Function.Surjective D := hs
    rw [LinearMap.range_eq_top.mpr hs', finrank_top]
    norm_num [Module.finrank_prod, Module.finrank_matrix]
  have hT : Module.finrank ℂ T.range ≤ 2 := by
    calc
      _ ≤ Module.finrank ℂ (ℂ × ℂ) := (LinearMap.range T).finrank_le
      _ = 2 := by simp [Module.finrank_prod]
  rw [hD] at h₁
  omega

/-- At a common zero of the eight entries of `P` and `R`, the differential fails to be onto exactly
when both determinant differences `ρ₁`, `ρ₂` vanish. -/
theorem routeDerivative_not_onto_iff (x : Space 4 2) (hx : routeMap x = 0) :
    (¬ Function.Surjective (routeDerivative x)) ↔ rho1 x = 0 ∧ rho2 x = 0 := by
  exact ⟨fun h => ⟨not_not.mp fun h1 => h (onto_of_nonzero_rho1 x hx h1),
    not_not.mp fun h2 => h (onto_of_nonzero_rho2 x hx h2)⟩,
    fun h => not_onto_of_rhos_zero x hx h.1 h.2⟩

/-- The critical zeros: the common zeros of the entries of `P` and `R` at which their differential
is not onto. -/
def routeCriticalZeros : Set (Space 4 2) :=
  {x | routeMap x = 0 ∧ ¬ Function.Surjective (routeDerivative x)}

/-- An invertible linear change of coordinates on the pairs `(P, R)` carries the directional
differential to its composition with that change of coordinates. -/
theorem routeMap_change_basis_add_direction (e : RoutePair ≃ₗ[ℂ] RoutePair)
    (x h : Space 4 2) (t : ℂ) :
    e (routeMap (x + t • h)) =
      e (routeMap x) + t • (e.toLinearMap.comp (routeDerivative x)) h + t ^ 2 • e (routeMap h) := by
  simp [routeMap_add_direction]

/-- The criterion for a critical zero is independent of the chosen basis of the entries of `P` and
`R`. -/
theorem routeCriticalZero_change_basis (e : RoutePair ≃ₗ[ℂ] RoutePair) (x : Space 4 2) :
    (e (routeMap x) = 0 ∧ ¬ Function.Surjective (e.toLinearMap.comp (routeDerivative x))) ↔
      x ∈ routeCriticalZeros := by
  constructor
  · rintro ⟨hz, hs⟩
    refine ⟨e.injective (by simpa only [map_zero] using hz), fun h => hs ?_⟩
    exact e.surjective.comp h
  · rintro ⟨hz, hs⟩
    refine ⟨by rw [hz, map_zero], fun h => hs ?_⟩
    intro y
    obtain ⟨w, hw⟩ := h (e y)
    exact ⟨w, e.injective hw⟩

private theorem routeMap_eq_zero_iff (x : Space 4 2) :
    routeMap x = 0 ↔ pForm x = 0 ∧ rForm x = 0 := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨hp, hr⟩
    simp [routeMap, hp, hr]

/-- The critical zeros are exactly the common zeros of the ten forms. -/
theorem routeCriticalZeros_iff_forms10 (x : Space 4 2) :
    x ∈ routeCriticalZeros ↔ ∀ j, forms10 j x = 0 := by
  constructor
  · rintro ⟨hx, hs⟩ j
    obtain ⟨hp, hr⟩ := (routeMap_eq_zero_iff x).mp hx
    obtain ⟨h1, h2⟩ := (routeDerivative_not_onto_iff x hx).mp hs
    rcases j with (j | j)
    · rcases j with (⟨a, b⟩ | ⟨a, b⟩)
      · simp [forms10, forms8, hp]
      · simp [forms10, forms8, hr]
    · fin_cases j <;> simp [forms10, h1, h2]
  · intro h
    have hp : pForm x = 0 := by
      ext a b
      exact h (Sum.inl (Sum.inl (a, b)))
    have hr : rForm x = 0 := by
      ext a b
      exact h (Sum.inl (Sum.inr (a, b)))
    have hx := (routeMap_eq_zero_iff x).mpr ⟨hp, hr⟩
    exact ⟨hx, (routeDerivative_not_onto_iff x hx).mpr ⟨h (Sum.inr 0), h (Sum.inr 1)⟩⟩

private theorem refState_mem_routeCriticalZeros (g : Frames 4 2) :
    refState g ∈ routeCriticalZeros :=
  (routeCriticalZeros_iff_forms10 _).mpr fun j => forms11_refState (Sum.inl j) g

/-- A critical zero at which the eleventh form `ρ₀` does not vanish. -/
def separatingState : Space 4 2 := ofBlocks ![1, 0, 1, 0]

private theorem block_ofBlocks (B : Fin 4 → M2) (l : Fin 4) : block (ofBlocks B) l = B l := rfl

theorem separatingState_mem : separatingState ∈ routeCriticalZeros := by
  have hx : routeMap separatingState = 0 := by
    simp [routeMap, pForm, rForm, separatingState]
  refine ⟨hx, (routeDerivative_not_onto_iff _ hx).mpr ?_⟩
  simp [rho1, rho2, separatingState]

theorem separatingState_rho0 : rho0 separatingState = 2 := by
  norm_num [rho0, separatingState, block_ofBlocks]

/-- A homogeneous quadratic form vanishes on all critical zeros if and only if it is a
linear combination of the ten forms, with no contribution from the eleventh. -/
theorem inner_tpow_routeCriticalZeros_eq_zero_iff (v : Copies 4 2 2) :
    (∀ x ∈ routeCriticalZeros, ⟪v, tpow 2 x⟫_ℂ = 0) ↔
      ∃ a : Var10 → ℂ, ∀ x : Space 4 2, ⟪v, tpow 2 x⟫_ℂ = ∑ j, a j * forms10 j x := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (inner_tpow_refState_eq_zero_iff_forms11 v).mp
      (fun g => h _ (refState_mem_routeCriticalZeros g))
    have hA := ha separatingState
    rw [h _ separatingState_mem] at hA
    have hForms := (routeCriticalZeros_iff_forms10 _).mp separatingState_mem
    have ha0 : a (Sum.inr ()) = 0 := by
      simpa [Fintype.sum_sum_type, forms11, hForms, separatingState_rho0] using hA
    refine ⟨fun j => a (Sum.inl j), fun x => ?_⟩
    simpa [Fintype.sum_sum_type, forms11, ha0] using ha x
  · rintro ⟨a, ha⟩ x hx
    simp [ha x, (routeCriticalZeros_iff_forms10 x).mp hx]

/-- Symmetric tensors representing the homogeneous quadratics vanishing at every critical
zero. -/
def criticalQuadratics : Submodule ℂ (Copies 4 2 2) where
  carrier := {v | v ∈ symSub 4 2 2 ∧ ∀ x ∈ routeCriticalZeros, ⟪v, tpow 2 x⟫_ℂ = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    exact ⟨Submodule.add_mem _ hv hw, fun x hx => by simp [inner_add_left, hv' x hx, hw' x hx]⟩
  smul_mem' := by
    rintro c v ⟨hv, hv'⟩
    exact ⟨Submodule.smul_mem _ c hv, fun x hx => by simp [inner_smul_left, hv' x hx]⟩

/-- The vanishing quadratics on the critical zeros span precisely the ten forms. -/
theorem criticalQuadratics_eq_formSpan : criticalQuadratics = formSpan forms10 := by
  apply le_antisymm
  · intro v hv
    obtain ⟨hs, hz⟩ := hv
    obtain ⟨a, ha⟩ := (inner_tpow_routeCriticalZeros_eq_zero_iff v).mp hz
    let w : Copies 4 2 2 := ∑ j, star (a j) • formVec (Sum.inl j)
    have hw : w ∈ formSpan forms10 := by
      apply Submodule.sum_mem
      intro j hj
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, represents_formVec10 j⟩)
    have hvw : v = w := by
      apply eq_of_inner_tpow hs (formSpan_le_symSub _ hw)
      intro x
      rw [ha, sum_inner]
      apply Finset.sum_congr rfl
      intro j hj
      rw [inner_smul_left, (represents_formVec10 j).2]
      simp
    exact hvw ▸ hw
  · rw [formSpan, Submodule.span_le]
    rintro v ⟨j, hj⟩
    exact ⟨hj.1, fun x hx => (hj.2 x).trans ((routeCriticalZeros_iff_forms10 x).mp hx j)⟩

/-- Projecting onto the vanishing quadratics of the critical-zero set recovers the
square test `Π₁₀` from the eight entries of the product differences. -/
theorem criticalQuadratics_starProjection : criticalQuadratics.starProjection = Pi10 := by
  rw [criticalQuadratics_eq_formSpan]
  rfl

end QuantumLoops.Intrinsic
