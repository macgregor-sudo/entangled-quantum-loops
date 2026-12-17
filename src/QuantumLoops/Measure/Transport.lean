/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.Structure
public import QuantumLoops.Triangle.Q
public import QuantumLoops.Triangle.QCubic

/-!
# The objects attached to a unit maximizer, at `e₀` and transported

The pairing formulas for the real-algebra comparison. The statement file defines,
for a unit vector `e`, the unit `𝟏_e = √3 e`, the trace `Tr_e z = ⟪𝟏_e, z⟫`, the conjugation `τ_e`,
the sharp map `x^{#_e}`, the Jordan square and product `∘_e` and the cubic `F_e` by explicit
coordinate formulas in the test `Π₂₇`. This file proves:

* the pairing laws of `τ_e` and `x^{#_e}`, for every `e` (`inner_tauE`, `inner_sharpE`);
* at the base point `e₀ = 𝟏/√3` every object is the one of the base structure:
  `𝟏_{e₀} = 𝟏`, `Tr_{e₀} = Tr`, `τ_{e₀} = τ`, `x^{#_{e₀}} = x^#`, `∘_{e₀} = ∘`
  (`oneE_e0`, `trE_e0`, `tauE_e0`, `sharpE_e0`, `jsqE_e0`, `jmulE_e0`, `FE_e0`);
* transport: for `g` in compact `E₆` and a phase `ζ`, with `V x = ζ g x` and `e = V e₀`,
  every object at `e` is the image of the one at `e₀`:
  `𝟏_e = V 𝟏`, `Tr_e (V x) = Tr x`, `τ_e (V w) = V (τ w)`, `(V x)^{#_e} = V x^#`,
  `V x ∘_e V y = V (x ∘ y)`, `F_e (V y) = F_{e₀} y` (`oneE_phase`, `trE_phase`, `tauE_phase`,
  `sharpE_phase`, `jsqE_phase`, `jmulE_phase`, `FE_phase`). Written with `g` alone, the phase
  weights are `τ_e (g x) = ζ² g (τ x)` and `(g x)^{#_e} = ζ̄ g x^#` (`tauE_phase_apply`,
  `sharpE_phase_apply`); `V` also preserves `r`, the coherent states and the inner product
  (`rDet_phase`, `isCoherent_phase_iff`, `inner_phase`).

The proofs never use that compact `E₆` commutes with `Π₂₇` on all of `Sym² ℂ²⁷`. They use only the
pairings `⟪a ⊗ a, Π₂₇ T⟫ = (2/5)⟪q a, Q T⟫` with `Q (w ⊙ z)` the polarization of `q`
(`QuantumLoops.Triangle.inner_Pi27`), and `q(g x) = S τ g τ S q(x)` for `g` in compact `E₆`, which is
the sharp map formulas(e) (`sharp_e_sharp`); the map `S τ g τ S` (`sharpTwist`) is additive and unitary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Measure

open Challenge.EntangledLoops

/-! ## Pairing laws, for every `e` -/

/-- The real-algebra comparison, the pairing law of `τ_e` for every vector `e`:
`⟪τ_e w, z⟫ = Tr_e(w) Tr_e(z) − 5 ⟪𝟏_e ⊗ 𝟏_e, Π₂₇(w ⊙ z)⟫`. -/
theorem inner_tauE (e w z : Space 3 3) :
    ⟪tauE e w, z⟫_ℂ = trE e w * trE e z - 5 * ⟪tpow 2 (oneE e), Pi27 (symTensor w z)⟫_ℂ := by
  -- `Π₂₇` is self-adjoint: move it onto `𝟏_e ⊗ 𝟏_e`
  have hP : ⟪tpow 2 (oneE e), Pi27 (symTensor w z)⟫_ℂ =
      ⟪Pi27 (tpow 2 (oneE e)), symTensor w z⟫_ℂ := by
    rw [Pi27, formProj, Submodule.inner_starProjection_left_eq_right]
  rw [hP, tauE, inner_sub_left, inner_smul_left, inner_smul_left]
  set S := Pi27 (tpow 2 (oneE e))
  have key : ⟪WithLp.toLp 2 fun p => ∑ q, (S ![q, p] + S ![p, q]) / 2 * star (w q), z⟫_ℂ =
      ⟪S, symTensor w z⟫_ℂ := by
    simp only [symTensor, PiLp.inner_apply, RCLike.inner_apply, sum_fin_two_fun, map_sum, map_mul,
      map_div₀, map_add, map_ofNat, Complex.star_def, Complex.conj_conj, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_add, Finset.mul_sum, add_mul, add_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y => z x * ((starRingEnd ℂ) (S ![y, x]) / 2 * w y))]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_ <;> ring
  rw [key, show (starRingEnd ℂ) (star (trE e w)) = trE e w by simp, map_ofNat]
  rfl

/-- The real-algebra comparison, the pairing law of `x^{#_e}` for every vector `e`:
`⟪z, x^{#_e}⟫ = (5/2)⟪z, 𝟏_e⟫⟪𝟏_e ⊗ 𝟏_e, Π₂₇(x ⊗ x)⟫ − 5⟪𝟏_e ⊙ z, Π₂₇(x ⊗ x)⟫`. -/
theorem inner_sharpE (e x z : Space 3 3) :
    ⟪z, sharpE e x⟫_ℂ = (5 / 2 : ℂ) * ⟪z, oneE e⟫_ℂ * ⟪tpow 2 (oneE e), Pi27 (tpow 2 x)⟫_ℂ
      - 5 * ⟪symTensor (oneE e) z, Pi27 (tpow 2 x)⟫_ℂ := by
  set T := Pi27 (tpow 2 x)
  set u := oneE e
  have key : ⟪z, WithLp.toLp 2 fun p => ∑ q, star (u q) / 2 * (T ![q, p] + T ![p, q])⟫_ℂ =
      ⟪symTensor u z, T⟫_ℂ := by
    simp only [symTensor, PiLp.inner_apply, RCLike.inner_apply, sum_fin_two_fun, map_mul,
      map_div₀, map_add, map_ofNat, Complex.star_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_add, add_mul, Finset.sum_mul, add_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y => (starRingEnd ℂ) (u y) / 2 * T ![y, x] * (starRingEnd ℂ) (z x))]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_ <;> ring
  rw [sharpE, inner_sub_right, inner_smul_right, inner_smul_right, key]
  ring

/-! ## The base point `e₀` -/

/-- `𝟏_{e₀} = 𝟏`. -/
theorem oneE_e0 : oneE e0 = one := by
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  rw [oneE, e0, smul_smul, mul_inv_cancel₀ h3, one_smul]

/-- `Tr_{e₀} z = Tr z = ⟪𝟏, z⟫`. -/
theorem trE_e0 (z : Space 3 3) : trE e0 z = ⟪one, z⟫_ℂ := by
  rw [trE, oneE_e0]

/-- The real-algebra comparison: `τ_{e₀} = τ`. -/
theorem tauE_e0 (w : Space 3 3) : tauE e0 w = tauMap w := by
  apply ext_inner_right ℂ
  intro z
  rw [inner_tauE, trE_e0, trE_e0, oneE_e0, (sharp_c w z).2]
  rfl

/-- The real-algebra comparison: `x^{#_{e₀}} = x^#`. -/
theorem sharpE_e0 (x : Space 3 3) : sharpE e0 x = sharpMap x := by
  apply ext_inner_left ℂ
  intro z
  -- `q y = S y^#`, so the pairings of `Π₂₇` at `𝟏` become pairings of sharp maps
  have hq : ∀ y, qMap y = swapBlocks (sharpMap y) := fun y => by
    rw [sharpMap_eq_swap_qMap, swapBlocks_swapBlocks]
  have hss : ∀ a b : Space 3 3, swapBlocks (a - b) = swapBlocks a - swapBlocks b := by
    intro a b; apply Core.ext_block; intro l; fin_cases l <;> rfl
  have h1 : qMap (one + z) - qMap one - qMap z = swapBlocks (trUnit z • one - z) := by
    rw [hq, hq one, hq z, ← hss, ← hss, ← sharpPol, sharpPol_one_left]
  have h2 : qMap one = swapBlocks one := by rw [hq, sharpMap_one]
  rw [inner_sharpE, oneE_e0, Triangle.inner_tpow_Pi27_tpow, Triangle.inner_Pi27,
    Triangle.Qlin_symTensor, Triangle.Qlin_tpow, h1, h2, hq x, inner_smul_left, Measure.inner_swapBlocks,
    Measure.inner_swapBlocks, inner_sub_left, inner_smul_left, ← inner_conj_symm z one]
  simp only [trUnit, map_div₀, map_one, map_ofNat]
  ring

/-- The real-algebra comparison: `x ∘_{e₀} x = x ∘ x`. -/
theorem jsqE_e0 (x : Space 3 3) : jsqE e0 x = jsq x := by
  rw [jsqE, jsq, sharpE_e0, trE_e0, trE_e0, oneE_e0]

/-- The real-algebra comparison: `∘_{e₀} = ∘`. -/
theorem jmulE_e0 (x y : Space 3 3) : jmulE e0 x y = jmul x y := by
  simp only [jmulE, jmul, jsqE_e0]

/-- `F_{e₀}(y) = √6 ⟪τ y^#, y⟫`. -/
theorem FE_e0 (y : Space 3 3) : FE e0 y = (Real.sqrt 6 : ℂ) * ⟪tauMap (sharpMap y), y⟫_ℂ := by
  rw [FE, sharpE_e0, tauE_e0]

/-! ## The twisted map `S τ g τ S` -/

/-- For a unitary `g`, the map `a ↦ S τ g τ S a`; for `g` in compact `E₆` it carries `q(x)` to
`q(g x)` (`Measure.qMap_compactE6`). -/
def sharpTwist (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (a : Space 3 3) : Space 3 3 :=
  swapBlocks (tauMap (g (tauMap (swapBlocks a))))

/-- `S τ g τ S` is additive. -/
theorem sharpTwist_add (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (a b : Space 3 3) :
    sharpTwist g (a + b) = sharpTwist g a + sharpTwist g b := by
  have hs : ∀ a b : Space 3 3, swapBlocks (a + b) = swapBlocks a + swapBlocks b := by
    intro a b; apply Core.ext_block; intro l; fin_cases l <;> rfl
  simp only [sharpTwist, hs, tauMap_add, map_add]

/-- `S τ g τ S` commutes with subtraction. -/
theorem sharpTwist_sub (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (a b : Space 3 3) :
    sharpTwist g (a - b) = sharpTwist g a - sharpTwist g b := by
  have h := sharpTwist_add g (a - b) b
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- `S τ g τ S` preserves the inner product. -/
theorem inner_sharpTwist (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (a b : Space 3 3) :
    ⟪sharpTwist g a, sharpTwist g b⟫_ℂ = ⟪a, b⟫_ℂ := by
  rw [sharpTwist, sharpTwist, Measure.inner_swapBlocks, inner_tauMap_tauMap,
    LinearIsometryEquiv.inner_map_map, inner_tauMap_tauMap, Measure.inner_swapBlocks]

/-- The sharp map formulas(e) for `q`: `q(g x) = S τ g τ S q(x)` for `g` in compact `E₆`. -/
theorem qMap_compactE6 {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6) (x : Space 3 3) :
    qMap (g x) = sharpTwist g (qMap x) := by
  have h : ∀ y, qMap y = swapBlocks (sharpMap y) := fun y => by
    rw [sharpMap_eq_swap_qMap, swapBlocks_swapBlocks]
  rw [h, sharp_e_sharp hg, sharpTwist, sharpMap_eq_swap_qMap]

/-! ## The map `V x = ζ g x` -/

section Phase

variable {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} {ζ : ℂ}

/-- A phase times its conjugate is `1`. -/
theorem star_mul_self_of_norm_eq_one (hζ : ‖ζ‖ = 1) : star ζ * ζ = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hζ]
  simp

/-- `V x = ζ g x` preserves the inner product. -/
theorem inner_phase (hζ : ‖ζ‖ = 1) (x y : Space 3 3) : ⟪ζ • g x, ζ • g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, ← mul_assoc]
  rw [show (starRingEnd ℂ) ζ = star ζ from rfl, star_mul_self_of_norm_eq_one hζ, one_mul]

/-- `V` preserves the norm. -/
theorem norm_phase (hζ : ‖ζ‖ = 1) (x : Space 3 3) : ‖ζ • g x‖ = ‖x‖ := by
  rw [norm_smul, hζ, LinearIsometryEquiv.norm_map, one_mul]

/-- `V` is onto: `V (ζ̄ g⁻¹ y) = y`. -/
theorem phase_symm (hζ : ‖ζ‖ = 1) (y : Space 3 3) : ζ • g (star ζ • g.symm y) = y := by
  rw [map_smul, smul_smul, LinearIsometryEquiv.apply_symm_apply, mul_comm,
    star_mul_self_of_norm_eq_one hζ, one_smul]

/-- `V` is injective. -/
theorem phase_injective (hζ : ‖ζ‖ = 1) {x y : Space 3 3} (h : ζ • g x = ζ • g y) : x = y := by
  have hz : ζ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hζ; exact zero_ne_one hζ
  exact g.injective (smul_right_injective _ hz h)

/-- `q(V x) = ζ² S τ g τ S q(x)`. -/
theorem qMap_phase (hg : g ∈ compactE6) (x : Space 3 3) :
    qMap (ζ • g x) = ζ ^ 2 • sharpTwist g (qMap x) := by
  rw [Triangle.qMap_smul, Measure.qMap_compactE6 hg]

/-- `ζ² S τ g τ S` preserves the inner product. -/
theorem inner_smul_sharpTwist (hζ : ‖ζ‖ = 1) (a b : Space 3 3) :
    ⟪ζ ^ 2 • sharpTwist g a, ζ ^ 2 • sharpTwist g b⟫_ℂ = ⟪a, b⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, inner_sharpTwist, ← mul_assoc, map_pow, ← mul_pow]
  rw [show (starRingEnd ℂ) ζ = star ζ from rfl, star_mul_self_of_norm_eq_one hζ, one_pow, one_mul]

/-- `ζ² S τ g τ S` preserves the norm. -/
theorem norm_smul_sharpTwist (hζ : ‖ζ‖ = 1) (a : Space 3 3) :
    ‖ζ ^ 2 • sharpTwist g a‖ = ‖a‖ :=
  norm_eq_of_inner_self_eq (inner_smul_sharpTwist hζ a a)

/-- `V` preserves `r`. -/
theorem rDet_phase (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (x : Space 3 3) :
    rDet (ζ • g x) = rDet x := by
  rw [Triangle.rDet_eq, Triangle.rDet_eq, qMap_phase hg, norm_smul_sharpTwist hζ]

/-- `V` preserves the coherent states. -/
theorem isCoherent_phase_iff (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (x : Space 3 3) :
    IsCoherent (ζ • g x) ↔ IsCoherent x := by
  rw [Triangle.isCoherent_iff, Triangle.isCoherent_iff, norm_phase hζ, qMap_phase hg]
  refine Iff.and Iff.rfl ?_
  rw [← norm_eq_zero, norm_smul_sharpTwist hζ, norm_eq_zero]

/-- `V` preserves the pairings `⟪a ⊗ a, Π₂₇(x ⊗ x)⟫`. -/
theorem inner_tpow_Pi27_tpow_phase (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (a x : Space 3 3) :
    ⟪tpow 2 (ζ • g a), Pi27 (tpow 2 (ζ • g x))⟫_ℂ = ⟪tpow 2 a, Pi27 (tpow 2 x)⟫_ℂ := by
  rw [Triangle.inner_tpow_Pi27_tpow, Triangle.inner_tpow_Pi27_tpow, qMap_phase hg, qMap_phase hg,
    inner_smul_sharpTwist hζ]

/-- `V` commutes with the polarization of `q`. -/
theorem qMap_polar_phase (hg : g ∈ compactE6) (w z : Space 3 3) :
    qMap (ζ • g w + ζ • g z) - qMap (ζ • g w) - qMap (ζ • g z) =
      ζ ^ 2 • sharpTwist g (qMap (w + z) - qMap w - qMap z) := by
  rw [← smul_add, ← map_add, qMap_phase hg, qMap_phase hg, qMap_phase hg, sharpTwist_sub,
    sharpTwist_sub, smul_sub, smul_sub]

/-- `V` preserves the pairings `⟪a ⊗ a, Π₂₇(w ⊙ z)⟫`. -/
theorem inner_tpow_Pi27_symTensor_phase (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (a w z : Space 3 3) :
    ⟪tpow 2 (ζ • g a), Pi27 (symTensor (ζ • g w) (ζ • g z))⟫_ℂ =
      ⟪tpow 2 a, Pi27 (symTensor w z)⟫_ℂ := by
  rw [Triangle.inner_Pi27, Triangle.inner_Pi27, Triangle.Qlin_tpow, Triangle.Qlin_tpow,
    Triangle.Qlin_symTensor, Triangle.Qlin_symTensor, qMap_polar_phase hg, qMap_phase hg,
    inner_smul_right, inner_smul_sharpTwist hζ, inner_smul_right]

/-- `V` preserves the pairings `⟪a ⊙ z, Π₂₇(x ⊗ x)⟫`. -/
theorem inner_symTensor_Pi27_tpow_phase (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (a z x : Space 3 3) :
    ⟪symTensor (ζ • g a) (ζ • g z), Pi27 (tpow 2 (ζ • g x))⟫_ℂ =
      ⟪symTensor a z, Pi27 (tpow 2 x)⟫_ℂ := by
  rw [Triangle.inner_Pi27, Triangle.inner_Pi27, Triangle.Qlin_tpow, Triangle.Qlin_tpow,
    Triangle.Qlin_symTensor, Triangle.Qlin_symTensor, qMap_polar_phase hg, qMap_phase hg,
    inner_smul_left, inner_smul_sharpTwist hζ, inner_smul_left]

/-! ## Transport of the objects at `e = V e₀` -/

/-- `𝟏_{V e₀} = V 𝟏`. -/
theorem oneE_phase : oneE (ζ • g e0) = ζ • g one := by
  have h : one = (Real.sqrt 3 : ℂ) • e0 := by rw [← oneE_e0]; rfl
  rw [h, map_smul, oneE]
  exact smul_comm _ _ _

/-- `Tr_{V e₀}(V x) = Tr x`. -/
theorem trE_phase (hζ : ‖ζ‖ = 1) (x : Space 3 3) : trE (ζ • g e0) (ζ • g x) = ⟪one, x⟫_ℂ := by
  rw [trE, oneE_phase, inner_phase hζ]

/-- `τ_{V e₀}(V w) = V(τ w)`: the conjugation at `V e₀` is `V τ V⁻¹`. -/
theorem tauE_phase (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (w : Space 3 3) :
    tauE (ζ • g e0) (ζ • g w) = ζ • g (tauMap w) := by
  apply ext_inner_right ℂ
  intro y
  rw [← phase_symm (g := g) hζ y, inner_tauE, trE_phase hζ, trE_phase hζ, oneE_phase,
    inner_tpow_Pi27_symTensor_phase hg hζ, inner_phase hζ, (sharp_c w _).2]
  rfl

/-- The phase weight of `τ_e`: `τ_{ζ g e₀}(g x) = ζ² g(τ x)`. -/
theorem tauE_phase_apply (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (x : Space 3 3) :
    tauE (ζ • g e0) (g x) = ζ ^ 2 • g (tauMap x) := by
  have h : g x = ζ • g (star ζ • x) := by
    rw [map_smul, smul_smul, mul_comm, star_mul_self_of_norm_eq_one hζ, one_smul]
  rw [h, tauE_phase hg hζ, tauMap_smul, map_smul, smul_smul]
  congr 1
  rw [show conj (star ζ) = ζ from by simp]
  ring

/-- The fixed space of `τ_{V e₀}` is `V J`. -/
theorem tauE_phase_eq_self_iff (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (x : Space 3 3) :
    tauE (ζ • g e0) (ζ • g x) = ζ • g x ↔ tauMap x = x := by
  rw [tauE_phase hg hζ]
  exact ⟨fun h => phase_injective hζ h, fun h => by rw [h]⟩

/-- `(V x)^{#_{V e₀}} = V x^#`. -/
theorem sharpE_phase (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (x : Space 3 3) :
    sharpE (ζ • g e0) (ζ • g x) = ζ • g (sharpMap x) := by
  apply ext_inner_left ℂ
  intro y
  rw [← phase_symm (g := g) hζ y, inner_sharpE, oneE_phase, inner_phase hζ,
    inner_tpow_Pi27_tpow_phase hg hζ, inner_symTensor_Pi27_tpow_phase hg hζ, inner_phase hζ,
    ← sharpE_e0, inner_sharpE, oneE_e0]

/-- The phase weight of the sharp map: `(g x)^{#_{ζ g e₀}} = ζ̄ g x^#`. -/
theorem sharpE_phase_apply (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (x : Space 3 3) :
    sharpE (ζ • g e0) (g x) = star ζ • g (sharpMap x) := by
  have h : g x = ζ • g (star ζ • x) := by
    rw [map_smul, smul_smul, mul_comm, star_mul_self_of_norm_eq_one hζ, one_smul]
  have h1 := star_mul_self_of_norm_eq_one hζ
  rw [h, sharpE_phase hg hζ, sharpMap_smul, map_smul, smul_smul]
  congr 1
  linear_combination (star ζ) * h1

/-- `V x ∘_{V e₀} V x = V (x ∘ x)`. -/
theorem jsqE_phase (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (x : Space 3 3) :
    jsqE (ζ • g e0) (ζ • g x) = ζ • g (jsq x) := by
  rw [jsqE, sharpE_phase hg hζ, trE_phase hζ, trE_phase hζ, oneE_phase, jsq]
  simp only [map_add, map_sub, map_smul]
  module

/-- `V x ∘_{V e₀} V y = V (x ∘ y)`. -/
theorem jmulE_phase (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (x y : Space 3 3) :
    jmulE (ζ • g e0) (ζ • g x) (ζ • g y) = ζ • g (jmul x y) := by
  rw [jmulE, ← smul_add, ← map_add, jsqE_phase hg hζ, jsqE_phase hg hζ, jsqE_phase hg hζ, jmul]
  simp only [map_sub, map_smul]
  module

/-- `F_{V e₀}(V y) = F_{e₀}(y)`. -/
theorem FE_phase (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (y : Space 3 3) :
    FE (ζ • g e0) (ζ • g y) = FE e0 y := by
  rw [FE, sharpE_phase hg hζ, tauE_phase hg hζ, inner_phase hζ, FE_e0]

end Phase

end QuantumLoops.Measure
