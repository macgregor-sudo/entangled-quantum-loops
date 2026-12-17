/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.Real
public import QuantumLoops.Square.Restriction

/-!
# The four-point second difference of `r`

For vectors `a, v` of `ℂ²⁷` let `r± = r((a ± v)/√2)` (`rPlus`, `rMinus`) and
`D(a, v) = 2 r₊ + 2 r₋ − r(a) − r(v)` (`fourPoint`), with `r` the detection probability of the
triangle's test `Π₂₇`. Since `r = (2/5)‖q‖²` with `q` quadratic, `D` is a quadratic function of the
second-order data of `q`: with `B(a, v) = q(a + v) − q(a) − q(v)` (`qPolarization`, twice the
symmetric bilinear form of `q`),
`D(a, v) = (2/5)(2 Re⟪q(a), q(v)⟫ + ‖B(a, v)‖²)` and `r₋ − r₊ = −(2/5) Re⟪q(a) + q(v), B(a, v)⟫`.

At the two kinds of distinguished states the formula reads:

* at a zero of `q` (a coherent state, the zero and maximum classification), `D(a, v) = (2/5)‖B(a, v)‖²`; at
  `(E₁₁, 0, 0)` it vanishes exactly on `ℂ(E₁₁, 0, 0) ⊕ ι(H_{4,2})`, and on the orthogonal complement
  of the state exactly on the 16-dimensional range of the isometry `ι` of `cor:compression-everywhere`;
  every coherent state is carried there by a phase and compact `E₆`. Along those 16 directions
  `r₊ = r₋ = r(v)/4`, and the square's detection probability `⟪y^{⊗2}, Π₁₀ y^{⊗2}⟫` is `5 r₊ = 5 r₋`;
* at a unit maximizer `e` of `r` (the real-algebra comparison), for `v ⊥ e`,
  `D(e, v) = (1/15)‖v − τ_e v‖²`, so `D(e, ·)` vanishes on `e⊥` exactly on the 26-dimensional real
  space `J_e ∩ e⊥`; on that space Cartan's cubic is the antisymmetric part,
  `F_e(v) = (15/√2)(r₋ − r₊)`.

Finally, along a great circle from a zero `p` of `q` in a direction `v` with `B(p, v) = 0`,
`r(cos t p + sin t v) = sin⁴ t · r(v)`.

## Main results

* `fourPoint_eq`, `rMinus_sub_rPlus`: the general identities.
* `fourPoint_eq_of_qMap_eq_zero`, `fourPoint_E11_eq_zero_iff`,
  `fourPoint_E11_eq_zero_iff_of_inner`, `finrank_range_iotaE11`, `fourPoint_coherent`: zeros of `q`.
* `fourPoint_e0`, `fourPoint_maximizer`, `fourPoint_maximizer_eq_zero_iff`, `finrank_J0`,
  `exists_fourPoint_zero_set`: unit maximizers.
* `rDet_cos_smul_add_sin_smul`: the great-circle formula.
* `rPlus_rMinus_of_polarization_eq_zero`, `restriction_fourPoint`: the square inside the triangle.
* `FE_e0_eq_rMinus_sub_rPlus`, `rMinus_sub_rPlus_e0_eq_Ncubic`, `FE_eq_rMinus_sub_rPlus`: Cartan's
  cubic as the antisymmetric part of the four-point data.

## References

* J. S. Kim, J. Math. Phys. 25 (1984), p. 1710, §IV.C, (121)–(125) and Fig. 8
  (extreme orbits, with a different normalization).
* The transport to every coherent state and every unit maximizer uses the normal form of
  O. Loos, *Bounded symmetric domains and Jordan pairs*, 1977, and I. Yokota, *Exceptional Lie
  groups*, arXiv:0902.0431, Lemma 3.8.1 and Proposition 3.8.2, through `quoted_a`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Measure

open Challenge.EntangledLoops

/-! ## Definitions -/

/-- The polarization `B(a, v) = q(a + v) − q(a) − q(v)`, twice the symmetric bilinear form of `q`. -/
def qPolarization (a v : Space 3 3) : Space 3 3 := qMap (a + v) - qMap a - qMap v

/-- `r₊ = r((a + v)/√2)`. -/
def rPlus (a v : Space 3 3) : ℝ := rDet (((Real.sqrt 2 : ℂ)⁻¹) • (a + v))

/-- `r₋ = r((a − v)/√2)`. -/
def rMinus (a v : Space 3 3) : ℝ := rDet (((Real.sqrt 2 : ℂ)⁻¹) • (a - v))

/-- The four-point second difference `D(a, v) = 2 r((a + v)/√2) + 2 r((a − v)/√2) − r(a) − r(v)`. -/
def fourPoint (a v : Space 3 3) : ℝ := 2 * rPlus a v + 2 * rMinus a v - rDet a - rDet v

/-! ## The polarization of `q` -/

/-- `q(a + v) = q(a) + q(v) + 2 qPolar(a, v)`. -/
theorem qMap_add (a v : Space 3 3) : qMap (a + v) = qMap a + qMap v + (2 : ℂ) • qPolar a v := by
  rw [← qPolar_self, ← qPolar_self a, ← qPolar_self v, qPolar_add_left, qPolar_comm a (a + v),
    qPolar_comm v (a + v), qPolar_add_left, qPolar_add_left, qPolar_comm v a]
  module

/-- `B(a, v) = 2 qPolar(a, v)`. -/
theorem qPolarization_eq (a v : Space 3 3) : qPolarization a v = (2 : ℂ) • qPolar a v := by
  rw [qPolarization, qMap_add]; abel

/-- `B` is symmetric. -/
theorem qPolarization_comm (a v : Space 3 3) : qPolarization a v = qPolarization v a := by
  rw [qPolarization_eq, qPolarization_eq, qPolar_comm]

/-- `qPolar` is additive in its second argument. -/
theorem qPolar_add_right (w z z' : Space 3 3) : qPolar w (z + z') = qPolar w z + qPolar w z' := by
  rw [qPolar_comm, qPolar_add_left, qPolar_comm z, qPolar_comm z']

/-- `qPolar` is linear in its second argument. -/
theorem qPolar_smul_right (c : ℂ) (w z : Space 3 3) : qPolar w (c • z) = c • qPolar w z := by
  rw [qPolar_comm, qPolar_smul_left, qPolar_comm]

/-- `q(a − v) = q(a) + q(v) − B(a, v)`. -/
theorem qMap_sub_eq (a v : Space 3 3) :
    qMap (a - v) = qMap a + qMap v - qPolarization a v := by
  have hv : qMap (-v) = qMap v := by
    rw [show -v = (-1 : ℂ) • v by simp, Triangle.qMap_smul]; simp
  have hp : qPolar a (-v) = -qPolar a v := by
    rw [show -v = (-1 : ℂ) • v by simp, qPolar_smul_right]; simp
  rw [sub_eq_add_neg, qMap_add, hv, hp, qPolarization_eq]
  module

/-- `((√2)⁻¹)² = 1/2` in `ℂ`. -/
theorem sqrt2_inv_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; ring

/-- `r₊ = (1/10)‖q(a) + q(v) + B(a, v)‖²`. -/
theorem rPlus_eq (a v : Space 3 3) :
    rPlus a v = 1 / 10 * ‖qMap a + qMap v + qPolarization a v‖ ^ 2 := by
  have h : qMap (a + v) = qMap a + qMap v + qPolarization a v := by
    rw [qPolarization]; abel
  rw [rPlus, Triangle.rDet_eq, Triangle.qMap_smul, sqrt2_inv_sq, h, norm_smul]
  norm_num
  ring

/-- `r₋ = (1/10)‖q(a) + q(v) − B(a, v)‖²`. -/
theorem rMinus_eq (a v : Space 3 3) :
    rMinus a v = 1 / 10 * ‖qMap a + qMap v - qPolarization a v‖ ^ 2 := by
  rw [rMinus, Triangle.rDet_eq, Triangle.qMap_smul, sqrt2_inv_sq, qMap_sub_eq, norm_smul]
  norm_num
  ring

/-! ## The general identities -/

/-- The four-point identity: for all `a, v`,
`D(a, v) = (2/5)(2 Re⟪q(a), q(v)⟫ + ‖B(a, v)‖²)`, where `B(a, v) = q(a + v) − q(a) − q(v)` and the
inner product is conjugate linear in its first slot. -/
theorem fourPoint_eq (a v : Space 3 3) :
    fourPoint a v =
      2 / 5 * (2 * (⟪qMap a, qMap v⟫_ℂ).re + ‖qPolarization a v‖ ^ 2) := by
  rw [fourPoint, rPlus_eq, rMinus_eq, Triangle.rDet_eq, Triangle.rDet_eq,
    @norm_add_sq ℂ, @norm_sub_sq ℂ, @norm_add_sq ℂ, RCLike.re_to_complex]
  ring

/-- The antisymmetric part: `r₋ − r₊ = −(2/5) Re⟪q(a) + q(v), B(a, v)⟫`. -/
theorem rMinus_sub_rPlus (a v : Space 3 3) :
    rMinus a v - rPlus a v =
      -(2 / 5) * (⟪qMap a + qMap v, qPolarization a v⟫_ℂ).re := by
  rw [rPlus_eq, rMinus_eq, @norm_add_sq ℂ, @norm_sub_sq ℂ, RCLike.re_to_complex]
  ring

/-! ## Transport by a phase and compact `E₆` -/

section Phase

variable {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} {ζ : ℂ}

/-- `(√2)⁻¹ (ζ g a ± ζ g v) = ζ g ((√2)⁻¹ (a ± v))`. -/
private theorem smul_phase_add (c : ℂ) (a v : Space 3 3) :
    c • (ζ • g a + ζ • g v) = ζ • g (c • (a + v)) := by
  rw [map_smul, map_add, smul_comm]; congr 1; rw [smul_add]

private theorem smul_phase_sub (c : ℂ) (a v : Space 3 3) :
    c • (ζ • g a - ζ • g v) = ζ • g (c • (a - v)) := by
  rw [map_smul, map_sub, smul_comm]; congr 1; rw [smul_sub]

/-- `r₊` is invariant under `x ↦ ζ g x`, `|ζ| = 1`, `g` in compact `E₆`. -/
theorem rPlus_phase (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (a v : Space 3 3) :
    rPlus (ζ • g a) (ζ • g v) = rPlus a v := by
  rw [rPlus, rPlus, smul_phase_add, rDet_phase hg hζ]

/-- `r₋` is invariant under `x ↦ ζ g x`, `|ζ| = 1`, `g` in compact `E₆`. -/
theorem rMinus_phase (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (a v : Space 3 3) :
    rMinus (ζ • g a) (ζ • g v) = rMinus a v := by
  rw [rMinus, rMinus, smul_phase_sub, rDet_phase hg hζ]

/-- `D` is invariant under `x ↦ ζ g x`, `|ζ| = 1`, `g` in compact `E₆`. -/
theorem fourPoint_phase (hg : g ∈ compactE6) (hζ : ‖ζ‖ = 1) (a v : Space 3 3) :
    fourPoint (ζ • g a) (ζ • g v) = fourPoint a v := by
  rw [fourPoint, fourPoint, rPlus_phase hg hζ, rMinus_phase hg hζ, rDet_phase hg hζ,
    rDet_phase hg hζ]

end Phase

/-! ## At a zero of `q` -/

/-- At a zero of `q`: `D(a, v) = (2/5)‖B(a, v)‖²` for every `v`. -/
theorem fourPoint_eq_of_qMap_eq_zero {a : Space 3 3} (ha : qMap a = 0) (v : Space 3 3) :
    fourPoint a v = 2 / 5 * ‖qPolarization a v‖ ^ 2 := by
  rw [fourPoint_eq, ha, inner_zero_left]; simp

/-- At a zero of `q`, `D(a, v) = 0` exactly when `B(a, v) = 0`. -/
theorem fourPoint_eq_zero_iff_of_qMap_eq_zero {a : Space 3 3} (ha : qMap a = 0) (v : Space 3 3) :
    fourPoint a v = 0 ↔ qPolarization a v = 0 := by
  rw [fourPoint_eq_of_qMap_eq_zero ha]
  constructor
  · intro h
    have : ‖qPolarization a v‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · intro h; rw [h, norm_zero]; norm_num

/-- The isometry `ι` has range of dimension `16`. -/
theorem finrank_range_iotaE11 : Module.finrank ℂ (LinearMap.range Square.iotaE11.toLinearMap) = 16 := by
  rw [LinearMap.finrank_range_of_inj Square.iotaE11.injective, finrank_euclideanSpace]
  rfl

/-- `B(E₁₁, c E₁₁ + h) = B(E₁₁, h)`. -/
theorem qPolarization_E11_smul_add (c : ℂ) (h : Space 3 3) :
    qPolarization E11 (c • E11 + h) = qPolarization E11 h := by
  rw [qPolarization_eq, qPolarization_eq, qPolar_add_right, qPolar_smul_right, qPolar_self,
    Measure.qMap_E11, smul_zero, zero_add]

/-- At `(E₁₁, 0, 0)`, `D(E₁₁, v) = 0` exactly on `ℂ E₁₁ ⊕ ι(H_{4,2})`. -/
theorem fourPoint_E11_eq_zero_iff (v : Space 3 3) :
    fourPoint E11 v = 0 ↔
      v ∈ (ℂ ∙ E11) ⊔ LinearMap.range Square.iotaE11.toLinearMap := by
  rw [fourPoint_eq_zero_iff_of_qMap_eq_zero Measure.qMap_E11]
  set c := ⟪E11, v⟫_ℂ with hc
  set h := v - c • E11 with hh
  have hv : v = c • E11 + h := by rw [hh]; abel
  have h0 : ⟪E11, h⟫_ℂ = 0 := by
    rw [hh, inner_sub_right, inner_smul_right, Measure.inner_E11_self, mul_one, hc, sub_self]
  have hB : qPolarization E11 v = qPolarization E11 h := by
    rw [hv, qPolarization_E11_smul_add]
  rw [hB]
  constructor
  · intro hq
    have hr : h ∈ LinearMap.range Square.iotaE11.toLinearMap :=
      (Square.mem_range_iotaE11_iff h).2 ⟨hq, h0⟩
    rw [hv]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self E11)) hr
  · intro hmem
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hz0 : ⟪E11, z⟫_ℂ = 0 := ((Square.mem_range_iotaE11_iff z).1 hz).2
    have hcc : c = c' := by
      rw [hc, ← hyz, inner_add_right, inner_smul_right, Measure.inner_E11_self, hz0]; ring
    have hzh : z = h := by
      rw [hh, ← hyz, hcc]; abel
    rw [← hzh]
    exact ((Square.mem_range_iotaE11_iff z).1 hz).1

/-- At `(E₁₁, 0, 0)`, on the orthogonal complement of the state, `D(E₁₁, v) = 0` exactly on the
16-dimensional range of `ι` (`finrank_range_iotaE11`). -/
theorem fourPoint_E11_eq_zero_iff_of_inner {v : Space 3 3} (hv : ⟪E11, v⟫_ℂ = 0) :
    fourPoint E11 v = 0 ↔ v ∈ LinearMap.range Square.iotaE11.toLinearMap := by
  rw [fourPoint_eq_zero_iff_of_qMap_eq_zero Measure.qMap_E11, Square.mem_range_iotaE11_iff]
  exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩

/-- At every coherent state `x = ζ g (E₁₁, 0, 0)` (`|ζ| = 1`, `g` in compact `E₆`), the zero set of
`D(x, ·)` is the image under `g` of `ℂ E₁₁ ⊕ ι(H_{4,2})`, and on `x⊥` it is the image under `g` of
the range of `ι`, of complex dimension `16`. -/
theorem fourPoint_coherent (x : Space 3 3) (hx : IsCoherent x) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, x = ζ • g E11 ∧
      (∀ v, fourPoint x v = 0 ↔
        v ∈ ((ℂ ∙ E11) ⊔ LinearMap.range Square.iotaE11.toLinearMap).map
          (g.toLinearEquiv : Space 3 3 →ₗ[ℂ] Space 3 3)) ∧
      (∀ v, ⟪x, v⟫_ℂ = 0 → (fourPoint x v = 0 ↔
        v ∈ (LinearMap.range Square.iotaE11.toLinearMap).map
          (g.toLinearEquiv : Space 3 3 →ₗ[ℂ] Space 3 3))) ∧
      Module.finrank ℂ ((LinearMap.range Square.iotaE11.toLinearMap).map
        (g.toLinearEquiv : Space 3 3 →ₗ[ℂ] Space 3 3)) = 16 := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := (Measure.Null.isCoherent_iff_orbit_E11 x).1 hx
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  -- membership of `ζ g k` in an image `g S` is membership of `k` in `S`
  have hmem : ∀ (S : Submodule ℂ (Space 3 3)) (k : Space 3 3),
      ζ • g k ∈ S.map (g.toLinearEquiv : Space 3 3 →ₗ[ℂ] Space 3 3) ↔ k ∈ S := by
    intro S k
    rw [Submodule.mem_map_equiv]
    change g.symm (ζ • g k) ∈ S ↔ k ∈ S
    rw [map_smul, LinearIsometryEquiv.symm_apply_apply]
    exact Submodule.smul_mem_iff S hζ0
  refine ⟨ζ, hζ, g, hg, rfl, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨k, rfl⟩ := exists_phase_eq hζ g v
    rw [fourPoint_phase hg hζ, hmem, fourPoint_E11_eq_zero_iff]
  · intro v hv
    obtain ⟨k, rfl⟩ := exists_phase_eq hζ g v
    rw [inner_phase hζ] at hv
    rw [fourPoint_phase hg hζ, hmem, fourPoint_E11_eq_zero_iff_of_inner hv]
  · rw [LinearEquiv.finrank_map_eq, finrank_range_iotaE11]

/-! ## At a unit maximizer -/

/-- `q(e₀) = 𝟏/3`. -/
theorem qMap_e0 : qMap e0 = (1 / 3 : ℂ) • one := by
  rw [e0, Triangle.qMap_smul, qMap_one, inv_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- `B(𝟏, w) = S(Tr(w) 𝟏 − w)`, with `S` the exchange of blocks 1 and 2. -/
theorem qPolarization_one (w : Space 3 3) :
    qPolarization one w = swapBlocks (trUnit w • one - w) := by
  have hq : ∀ y, qMap y = swapBlocks (sharpMap y) := fun y => by
    rw [sharpMap_eq_swap_qMap, swapBlocks_swapBlocks]
  have hss : ∀ a b : Space 3 3, swapBlocks (a - b) = swapBlocks a - swapBlocks b := by
    intro a b; apply Core.ext_block; intro l; fin_cases l <;> rfl
  rw [qPolarization, hq, hq one, hq w, ← hss, ← hss, ← sharpPol, sharpPol_one_left]

/-- `B(e₀, w) = (√3)⁻¹ S(Tr(w) 𝟏 − w)`. -/
theorem qPolarization_e0 (w : Space 3 3) :
    qPolarization e0 w = ((Real.sqrt 3 : ℂ)⁻¹) • swapBlocks (trUnit w • one - w) := by
  rw [← qPolarization_one, qPolarization_eq, qPolarization_eq, e0, qPolar_smul_left, smul_comm]

/-- `‖S x‖`-preservation in the form used below: `‖S(−w)‖ = ‖w‖`. -/
private theorem norm_swapBlocks_neg (w : Space 3 3) : ‖swapBlocks (-w)‖ = ‖w‖ := by
  rw [norm_swapBlocks, norm_neg]

/-- `Tr w = 0` from `⟪e₀, w⟫ = 0`. -/
theorem trUnit_eq_zero_of_inner_e0 {w : Space 3 3} (hw : ⟪e0, w⟫_ℂ = 0) : trUnit w = 0 := by
  rw [trUnit, inner_one_eq_mul_inner_e0, hw, mul_zero]

/-- At the unit maximizer `e₀ = 𝟏/√3`: for `v ⊥ e₀`, `D(e₀, v) = (1/15)‖v − τ_{e₀} v‖²`. -/
theorem fourPoint_e0 {v : Space 3 3} (hv : ⟪e0, v⟫_ℂ = 0) :
    fourPoint e0 v = 1 / 15 * ‖v - tauE e0 v‖ ^ 2 := by
  have ht := trUnit_eq_zero_of_inner_e0 hv
  rw [tauE_e0, fourPoint_eq, qPolarization_e0, ht, zero_smul, zero_sub, qMap_e0, norm_smul,
    norm_swapBlocks_neg, inner_smul_left, @norm_sub_sq ℂ, norm_tauMap]
  -- `⟪𝟏, q(v)⟫ = Tr q(v) = −⟪τv, v⟫/2` for traceless `v`
  have hq : ⟪one, qMap v⟫_ℂ = -⟪tauMap v, v⟫_ℂ / 2 := by
    have h := trUnit_qPolar v v
    rw [qPolar_self, ht] at h
    rw [← trUnit, h]; ring
  have hre : (⟪v, tauMap v⟫_ℂ).re = (⟪tauMap v, v⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have h3 : ‖((Real.sqrt 3 : ℂ)⁻¹)‖ ^ 2 = 1 / 3 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hc : (starRingEnd ℂ) (1 / 3) * (-⟪tauMap v, v⟫_ℂ / 2) =
      ((-1 / 6 : ℝ) : ℂ) * ⟪tauMap v, v⟫_ℂ := by
    simp only [map_div₀, map_one, map_ofNat]; push_cast; ring
  rw [hq, RCLike.re_to_complex, hre, mul_pow, h3, hc, Complex.re_ofReal_mul]
  ring

section Maximizer

/-! The hypothesis `rDet e = 2/15` on a unit vector `e` says that `e` maximizes `r` on the unit
sphere: `2/15` is the maximum of `r` on unit vectors (`Null.rDet_le`, the zero and maximum classification), and it
is attained exactly on the orbit of `e₀` under the phases and compact `E₆`
(`Null.rDet_eq_iff_orbit_e0`). -/

variable {e : Space 3 3}

/-- At every unit maximizer `e` of `r` (`‖e‖ = 1`, `r(e) = 2/15`): for `v ⊥ e`,
`D(e, v) = (1/15)‖v − τ_e v‖²`. -/
theorem fourPoint_maximizer (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) {v : Space 3 3}
    (hv : ⟪e, v⟫_ℂ = 0) : fourPoint e v = 1 / 15 * ‖v - tauE e v‖ ^ 2 := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  obtain ⟨w, rfl⟩ := exists_phase_eq hζ g v
  rw [inner_phase hζ] at hv
  rw [fourPoint_phase hg hζ, fourPoint_e0 hv, tauE_phase hg hζ, tauE_e0, ← smul_sub, ← map_sub,
    norm_phase hζ]

/-- At every unit maximizer `e`: for `v ⊥ e`, `D(e, v) = 0` exactly when `τ_e v = v`. -/
theorem fourPoint_maximizer_eq_zero_iff (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) {v : Space 3 3}
    (hv : ⟪e, v⟫_ℂ = 0) : fourPoint e v = 0 ↔ tauE e v = v := by
  rw [fourPoint_maximizer he hr hv]
  constructor
  · intro h
    have : ‖v - tauE e v‖ ^ 2 = 0 := by linarith
    exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))).symm
  · intro h; rw [h, sub_self, norm_zero]; norm_num

end Maximizer

/-- The octonionic Hermitian matrices have real dimension `27`. -/
theorem finrank_hermitian3 : Module.finrank ℝ Hermitian3 = 27 := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi_fintype]
  simp [Module.finrank_prod, Quaternion.finrank_eq_four]

/-- The traceless octonionic Hermitian matrices have real dimension `26`. -/
theorem finrank_tracelessHermitian3 : Module.finrank ℝ TracelessHermitian3 = 26 := by
  have hsurj : LinearMap.range jordanTraceLinear = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    refine ⟨(fun _ => r / 3, fun _ => 0), ?_⟩
    show jordanTrace _ = r
    simp only [jordanTrace, Fin.sum_univ_three]
    ring
  have h := LinearMap.finrank_range_add_finrank_ker jordanTraceLinear
  rw [hsurj, finrank_top, Module.finrank_self, finrank_hermitian3] at h
  rw [TracelessHermitian3]
  omega

/-- `J ∩ e₀⊥` has real dimension `26`. -/
theorem finrank_J0 : Module.finrank ℝ J0 = 26 := by
  obtain ⟨I, -, -⟩ := albertCartanForm_e0
  rw [I.finrank_eq, finrank_tracelessHermitian3]

/-- At every unit maximizer `e` (`Null.rDet_le`), the vectors `v ⊥ e` with `D(e, v) = 0` form a
real subspace of dimension `26`, namely `J_e ∩ e⊥`, and `Re F_e` is Cartan's cubic on it: there is a
real isometry `I` from the traceless Albert algebra onto this set with `Re F_e ∘ I` the Cartan form
of `theorem_B_real`. -/
theorem exists_fourPoint_zero_set {e : Space 3 3} (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) :
    ∃ I : J0 →ₗᵢ[ℝ] Space 3 3,
      Set.range I = {v | ⟪e, v⟫_ℂ = 0 ∧ fourPoint e v = 0} ∧
      Module.finrank ℝ (LinearMap.range I.toLinearMap) = 26 ∧
      AlbertCartanForm (fun y : J0 => (FE e (I y)).re) (Real.sqrt 6) := by
  obtain ⟨I, hI, hC⟩ := albertCartanForm_e he hr
  refine ⟨I, ?_, by rw [LinearMap.finrank_range_of_inj I.injective, finrank_J0], hC⟩
  rw [hI]
  ext v
  constructor
  · rintro ⟨h1, h0⟩
    exact ⟨h0, (fourPoint_maximizer_eq_zero_iff he hr h0).2 h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨(fourPoint_maximizer_eq_zero_iff he hr h0).1 h1, h0⟩

/-! ## The great circle through a zero of `q` -/

/-- For a zero `p` of `q` and a direction `v` with `B(p, v) = 0`:
`r(cos t · p + sin t · v) = sin⁴ t · r(v)` for every real `t`. -/
theorem rDet_cos_smul_add_sin_smul {p v : Space 3 3} (hp : qMap p = 0)
    (hB : qPolarization p v = 0) (t : ℝ) :
    rDet ((Real.cos t : ℂ) • p + (Real.sin t : ℂ) • v) = Real.sin t ^ 4 * rDet v := by
  have hq : qMap ((Real.cos t : ℂ) • p + (Real.sin t : ℂ) • v) = (Real.sin t : ℂ) ^ 2 • qMap v := by
    rw [qMap_add, Triangle.qMap_smul, Triangle.qMap_smul, hp, qPolar_smul_left, qPolar_smul_right]
    rw [qPolarization_eq, smul_eq_zero] at hB
    rw [hB.resolve_left two_ne_zero]
    simp
  rw [Triangle.rDet_eq, Triangle.rDet_eq, hq, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  rw [mul_pow, ← pow_mul, pow_abs]
  rw [show Real.sin t ^ (2 * 2) = Real.sin t ^ 4 by norm_num,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sin t ^ 4)]
  ring

/-! ## The sixteen directions and the square -/

/-- At a zero `a` of `q`, along a direction `v` with `B(a, v) = 0`: `r₊ = r₋ = r(v)/4`. -/
theorem rPlus_rMinus_of_polarization_eq_zero {a v : Space 3 3} (ha : qMap a = 0)
    (hB : qPolarization a v = 0) : rPlus a v = rDet v / 4 ∧ rMinus a v = rDet v / 4 := by
  rw [rPlus_eq, rMinus_eq, ha, hB, Triangle.rDet_eq]
  constructor <;> simp <;> ring

/-- `cor:compression-everywhere` read through `r₊` and `r₋`: at the coherent state `x₀ = ζ g (E₁₁, 0, 0)`
(every coherent state has this form, `Null.isCoherent_iff_orbit_E11`) the isometry `g ∘ ι` of
`Square.restriction_of_eq` has range `T_{x₀}`, compresses `Π₂₇` to `(4/5) Π₁₀`, and satisfies
`r₊ = r₋ = r(g ι u)/4` and `⟪u^{⊗2}, Π₁₀ u^{⊗2}⟫ = 5 r₊(x₀, g ι u) = 5 r₋(x₀, g ι u)` for every `u`. -/
theorem restriction_fourPoint {ζ : ℂ} (hζ : ‖ζ‖ = 1) {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3}
    (hg : g ∈ compactE6) :
    (∀ y, y ∈ LinearMap.range (g.toLinearIsometry.comp Square.iotaE11).toLinearMap ↔
        qMap (ζ • g E11 + y) - qMap (ζ • g E11) - qMap y = 0 ∧ ⟪ζ • g E11, y⟫_ℂ = 0) ∧
      (∀ u v, ⟪tpow 2 (g (Square.iotaE11 u)), Pi27 (tpow 2 (g (Square.iotaE11 v)))⟫_ℂ =
        (4 / 5 : ℂ) * ⟪tpow 2 u, Pi10 (tpow 2 v)⟫_ℂ) ∧
      (∀ u, rPlus (ζ • g E11) (g (Square.iotaE11 u)) = rDet (g (Square.iotaE11 u)) / 4 ∧
        rMinus (ζ • g E11) (g (Square.iotaE11 u)) = rDet (g (Square.iotaE11 u)) / 4) ∧
      ∀ u, detectionProbability Pi10 u = 5 * rPlus (ζ • g E11) (g (Square.iotaE11 u)) ∧
        detectionProbability Pi10 u = 5 * rMinus (ζ • g E11) (g (Square.iotaE11 u)) := by
  obtain ⟨-, hrange, hcomp⟩ := Square.restriction_of_eq hζ hg
  have hq : qMap (ζ • g E11) = 0 :=
    ((Triangle.isCoherent_iff _).1 (Null.isCoherent_smul_map hζ hg isCoherent_E11)).2
  have hpm : ∀ u, rPlus (ζ • g E11) (g (Square.iotaE11 u)) = rDet (g (Square.iotaE11 u)) / 4 ∧
      rMinus (ζ • g E11) (g (Square.iotaE11 u)) = rDet (g (Square.iotaE11 u)) / 4 := by
    intro u
    have hB : qPolarization (ζ • g E11) (g (Square.iotaE11 u)) = 0 :=
      ((hrange (g (Square.iotaE11 u))).1 ⟨u, rfl⟩).1
    exact rPlus_rMinus_of_polarization_eq_zero hq hB
  refine ⟨hrange, hcomp, hpm, fun u => ?_⟩
  have hr : rDet (g (Square.iotaE11 u)) = 4 / 5 * detectionProbability Pi10 u := by
    rw [rDet, detectionProbability, detectionProbability, hcomp, Complex.mul_re]
    norm_num
  rw [(hpm u).1, (hpm u).2, hr]
  constructor <;> ring

/-! ## Cartan's cubic as the antisymmetric part -/

/-- On `J`, `⟪x^#, x⟫` is real. -/
theorem inner_sharpMap_self_real {v : Space 3 3} (hv : tauMap v = v) :
    ⟪sharpMap v, v⟫_ℂ = ((⟪sharpMap v, v⟫_ℂ).re : ℂ) := by
  have hs : tauMap (sharpMap v) = sharpMap v := by rw [← sharpMap_tauMap, hv]
  have h := inner_tauMap_tauMap (sharpMap v) v
  rw [hs, hv] at h
  -- `⟪s, v⟫ = ⟪v, s⟫ = conj ⟪s, v⟫`
  have hc : conj ⟪sharpMap v, v⟫_ℂ = ⟪sharpMap v, v⟫_ℂ := by
    rw [inner_conj_symm, ← h]
  exact (Complex.conj_eq_iff_re.1 hc).symm

/-- At `e₀`, for `v ∈ J ∩ e₀⊥`: `r₋ − r₊ = (2/5)(√3)⁻¹ Re⟪v^#, v⟫`. -/
theorem rMinus_sub_rPlus_e0 {v : Space 3 3} (h0 : ⟪e0, v⟫_ℂ = 0) :
    rMinus e0 v - rPlus e0 v = 2 / 5 * (Real.sqrt 3)⁻¹ * (⟪sharpMap v, v⟫_ℂ).re := by
  have ht := trUnit_eq_zero_of_inner_e0 h0
  rw [rMinus_sub_rPlus, qPolarization_e0, ht, zero_smul, zero_sub, qMap_e0, inner_smul_right,
    inner_add_left, inner_smul_left]
  have hS : ∀ w : Space 3 3, swapBlocks (-w) = -swapBlocks w := by
    intro w; apply Core.ext_block; intro l; fin_cases l <;> simp [swapBlocks]
  have h1 : ⟪one, swapBlocks (-v)⟫_ℂ = 0 := by
    have : one = swapBlocks one := by apply Core.ext_block; intro l; fin_cases l <;> simp [swapBlocks, one]
    rw [this, Measure.inner_swapBlocks, inner_neg_right, ← trUnit, ht, neg_zero]
  have h2 : ⟪qMap v, swapBlocks (-v)⟫_ℂ = -⟪sharpMap v, v⟫_ℂ := by
    rw [hS, inner_neg_right, sharpMap_eq_swap_qMap, ← Measure.inner_swapBlocks (qMap v) (swapBlocks v),
      swapBlocks_swapBlocks]
  rw [h1, h2]
  simp only [map_div₀, map_one, map_ofNat, mul_zero, zero_add, mul_neg, Complex.neg_re]
  rw [show ((Real.sqrt 3 : ℂ)⁻¹) = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  ring

/-- `√2 · √3 = √6`. -/
private theorem sqrt_two_mul_sqrt_three : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- At `e₀`, for `v ∈ J ∩ e₀⊥` (`τ v = v`, `⟪e₀, v⟫ = 0`): Cartan's cubic is the antisymmetric part
of the four-point data, `F_{e₀}(v) = (15/√2)(r₋ − r₊)`. -/
theorem FE_e0_eq_rMinus_sub_rPlus {v : Space 3 3} (hv : tauMap v = v) (h0 : ⟪e0, v⟫_ℂ = 0) :
    FE e0 v = ((15 / Real.sqrt 2 * (rMinus e0 v - rPlus e0 v) : ℝ) : ℂ) := by
  have hs : tauMap (sharpMap v) = sharpMap v := by rw [← sharpMap_tauMap, hv]
  rw [FE_e0, hs, inner_sharpMap_self_real hv, rMinus_sub_rPlus_e0 h0]
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h6 : Real.sqrt 6 = 15 / Real.sqrt 2 * (2 / 5 * (Real.sqrt 3)⁻¹) := by
    rw [← sqrt_two_mul_sqrt_three]
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [h6]
  push_cast
  ring

/-- At `e₀`, for `v ∈ J ∩ e₀⊥`: `r₋ − r₊ = (2√3/5) N(v)`. -/
theorem rMinus_sub_rPlus_e0_eq_Ncubic {v : Space 3 3} (hv : tauMap v = v) (h0 : ⟪e0, v⟫_ℂ = 0) :
    (((rMinus e0 v - rPlus e0 v : ℝ)) : ℂ) = ((2 * Real.sqrt 3 / 5 : ℝ) : ℂ) * Ncubic v := by
  have h := FE_e0_eq_rMinus_sub_rPlus hv h0
  rw [FE_e0_eq] at h
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  -- multiply `F_{e₀} = (15/√2)(r₋ − r₊)` by `√2/15` and use `√2 √6 = 2√3`
  have hd : (((rMinus e0 v - rPlus e0 v : ℝ)) : ℂ) =
      ((Real.sqrt 2 / 15 : ℝ) : ℂ) * ((15 / Real.sqrt 2 * (rMinus e0 v - rPlus e0 v) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  have h26 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 6 : ℂ) = 2 * (Real.sqrt 3 : ℂ) := by
    exact_mod_cast sqrt_two_mul_sqrt_six
  rw [hd, ← h]
  push_cast
  linear_combination (Ncubic v / 5) * h26

/-- At every unit maximizer `e` and `v ∈ J_e ∩ e⊥` (`τ_e v = v`, `⟪e, v⟫ = 0`):
`F_e(v) = (15/√2)(r₋ − r₊)`. -/
theorem FE_eq_rMinus_sub_rPlus {e : Space 3 3} (he : ‖e‖ = 1) (hr : rDet e = 2 / 15)
    {v : Space 3 3} (hv : tauE e v = v) (h0 : ⟪e, v⟫_ℂ = 0) :
    FE e v = ((15 / Real.sqrt 2 * (rMinus e v - rPlus e v) : ℝ) : ℂ) := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := exists_phase_of_rDet_max he hr
  obtain ⟨w, rfl⟩ := exists_phase_eq hζ g v
  rw [inner_phase hζ] at h0
  rw [tauE_phase_eq_self_iff hg hζ] at hv
  rw [FE_phase hg hζ, rMinus_phase hg hζ, rPlus_phase hg hζ, FE_e0_eq_rMinus_sub_rPlus hv h0]

end QuantumLoops.Measure
