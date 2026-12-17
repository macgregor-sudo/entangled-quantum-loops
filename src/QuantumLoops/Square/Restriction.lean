/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Square.Blocks
public import QuantumLoops.Square.Forms
public import QuantumLoops.Triangle.Q
public import QuantumLoops.Triangle.QCubic
public import QuantumLoops.Measure.NormalForm
public import QuantumLoops.Measure.Transport
public import QuantumLoops.Measure.Null

/-!
# The square inside the triangle (`cor:compression-everywhere`)

Let `x₀` be a coherent state of the triangle's test `Π₂₇`, and let
`T_{x₀} = {h : dq(x₀) h = 0, ⟪x₀, h⟫ = 0}` with `dq(x₀) h = q(x₀ + h) − q(x₀) − q(h)`. In the form of `cor:compression-everywhere` used
here, `dim T_{x₀} = 16` and an isometry
`ι : H_{4,2} → H_{3,3}` onto `T_{x₀}` compresses `Π₂₇` to `(4/5) Π₁₀`:
`(ι ⊗ ι)† Π₂₇ (ι ⊗ ι) = (4/5) Π₁₀` on `Sym² H_{4,2}`. Here the compression is stated on pure squares,
`⟪(ι u)^{⊗2}, Π₂₇ (ι v)^{⊗2}⟫ = (4/5)⟪u^{⊗2}, Π₁₀ v^{⊗2}⟫`, which determines it since pure squares
span `Sym²`.

The Lean proof uses the zero `(E₁₁, 0, 0)` in place of the closed triangle `p` of `thm:compression`.
At this zero the isometry `ι = iotaE11` of
`QuantumLoops.Square.Blocks` does it: `q(ι y)` is an isometric placement of the ten forms
`(P, R, ρ₁, ρ₂)` (`qMap_iotaE11_eq_jPlace`), so `⟪(ι u)^{⊗2}, Π₂₇ (ι v)^{⊗2}⟫ = (2/5)⟪q(ι u), q(ι v)⟫`
is `(2/5)` times the sum of the products of the ten forms, while `Π₁₀` contributes `(1/2)` of the same
sum (its representing vectors have squared norm `2`). The ratio is `4/5`.

Every coherent state is `ζ g (E₁₁, 0, 0)` with `|ζ| = 1` and `g` in compact `E₆`
(`Measure.Null.isCoherent_iff_orbit_E11`, from the normal form `quoted_a`: a unit zero of `q` in normal
form has exactly one nonzero diagonal entry, equal to `1`). Compact `E₆` transforms `q` by a linear
isometry, `q(g x) = Φ_g(q(x))` with `Φ_g = S τ g τ S` (`qMap_map_compactE6`), from
the sharp map formulas (e), `(g x)^# = τ g τ x^#`, and `x^# = S q(x)`; so `ι' = g ∘ ι` works at
`ζ g (E₁₁, 0, 0)`.

## Main results

* `inner_tpow_Pi10_tpow`: `⟪u^{⊗2}, Π₁₀ v^{⊗2}⟫ = (1/2)⟪(P, R, ρ₁, ρ₂)(u), (P, R, ρ₁, ρ₂)(v)⟫`.
* `inner_tpow_iotaE11_Pi27_tpow`: the compression at the base point.
* `restriction_E11`: `cor:compression-everywhere` at `x₀ = (E₁₁, 0, 0)`.
* `qTwist`, `qMap_map_compactE6`, `inner_qTwist`: covariance of `q` under compact `E₆`.
* `Measure.Null.isCoherent_iff_orbit_E11`: the coherent states are the `ζ g (E₁₁, 0, 0)`
  (the zero-orbit characterization in `thm:plane` (a)).
* `restriction_of_eq`, `restriction`: `cor:compression-everywhere` at every coherent state, with
  `dim T_{x₀} = 16`; `restriction_multiplicities`: the multiplicities `10` and `136 − 10 = 126`.
* `restriction_E11_signed`: at `x₀ = (E₁₁, 0, 0)` the isometry
  `ι` sends each coordinate to plus or minus one coordinate, injectively, and the remaining
  coordinates of `ι y` vanish.
* `span_qMap_iotaE11_entries`: quadrics of the second fundamental form. The
  restrictions of the 27 entries of `q` to the tangent directions `T_{x₀}` span the same space of
  quadratic forms as the ten forms of the square.

## References

* J. M. Landsberg and L. Manivel, *On the projective geometry of rational homogeneous varieties*
  (2003), Sect. 3.3, Prop. 3.4 (the second fundamental form of the complex Cayley plane).
* The transitivity of compact `E₆` and the phases on the coherent states rests on the normal form
  of O. Loos, *Bounded symmetric domains and Jordan pairs*, 1977, and I. Yokota, *Exceptional Lie
  groups*, arXiv:0902.0431, Lemma 3.8.1 and Proposition 3.8.2 (`quoted_a`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Square

/-! ## The compression at the base point `(E₁₁, 0, 0)` -/

/-- The pairings of `Π₁₀` on pure squares: `⟪u^{⊗2}, Π₁₀ v^{⊗2}⟫` is half the inner product of the
vectors `(P, R, ρ₁, ρ₂)` of the ten forms at `u` and at `v`. -/
theorem inner_tpow_Pi10_tpow (u v : Space 4 2) :
    ⟪tpow 2 u, Pi10 (tpow 2 v)⟫_ℂ = (1 / 2 : ℂ) * ⟪formsVec10 u, formsVec10 v⟫_ℂ := by
  -- the ten representing vectors are orthogonal of squared norm `2`
  rw [Pi10, Core.inner_tpow_formProj_tpow forms10 _ represents_formVec10 (fun _ => 2)
    (fun _ => by norm_num) (fun v w => by rw [inner_formVec10]) u v]
  simp only [formsVec10, PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Complex.star_def]
  push_cast
  ring

/-- `cor:compression-everywhere` at the base point, the compression:
`⟪(ι u)^{⊗2}, Π₂₇ (ι v)^{⊗2}⟫ = (4/5)⟪u^{⊗2}, Π₁₀ v^{⊗2}⟫` for the isometry `ι = iotaE11`. -/
theorem inner_tpow_iotaE11_Pi27_tpow (u v : Space 4 2) :
    ⟪tpow 2 (iotaE11 u), Pi27 (tpow 2 (iotaE11 v))⟫_ℂ =
      (4 / 5 : ℂ) * ⟪tpow 2 u, Pi10 (tpow 2 v)⟫_ℂ := by
  -- `⟪x⊗x, Π₂₇ y⊗y⟫ = (2/5)⟪q x, q y⟫`, and `q ∘ ι` is the isometric placement of the ten forms
  rw [Triangle.inner_tpow_Pi27_tpow, qMap_iotaE11_eq_jPlace, qMap_iotaE11_eq_jPlace,
    LinearIsometry.inner_map_map, inner_tpow_Pi10_tpow]
  ring

/-- `cor:compression-everywhere` at `x₀ = (E₁₁, 0, 0)`: the isometry `ι = iotaE11`, which sends each
coordinate to plus or minus one coordinate, maps onto `T_{x₀}`, and compresses `Π₂₇` to
`(4/5) Π₁₀` on pure squares. -/
theorem restriction_E11 :
    (∀ y, y ∈ LinearMap.range iotaE11.toLinearMap ↔
        qMap (E11 + y) - qMap E11 - qMap y = 0 ∧ ⟪E11, y⟫_ℂ = 0) ∧
      ∀ u v, ⟪tpow 2 (iotaE11 u), Pi27 (tpow 2 (iotaE11 v))⟫_ℂ =
        (4 / 5 : ℂ) * ⟪tpow 2 u, Pi10 (tpow 2 v)⟫_ℂ :=
  ⟨mem_range_iotaE11_iff, inner_tpow_iotaE11_Pi27_tpow⟩

/-! ## Covariance of `q` under compact `E₆` -/

/-- The exchange `S` of blocks 1 and 2 is additive. -/
theorem swapBlocks_add (a b : Space 3 3) :
    Measure.swapBlocks (a + b) = Measure.swapBlocks a + Measure.swapBlocks b := by
  apply Core.ext_block; intro l
  fin_cases l <;> simp [Measure.swapBlocks]

/-- The exchange `S` of blocks 1 and 2 commutes with scalars. -/
theorem swapBlocks_smul (c : ℂ) (a : Space 3 3) :
    Measure.swapBlocks (c • a) = c • Measure.swapBlocks a := by
  apply Core.ext_block; intro l
  fin_cases l <;> simp [Measure.swapBlocks]

/-- The linear map `Φ_g = S τ g τ S`, with `S` the exchange of blocks 1 and 2 and `τ` the
conjugation; compact `E₆` acts on the values of `q` through it (`qMap_map_compactE6`). -/
def qTwist (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) : Space 3 3 →ₗ[ℂ] Space 3 3 where
  toFun w := Measure.swapBlocks (tauMap (g (tauMap (Measure.swapBlocks w))))
  map_add' a b := by
    simp only [swapBlocks_add, Measure.tauMap_add, map_add]
  map_smul' c a := by
    simp only [swapBlocks_smul, Measure.tauMap_smul, map_smul, Complex.conj_conj,
      RingHom.id_apply]

/-- `Φ_g` preserves the inner product. -/
theorem inner_qTwist (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (a b : Space 3 3) :
    ⟪qTwist g a, qTwist g b⟫_ℂ = ⟪a, b⟫_ℂ := by
  change ⟪Measure.swapBlocks (tauMap (g (tauMap (Measure.swapBlocks a)))),
    Measure.swapBlocks (tauMap (g (tauMap (Measure.swapBlocks b))))⟫_ℂ = _
  rw [Measure.inner_swapBlocks, Measure.inner_tauMap_tauMap,
    LinearIsometryEquiv.inner_map_map, Measure.inner_tauMap_tauMap, Measure.inner_swapBlocks]

/-- `Φ_g` is injective. -/
theorem qTwist_injective (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) : Function.Injective (qTwist g) := by
  intro a b h
  have h0 : qTwist g (a - b) = 0 := by rw [map_sub, h, sub_self]
  have h1 : ⟪a - b, a - b⟫_ℂ = 0 := by rw [← inner_qTwist g, h0, inner_zero_left]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h1)

/-- The sharp map formulas(e) for `q`, with the twist as a linear map: `q(g x) = S τ g τ S q(x)` for `g`
in compact `E₆` (`Measure.qMap_compactE6`). -/
theorem qMap_map_compactE6 {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6) (x : Space 3 3) :
    qMap (g x) = qTwist g (qMap x) :=
  Measure.qMap_compactE6 hg x

/-! ## The coherent states -/

/-- A diagonal normal form whose diagonal is the indicator of `i` is `(Eᵢᵢ, 0, 0)`. -/
theorem ofBlocks_diagonal_eq_single (l : Fin 3 → ℝ) (i : Fin 3)
    (h : ∀ j, l j = if j = i then 1 else 0) :
    ofBlocks ![Matrix.diagonal (fun j => (l j : ℂ)), 0, 0] =
      ofBlocks ![Matrix.single i i 1, 0, 0] := by
  have hM : Matrix.diagonal (fun j => (l j : ℂ)) = Matrix.single i i 1 := by
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [h, Matrix.diagonal]
  rw [hM]

/-! ## The compression at every coherent state -/

/-- `cor:compression-everywhere` at `x₀ = ζ g (E₁₁, 0, 0)`, `|ζ| = 1`, `g` in compact `E₆`: the isometry
`g ∘ ι` has range of dimension `16`, equal to `T_{x₀}`, and compresses `Π₂₇` to `(4/5) Π₁₀` on pure
squares. -/
theorem restriction_of_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3}
    (hg : g ∈ compactE6) :
    Module.finrank ℂ (LinearMap.range (g.toLinearIsometry.comp iotaE11).toLinearMap) = 16 ∧
      (∀ y, y ∈ LinearMap.range (g.toLinearIsometry.comp iotaE11).toLinearMap ↔
        qMap (ζ • g E11 + y) - qMap (ζ • g E11) - qMap y = 0 ∧ ⟪ζ • g E11, y⟫_ℂ = 0) ∧
      ∀ u v, ⟪tpow 2 (g (iotaE11 u)), Pi27 (tpow 2 (g (iotaE11 v)))⟫_ℂ =
        (4 / 5 : ℂ) * ⟪tpow 2 u, Pi10 (tpow 2 v)⟫_ℂ := by
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at hζ; exact zero_ne_one hζ
  refine ⟨?_, ?_, ?_⟩
  · -- an isometry is injective, and `dim H_{4,2} = 16`
    rw [LinearMap.finrank_range_of_inj (g.toLinearIsometry.comp iotaE11).injective,
      finrank_euclideanSpace]
    rfl
  · intro y
    -- write `y = ζ g k`
    set k := ζ⁻¹ • g.symm y with hk
    have hy : y = ζ • g k := by
      rw [hk, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hζ0,
        one_smul]
    have hrange : y ∈ LinearMap.range (g.toLinearIsometry.comp iotaE11).toLinearMap ↔
        k ∈ LinearMap.range iotaE11.toLinearMap := by
      simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap, LinearIsometry.coe_comp,
        Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨ζ⁻¹ • u, ?_⟩
        rw [map_smul, hk, ← hu, LinearIsometryEquiv.symm_apply_apply]
      · rintro ⟨u, hu⟩
        refine ⟨ζ • u, ?_⟩
        rw [map_smul, map_smul, hu, hy]
    have hpolar : qMap (ζ • g E11 + y) - qMap (ζ • g E11) - qMap y =
        ζ ^ 2 • qTwist g (qMap (E11 + k) - qMap E11 - qMap k) := by
      rw [hy, ← smul_add, ← map_add, Triangle.qMap_smul, Triangle.qMap_smul, Triangle.qMap_smul,
        qMap_map_compactE6 hg, qMap_map_compactE6 hg, qMap_map_compactE6 hg, map_sub, map_sub,
        smul_sub, smul_sub]
    have hinner : ⟪ζ • g E11, y⟫_ℂ = ⟪E11, k⟫_ℂ := by
      rw [hy, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, ← mul_assoc,
        Complex.conj_mul', hζ]
      simp
    rw [hrange, mem_range_iotaE11_iff, hpolar, hinner, smul_eq_zero,
      or_iff_right (pow_ne_zero 2 hζ0), map_eq_zero_iff _ (qTwist_injective g)]
  · intro u v
    rw [Triangle.inner_tpow_Pi27_tpow, qMap_map_compactE6 hg, qMap_map_compactE6 hg, inner_qTwist,
      ← Triangle.inner_tpow_Pi27_tpow, inner_tpow_iotaE11_Pi27_tpow]

/-- **`cor:compression-everywhere`.** At every coherent state `x₀` of `Π₂₇` there is an isometry
`ι : H_{4,2} → H_{3,3}` whose range, of dimension `16`, is
`T_{x₀} = {y : q(x₀ + y) − q(x₀) − q(y) = 0, ⟪x₀, y⟫ = 0}`, with
`⟪(ι u)^{⊗2}, Π₂₇ (ι v)^{⊗2}⟫ = (4/5)⟪u^{⊗2}, Π₁₀ v^{⊗2}⟫` for all `u, v`. -/
theorem restriction (x₀ : Space 3 3) (h : IsCoherent x₀) :
    ∃ ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3,
      Module.finrank ℂ (LinearMap.range ι.toLinearMap) = 16 ∧
      (∀ y, y ∈ LinearMap.range ι.toLinearMap ↔
        qMap (x₀ + y) - qMap x₀ - qMap y = 0 ∧ ⟪x₀, y⟫_ℂ = 0) ∧
      ∀ u v, ⟪tpow 2 (ι u), Pi27 (tpow 2 (ι v))⟫_ℂ =
        (4 / 5 : ℂ) * ⟪tpow 2 u, Pi10 (tpow 2 v)⟫_ℂ := by
  obtain ⟨ζ, hζ, g, hg, rfl⟩ := (Measure.Null.isCoherent_iff_orbit_E11 x₀).1 h
  exact ⟨_, restriction_of_eq hζ hg⟩

/-- `cor:compression-everywhere`, the multiplicities: `Π₁₀` has rank `10` inside `Sym² H_{4,2}` of
dimension `136`, so the compressed test has eigenvalue `4/5` with multiplicity `10` and `0` with
multiplicity `136 − 10 = 126`. -/
theorem restriction_multiplicities :
    Module.finrank ℂ (formSpan forms10) = 10 ∧ Module.finrank ℂ (symSub 4 2 2) = 136 :=
  ⟨finrank_formSpan_forms10, Core.finrank_symSub_four_two_two⟩

section Coordinates

open QuantumLoops.Core

/-! ## `cor:compression-everywhere`: `ι` permutes coordinates with signs -/

/-- Where `ι` sends the coordinate `(ℓ, i, j)` of `H_{4,2}` (`ℓ = 0, 1, 2, 3` for `A, B, C, D`). -/
def iotaPos : Fin 4 → Fin 2 → Fin 2 → Idx 3 3 :=
  ![![![(1, 1, 1), (1, 1, 2)], ![(1, 2, 1), (1, 2, 2)]],
    ![![(2, 1, 1), (2, 1, 2)], ![(2, 2, 1), (2, 2, 2)]],
    ![![(0, 1, 0), (2, 0, 2)], ![(0, 2, 0), (2, 0, 1)]],
    ![![(0, 0, 1), (0, 0, 2)], ![(1, 2, 0), (1, 1, 0)]]]

/-- The sign with which `ι` carries the coordinate `(ℓ, i, j)`. -/
def iotaSign : Fin 4 → Fin 2 → Fin 2 → ℂ :=
  ![![![1, 1], ![1, 1]], ![![1, 1], ![1, 1]], ![![-1, 1], ![-1, -1]], ![![1, 1], ![-1, 1]]]

/-- At `x₀ = (E₁₁, 0, 0)` the isometry `ι` onto `T_{x₀}`,
which compresses `Π₂₇` to `(4/5)Π₁₀`, can be taken to permute matrix entries with signs: there are
an injective map `σ` from the 16 coordinates of `H_{4,2}` to the 27 coordinates of `H_{3,3}` and
signs `s = ±1` with `(ι y)_{σ p} = s_p y_p`, and every other coordinate of `ι y` is zero. -/
theorem restriction_E11_signed :
    ∃ ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3,
      (∀ y, y ∈ LinearMap.range ι.toLinearMap ↔
        qMap (E11 + y) - qMap E11 - qMap y = 0 ∧ ⟪E11, y⟫_ℂ = 0) ∧
      (∀ u v, ⟪tpow 2 (ι u), Pi27 (tpow 2 (ι v))⟫_ℂ =
        (4 / 5 : ℂ) * ⟪tpow 2 u, Pi10 (tpow 2 v)⟫_ℂ) ∧
      ∃ σ : Idx 4 2 → Idx 3 3, Function.Injective σ ∧
        ∃ s : Idx 4 2 → ℂ, (∀ p, s p = 1 ∨ s p = -1) ∧
          ∀ y : Space 4 2, (∀ p, ι y (σ p) = s p * y p) ∧
            ∀ r, (∀ p, σ p ≠ r) → ι y r = 0 := by
  refine ⟨iotaE11, restriction_E11.1, restriction_E11.2, fun p => iotaPos p.1 p.2.1 p.2.2,
    by decide, fun p => iotaSign p.1 p.2.1 p.2.2, ?_, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨l, i, j⟩
    fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [iotaSign]
  · rintro ⟨l, i, j⟩
    fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp [iotaPos, iotaSign, iotaE11_apply, iotaFun, ofBlocks, block]
  · -- the eleven coordinates outside the range of `σ`
    have hcov : ∀ r : Idx 3 3, (∀ p : Idx 4 2, iotaPos p.1 p.2.1 p.2.2 ≠ r) →
        r ∈ ({(0, 0, 0), (0, 1, 1), (0, 1, 2), (0, 2, 1), (0, 2, 2), (1, 0, 0), (1, 0, 1),
          (1, 0, 2), (2, 0, 0), (2, 1, 0), (2, 2, 0)} : Finset (Idx 3 3)) := by
      decide
    intro r hr
    have h := hcov r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [iotaE11_apply, iotaFun, ofBlocks]

/-! ## The second fundamental form -/

/-- The second fundamental form at the diagonal unit zero `x₀ = (E₁₁, 0, 0)`. The
restrictions `y ↦ q(ι y)_p` of the 27 entries of `q` to the tangent directions `T_{x₀}` span the
same space of quadratic forms on `H_{4,2}` as the ten forms `P`, `R`, `ρ₁`, `ρ₂`. As `q` is
quadratic and `dq(x₀)` vanishes on `T_{x₀}`, these restrictions are the quadrics of the
second fundamental form of `{q = 0}` at `x₀`; the identification with the projective second
fundamental form of the complex Cayley plane is that of Landsberg and Manivel (2003, Sect. 3.3,
Prop. 3.4), quoted in the paper. -/
theorem span_qMap_iotaE11_entries :
    Submodule.span ℂ (Set.range fun p : Idx 3 3 => fun y : Space 4 2 => qMap (iotaE11 y) p) =
      Submodule.span ℂ (Set.range forms10) := by
  -- `q(ι y) = j (P, R, ρ₁, ρ₂)(y)` with `j` a linear isometry, so each side is a linear image
  -- of the other
  have hexp : ∀ y, formsVec10 y = ∑ v, forms10 v y • EuclideanSpace.single v (1 : ℂ) := by
    intro y
    conv_lhs => rw [← (EuclideanSpace.basisFun Var10 ℂ).sum_repr (formsVec10 y)]
    simp [formsVec10]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    have h : (fun y : Space 4 2 => qMap (iotaE11 y) p) =
        ∑ v, jPlace (EuclideanSpace.single v (1 : ℂ)) p • forms10 v := by
      funext y
      rw [qMap_iotaE11_eq_jPlace, hexp y, map_sum]
      simp [Finset.sum_apply, mul_comm]
    change (fun y : Space 4 2 => qMap (iotaE11 y) p) ∈ _
    rw [h]
    exact Submodule.sum_mem _ fun v _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    have h : forms10 v = ∑ p, star (jPlace (EuclideanSpace.single v (1 : ℂ)) p) •
        fun y : Space 4 2 => qMap (iotaE11 y) p := by
      funext y
      have hi : ⟪jPlace (EuclideanSpace.single v (1 : ℂ)), qMap (iotaE11 y)⟫_ℂ = forms10 v y := by
        rw [qMap_iotaE11_eq_jPlace, LinearIsometry.inner_map_map,
          EuclideanSpace.inner_single_left]
        simp [formsVec10]
      rw [← hi, PiLp.inner_apply]
      simp [Finset.sum_apply, RCLike.inner_apply, mul_comm]
    rw [h]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

end Coordinates

end QuantumLoops.Square
