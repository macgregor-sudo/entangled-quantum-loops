/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Square.Optimal
public import QuantumLoops.Square.Blocks

/-!
# Symmetries of the ten forms and a six-sphere of nearest coherent states

For every unitary `V` of `H_{4,2}` that acts on the ten forms by an
invertible linear substitution, `V ⊗ V` maps `W₁₀` to itself and commutes with `Π₁₀`, and `r₁₀` is
constant on the orbits. The converse is proved here. The direct implication follows from
the explicit unitary construction in `QuantumLoops.Spin.Orbit`.

A coherent state of `Π₁₀` is a unit vector `c` of `H_{4,2}` that `Π₁₀`
annihilates, that is, a unit pure spinor: the ten forms `P`, `R`, `ρ₁`, `ρ₂` vanish at `c`. For
`x⋆ = (I, 0, 0, 0)/√2` one has `|⟪x⋆, c⟫|² ≤ 1/2`, with equality exactly when, after a
phase, `c = ½(1 + i w, 0)` in the octonionic coordinates `(u, v)` of `prop:octonions`, with `w` an
imaginary real octonion of norm `ν(w) = 1`; these rays form a round six-sphere.

In coordinates, `u = (A, i adj C)` and `v = (B, −iD)`. The real octonions are the pairs of real
quaternions, a real quaternion being a matrix `[[α, β], [−β̄, ᾱ]]`; `w = (w_a, w_b)` is imaginary
when `w_a` has zero real part. The parametrization of the imaginary octonions is by `t ∈ ℝ⁷`:
`w_a = [[i t₀, t₁ + i t₂], [−t₁ + i t₂, −i t₀]]`, `w_b = [[t₃ + i t₄, t₅ + i t₆], [−t₅ + i t₆, t₃ − i t₄]]`,
so that `ν(w) = det w_a + det w_b = ‖t‖²`. The point `½(1 + i w, 0)` is then
`sixSpherePoint t = (½(I + i w_a), 0, ½ adj w_b, 0)`.

## Main results

* `tenFormSymmetries`, `tmap_mapsTo_formSpan_forms10`, `tmap_comp_Pi10_comm_of_mem`,
  `detectionProbability_Pi10_map`: equivariance of the ten forms and invariance of `r₁₀`.
* `Quoted_rem_sq_sphere_orbit`, `quoted_rem_sq_sphere_orbit_converse`: the single orbit of unit maximizers
  and its converse, with both directions assembled in `Spin.square_maximum_single_orbit`.
* `pi10_tpow_eq_zero_iff`: `Π₁₀ c^{⊗2} = 0` iff the ten forms vanish at `c`.
* `normSq_inner_xStar_le`: `|⟪x⋆, c⟫|² ≤ 1/2` for every coherent state `c` of `Π₁₀`.
* `normSq_inner_xStar_eq_iff`: equality holds iff `c = ζ · sixSpherePoint t` with `|ζ| = 1` and
  `‖t‖ = 1`.
* `isCoherent10_smul_sixSpherePoint`: each such vector is a coherent state of `Π₁₀`.
* `sixSpherePoint_ray_injective`, `norm_sq_sixSpherePoint_sub`: distinct unit `t` give distinct
  rays, and `t ↦ sixSpherePoint t` is `1/√2` times an isometry: the rays form a round six-sphere.
* `spinorU_sixSpherePoint`, `octCNorm_imagOct`: the point is `u = ½(1 + i w)`, `v = 0`, with
  `ν(w) = ‖t‖²`.

## Compact `Spin(10)`

The pure-spinor map `(u, v) ↦ (ν(u), uv, ν(v))` is equivariant for compact `Spin(10)` acting on
the half-spin representation `ℂ¹⁶ = 𝕆_ℂ ⊕ 𝕆_ℂ` and its vector representation
(Cartan 1938, Chevalley 1954): each element of compact `Spin(10)` acts on the ten forms by a
linear substitution (an element of `SO(10)`). The set `tenFormSymmetries` is the set of all
unitaries of `H_{4,2}` with that property; it contains the image of compact `Spin(10)`, so every
statement proved here for its elements holds in particular for compact `Spin(10)`.

## References

* R. L. Bryant, *Notes on spinors in low dimension* (2020), Sect. 4.
* É. Cartan, *Leçons sur la théorie des spineurs* (1938); C. Chevalley, *The algebraic theory of
  spinors* (1954).

## Proof of the overlap bound

The inequality is proved from the elementary bound `|tr A|² ≤ |A|² + 2|det A|` for `2 × 2` complex
matrices, together with `|det C| ≤ |C|²/2` and `ρ₁ = det A − det C = 0`; the equality case follows
the equality cases of these bounds entry by entry.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops QuantumLoops.Core

namespace QuantumLoops.Square

/-! ## Symmetries of the ten forms -/

/-- The unitaries `V` of `H_{4,2}` that act on the ten forms by an invertible linear substitution:
`(P, R, ρ₁, ρ₂)(V x) = g (P, R, ρ₁, ρ₂)(x)` for a linear automorphism `g` of `ℂ¹⁰`. Compact
`Spin(10)`, acting on `ℂ¹⁶ = 𝕆_ℂ ⊕ 𝕆_ℂ ≅ H_{4,2}` (`prop:octonions`), lies in this set, by the
equivariance of the pure-spinor map to the vector representation (Cartan 1938, Chevalley 1954). -/
def tenFormSymmetries : Set (Space 4 2 ≃ₗᵢ[ℂ] Space 4 2) :=
  {V | ∃ g : EuclideanSpace ℂ Var10 ≃ₗ[ℂ] EuclideanSpace ℂ Var10,
    ∀ x, formsVec10 (V x) = g (formsVec10 x)}

/-- The identity is a symmetry of the ten forms (non-vacuity of `tenFormSymmetries`). -/
theorem refl_mem_tenFormSymmetries :
    LinearIsometryEquiv.refl ℂ (Space 4 2) ∈ tenFormSymmetries :=
  ⟨LinearEquiv.refl ℂ _, fun _ => rfl⟩

/-- For a symmetry `V` of the ten forms (in particular for `V` in
compact `Spin(10)`), `V ⊗ V` maps `W₁₀` into itself. -/
theorem tmap_mapsTo_formSpan_forms10 {V : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2} (hV : V ∈ tenFormSymmetries)
    (t : Copies 4 2 2) (ht : t ∈ formSpan forms10) :
    tmap 2 V.toLinearMap t ∈ formSpan forms10 := by
  obtain ⟨g, hg⟩ := hV
  set A := tmap 2 V.toLinearMap
  -- the forms at `V⁻¹ y` are `g⁻¹` of the forms at `y`
  have hinv : ∀ y, formsVec10 (V.symm y) = g.symm (formsVec10 y) := fun y => by
    rw [← g.symm_apply_apply (formsVec10 (V.symm y)), ← hg, V.apply_symm_apply]
  -- `A w_q` represents `y ↦ f_q(V⁻¹ y)`, a linear combination of the ten forms
  have hgen : ∀ q : Var10, A (formVec (Sum.inl q)) ∈ formSpan forms10 := by
    intro q
    set c : Var10 → ℂ := fun p => g.symm (EuclideanSpace.single p (1 : ℂ)) q
    have hrep : Represents (∑ p, star (c p) • formVec (Sum.inl p))
        (fun y => forms10 q (V.symm y)) := by
      refine ⟨Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ _ (represents_formVec10 p).1, fun y => ?_⟩
      have h1 : forms10 q (V.symm y) = formsVec10 (V.symm y) q := rfl
      have hexp : formsVec10 y = ∑ p, forms10 p y • EuclideanSpace.single p (1 : ℂ) := by
        conv_lhs => rw [← (EuclideanSpace.basisFun Var10 ℂ).sum_repr (formsVec10 y)]
        simp [formsVec10]
      show _ = forms10 q (V.symm y)
      rw [h1, hinv, hexp, map_sum]
      simp only [sum_inner, inner_smul_left, (represents_formVec10 _).2]
      simp [Finset.sum_apply, c, mul_comm]
    have hrep' : Represents (A (formVec (Sum.inl q))) (fun y => forms10 q (V.symm y)) := by
      refine ⟨tmap_mem_symSub 2 _ (represents_formVec10 q).1, fun y => ?_⟩
      show _ = forms10 q (V.symm y)
      rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_tmap_two, tmap_tpow,
        (represents_formVec10 q).2]
      rfl
    rw [represents_unique hrep' hrep]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, represents_formVec10 p⟩)
  -- extend from the generators by linearity
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq⟩ := hx
    rw [represents_unique hq (represents_formVec10 q)]
    exact hgen q
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- For a symmetry `V` of the ten forms, `V ⊗ V` commutes with
`Π₁₀`. -/
theorem tmap_comp_Pi10_comm_of_mem {V : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2} (hV : V ∈ tenFormSymmetries) :
    tmap 2 V.toLinearMap ∘L Pi10 = Pi10 ∘L tmap 2 V.toLinearMap :=
  QuantumLoops.Tools.comp_starProjection_comm_of_mapsTo _ (Core.tmap_mem_unitary 2 V)
    (tmap_mapsTo_formSpan_forms10 hV)

/-- The detection probability `r₁₀` of `Π₁₀` is constant on the
orbits of the symmetries of the ten forms. -/
theorem detectionProbability_Pi10_map {V : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2}
    (hV : V ∈ tenFormSymmetries) (x : Space 4 2) :
    detectionProbability Pi10 (V x) = detectionProbability Pi10 x := by
  -- `r₁₀(V x) = ⟪A t, Π₁₀ A t⟫ = ⟪A t, A Π₁₀ t⟫ = ⟪t, Π₁₀ t⟫` with `A = V ⊗ V`, `t = x ⊗ x`
  have hc := congrArg (· (tpow 2 x)) (tmap_comp_Pi10_comm_of_mem hV)
  simp only [ContinuousLinearMap.comp_apply] at hc
  rw [detectionProbability, detectionProbability, ← LinearIsometryEquiv.coe_toLinearEquiv,
    show (V.toLinearEquiv : Space 4 2 → Space 4 2) x = V.toLinearMap x from rfl,
    ← tmap_tpow, ← hc, ContinuousLinearMap.inner_map_map_of_mem_unitary (Core.tmap_mem_unitary 2 V)]

/-! ## the square orbit and nearest zeros: the orbit of the maximizers -/

/-- The state `x⋆ = (I, 0, 0, 0)/√2`. -/
def xStar : Space 4 2 := ofBlocks ![((Real.sqrt 2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ), 0, 0, 0]

/-- The maximizers of `r₁₀` form one orbit. Compare Bryant's orbit representatives for compact
`Spin(10)` on the unit sphere of `ℂ¹⁶` (R. L. Bryant, *Notes on spinors in low dimension*, 2020,
Sect. 4). The proof in this library uses explicit unitary maps. In terms of
the group `tenFormSymmetries`, which contains compact `Spin(10)`: on unit vectors `r₁₀ ≤ 1/8`, and
`r₁₀ = 1/8` exactly on the orbit of `x⋆`. The reverse implication is proved in
`quoted_rem_sq_sphere_orbit_converse`, and the reversed loops are unit vectors with `r₁₀ = 1/8`
(`detectionProbability_revState_of_le`, `Core.norm_revState`). -/
def Quoted_rem_sq_sphere_orbit : Prop :=
  ∀ x : Space 4 2, ‖x‖ = 1 →
    detectionProbability Pi10 x ≤ 1 / 8 ∧
      (detectionProbability Pi10 x = 1 / 8 ↔ ∃ V ∈ tenFormSymmetries, V xStar = x)

/-- The proved half of `Quoted_rem_sq_sphere_orbit`: every point of the orbit of `x⋆` under the
symmetries of the ten forms is a unit vector with `r₁₀ = 1/8`. -/
theorem quoted_rem_sq_sphere_orbit_converse {V : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2}
    (hV : V ∈ tenFormSymmetries) :
    ‖V xStar‖ = 1 ∧ detectionProbability Pi10 (V xStar) = 1 / 8 := by
  refine ⟨?_, by rw [detectionProbability_Pi10_map hV]; exact detectionProbability_Pi10_xStar⟩
  rw [LinearIsometryEquiv.norm_map, xStar, EuclideanSpace.norm_eq]
  simp [ofBlocks, Fintype.sum_prod_type, Fin.sum_univ_succ]
  norm_num

/-! ## Elementary facts -/

/-- The squared Frobenius norm of a `2 × 2` matrix, entry by entry. -/
theorem frob_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    frob M = ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2 := by
  simp [frob, Fin.sum_univ_two]
  ring

/-- `‖x‖² = |A|² + |B|² + |C|² + |D|²` on `H_{4,2}`. -/
theorem norm_sq_eq_frob_blocks (c : Space 4 2) :
    ‖c‖ ^ 2 = frob (block c 0) + frob (block c 1) + frob (block c 2) + frob (block c 3) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [frob, block, Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

/-- `⟪x⋆, c⟫ = tr A / √2`. -/
theorem inner_xStar (c : Space 4 2) :
    ⟪xStar, c⟫_ℂ = ((Real.sqrt 2 : ℂ)⁻¹) * (block c 0 0 0 + block c 0 1 1) := by
  simp [xStar, ofBlocks, block, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

/-- For `2 × 2` complex matrices with `det A = det C`, `|tr A|² ≤ |A|² + |C|²`. This combines
`|tr A|² ≤ |A|² + 2|det A|` (from `|a + d| ≤ |a| + |d|` and `|ad| ≤ |det A| + |bc|`) with
`2|det C| ≤ |C|²`. -/
theorem normSq_trace_le_of_det_eq (A C : Matrix (Fin 2) (Fin 2) ℂ) (h : A.det = C.det) :
    ‖A 0 0 + A 1 1‖ ^ 2 ≤ frob A + frob C := by
  rw [frob_fin_two, frob_fin_two]
  have h1 : ‖A 0 0 + A 1 1‖ ≤ ‖A 0 0‖ + ‖A 1 1‖ := norm_add_le _ _
  have h2 : ‖A 0 0‖ * ‖A 1 1‖ ≤ ‖A.det‖ + ‖A 0 1‖ * ‖A 1 0‖ := by
    rw [Matrix.det_fin_two, ← norm_mul, ← norm_mul]
    linarith [norm_sub_norm_le (A 0 0 * A 1 1) (A 0 1 * A 1 0)]
  have h3 : ‖C.det‖ ≤ ‖C 0 0‖ * ‖C 1 1‖ + ‖C 0 1‖ * ‖C 1 0‖ := by
    rw [Matrix.det_fin_two, ← norm_mul, ← norm_mul]
    exact norm_sub_le _ _
  rw [h] at h2
  have h1' : ‖A 0 0 + A 1 1‖ ^ 2 ≤ (‖A 0 0‖ + ‖A 1 1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖A 0 1‖ - ‖A 1 0‖), sq_nonneg (‖C 0 0‖ - ‖C 1 1‖),
    sq_nonneg (‖C 0 1‖ - ‖C 1 0‖)]

/-- `|M|² = 0` iff `M = 0`. -/
theorem frob_eq_zero_iff (M : Matrix (Fin 2) (Fin 2) ℂ) : frob M = 0 ↔ M = 0 := by
  rw [frob_fin_two]
  constructor
  · intro h
    have hn := fun i j => sq_nonneg ‖M i j‖
    have h00 : ‖M 0 0‖ ^ 2 = 0 := by nlinarith [hn 0 0, hn 0 1, hn 1 0, hn 1 1]
    have h01 : ‖M 0 1‖ ^ 2 = 0 := by nlinarith [hn 0 0, hn 0 1, hn 1 0, hn 1 1]
    have h10 : ‖M 1 0‖ ^ 2 = 0 := by nlinarith [hn 0 0, hn 0 1, hn 1 0, hn 1 1]
    have h11 : ‖M 1 1‖ ^ 2 = 0 := by nlinarith [hn 0 0, hn 0 1, hn 1 0, hn 1 1]
    simp only [pow_eq_zero_iff (two_ne_zero), norm_eq_zero] at h00 h01 h10 h11
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · rintro rfl
    simp

/-- `|M|² ≥ 0`. -/
theorem frob_nonneg' (M : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ frob M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `‖t‖² = ∑ tᵢ²` on `ℝ⁷`. -/
theorem norm_sq_fin_seven (t : EuclideanSpace ℝ (Fin 7)) :
    ‖t‖ ^ 2 = t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2 + t 4 ^ 2 + t 5 ^ 2 + t 6 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ, sq_abs]
  ring

/-- If `|w| = |z|` and `Re(wz) = |w||z|`, then `w = z̄`. -/
theorem eq_conj_of_re_mul_eq {w z : ℂ} (hn : ‖w‖ = ‖z‖) (hre : (w * z).re = ‖w‖ * ‖z‖) :
    w = conj z := by
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hn, Complex.mul_re] at hre
  rw [hn] at hw
  have hsq : (w.re - z.re) ^ 2 + (w.im + z.im) ^ 2 = 0 := by nlinarith
  apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (w.re - z.re), sq_nonneg (w.im + z.im)]

/-- If `Re z = |z|`, then `z` is the real number `|z|`. -/
theorem eq_norm_of_re_eq {z : ℂ} (h : z.re = ‖z‖) : z = (‖z‖ : ℂ) := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have him : z.im ^ 2 = 0 := by rw [h] at hz; linarith
  apply Complex.ext
  · simp [h]
  · simpa using him

/-- Entry form of the equality case: for complex `a, b, c, d, p, q, r, s` with
`ad − bc = ps − qr`, `a + d = 1` and `∑ |·|² = 1`, equality `|a + d|² = ∑ |·|²` forces `a`, `d`
real, `c = b̄`, `p = s̄` and `r = −q̄`. -/
theorem entries_of_trace_eq_one (a b c d p q r s : ℂ) (hdet : a * d - b * c = p * s - q * r)
    (htr : a + d = 1)
    (hn : ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + (‖p‖ ^ 2 + ‖q‖ ^ 2 + ‖r‖ ^ 2 + ‖s‖ ^ 2) = 1) :
    a.im = 0 ∧ d.im = 0 ∧ a.re + d.re = 1 ∧ c = conj b ∧ p = conj s ∧ r = conj (-q) := by
  -- the chain of inequalities of `normSq_trace_le_of_det_eq`, all equalities here
  have h1 : ‖a + d‖ ≤ ‖a‖ + ‖d‖ := norm_add_le _ _
  have h2 : ‖a‖ * ‖d‖ ≤ ‖a * d - b * c‖ + ‖b‖ * ‖c‖ := by
    rw [← norm_mul, ← norm_mul]
    linarith [norm_sub_norm_le (a * d) (b * c)]
  have h3 : ‖p * s - q * r‖ ≤ ‖p‖ * ‖s‖ + ‖q‖ * ‖r‖ := by
    rw [← norm_mul, ← norm_mul]
    exact norm_sub_le _ _
  have h1' : ‖a + d‖ ^ 2 ≤ (‖a‖ + ‖d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [htr, norm_one, one_pow] at h1'
  rw [hdet] at h2
  have x4 := sq_nonneg (‖b‖ - ‖c‖)
  have x5 := sq_nonneg (‖p‖ - ‖s‖)
  have x6 := sq_nonneg (‖q‖ - ‖r‖)
  have e1 : (‖a‖ + ‖d‖) ^ 2 = ‖a‖ ^ 2 + ‖d‖ ^ 2 + 2 * (‖a‖ * ‖d‖) := by ring
  have e4 : (‖b‖ - ‖c‖) ^ 2 = ‖b‖ ^ 2 + ‖c‖ ^ 2 - 2 * (‖b‖ * ‖c‖) := by ring
  have e5 : (‖p‖ - ‖s‖) ^ 2 = ‖p‖ ^ 2 + ‖s‖ ^ 2 - 2 * (‖p‖ * ‖s‖) := by ring
  have e6 : (‖q‖ - ‖r‖) ^ 2 = ‖q‖ ^ 2 + ‖r‖ ^ 2 - 2 * (‖q‖ * ‖r‖) := by ring
  have hX1 : (‖a‖ + ‖d‖) ^ 2 = 1 := by linarith
  have hX2 : ‖a‖ * ‖d‖ = ‖p * s - q * r‖ + ‖b‖ * ‖c‖ := by linarith
  have hX3 : ‖p * s - q * r‖ = ‖p‖ * ‖s‖ + ‖q‖ * ‖r‖ := by linarith
  have hsq : ∀ x y : ℝ, (x - y) ^ 2 = 0 → x = y := fun x y h => by
    have := pow_eq_zero_iff (two_ne_zero) |>.mp h; linarith
  have hbc : ‖b‖ = ‖c‖ := hsq _ _ (by linarith)
  have hps : ‖p‖ = ‖s‖ := hsq _ _ (by linarith)
  have hqr : ‖q‖ = ‖r‖ := hsq _ _ (by linarith)
  have had : ‖a‖ + ‖d‖ = 1 := by
    nlinarith [norm_nonneg a, norm_nonneg d]
  -- `a` and `d` are nonnegative reals
  have hre : a.re + d.re = 1 := by simpa using congrArg Complex.re htr
  have ha := Complex.re_le_norm a
  have hd := Complex.re_le_norm d
  have hra : a.re = ‖a‖ := by linarith
  have hrd : d.re = ‖d‖ := by linarith
  have ea := eq_norm_of_re_eq hra
  have ed := eq_norm_of_re_eq hrd
  -- `bc` is the nonnegative real `|b|²`, so `c = b̄`
  have hσ : 0 ≤ ‖a‖ * ‖d‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have had' : a * d = ((‖a‖ * ‖d‖ : ℝ) : ℂ) := by
    conv_lhs => rw [ea, ed]
    push_cast; ring
  have hdetA : ‖((‖a‖ * ‖d‖ : ℝ) : ℂ) - b * c‖ = ‖a‖ * ‖d‖ - ‖b * c‖ := by
    rw [← had', hdet, norm_mul]; linarith
  have hz : (b * c).re = ‖b * c‖ := by
    have hzn : ‖b * c‖ ^ 2 = (b * c).re ^ 2 + (b * c).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsq' : ‖((‖a‖ * ‖d‖ : ℝ) : ℂ) - b * c‖ ^ 2 =
        (‖a‖ * ‖d‖ - (b * c).re) ^ 2 + (b * c).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hdetA] at hsq'
    by_cases h0 : ‖a‖ * ‖d‖ = 0
    · rw [h0] at hdetA
      simp only [Complex.ofReal_zero, zero_sub, norm_neg] at hdetA
      have h00 : ‖b * c‖ = 0 := by linarith [norm_nonneg (b * c)]
      rw [h00]
      rw [norm_eq_zero] at h00
      simp [h00]
    · have hpos : 0 < ‖a‖ * ‖d‖ := lt_of_le_of_ne hσ (Ne.symm h0)
      have key : 2 * (‖a‖ * ‖d‖) * (‖b * c‖ - (b * c).re) = 0 := by
        linear_combination hzn - hsq'
      have := (mul_eq_zero.mp key).resolve_left (by positivity)
      exact (sub_eq_zero.mp this).symm
  have hcb : c = conj b :=
    eq_conj_of_re_mul_eq hbc.symm (by rw [mul_comm, hz, norm_mul, hbc])
  -- `det C = det A = |a||d| − |b|²` is a nonnegative real; the equality cases give
  -- `p = s̄`, `r = −q̄`
  have hzR := eq_norm_of_re_eq hz
  have hR : p * s - q * r = ((‖a‖ * ‖d‖ - ‖b * c‖ : ℝ) : ℂ) := by
    rw [← hdet, had']
    conv_lhs => rw [hzR]
    push_cast; ring
  have hRnn : 0 ≤ ‖a‖ * ‖d‖ - ‖b * c‖ := by
    have := norm_nonneg (((‖a‖ * ‖d‖ : ℝ) : ℂ) - b * c); linarith
  have hRn : ‖p * s - q * r‖ = ‖a‖ * ‖d‖ - ‖b * c‖ := by
    rw [hR, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hRnn]
  have hsum : (p * s).re + (r * -q).re = ‖a‖ * ‖d‖ - ‖b * c‖ := by
    have := congrArg Complex.re hR
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    rw [mul_neg, Complex.neg_re, mul_comm r q]
    linarith
  have hps' := Complex.re_le_norm (p * s)
  have hrq' := Complex.re_le_norm (r * -q)
  rw [norm_mul] at hps' hrq'
  rw [norm_neg] at hrq'
  have hpsre : (p * s).re = ‖p‖ * ‖s‖ := by linarith
  have hrqre : (r * -q).re = ‖r‖ * ‖-q‖ := by rw [norm_neg]; linarith
  refine ⟨?_, ?_, hre, hcb, eq_conj_of_re_mul_eq hps hpsre,
    eq_conj_of_re_mul_eq (by rw [norm_neg, hqr]) hrqre⟩
  · simpa using congrArg Complex.im ea
  · simpa using congrArg Complex.im ed

/-- The equality case of `normSq_trace_le_of_det_eq`, after a phase: if `det A = det C`,
`tr A = 1` and `|A|² + |C|² = 1`, then `A` and `C` are the blocks of `sixSpherePoint t` for a unit
`t ∈ ℝ⁷`. -/
theorem exists_blocks_of_trace_eq_one (A C : Matrix (Fin 2) (Fin 2) ℂ) (hdet : A.det = C.det)
    (htr : A 0 0 + A 1 1 = 1) (hn : frob A + frob C = 1) :
    ∃ t : EuclideanSpace ℝ (Fin 7), ‖t‖ = 1 ∧
      A = !![(1 - (t 0 : ℂ)) / 2, (-(t 2 : ℂ) + Complex.I * t 1) / 2;
          (-(t 2 : ℂ) - Complex.I * t 1) / 2, (1 + (t 0 : ℂ)) / 2] ∧
      C = !![((t 3 : ℂ) - Complex.I * t 4) / 2, -((t 5 : ℂ) + Complex.I * t 6) / 2;
          ((t 5 : ℂ) - Complex.I * t 6) / 2, ((t 3 : ℂ) + Complex.I * t 4) / 2] := by
  have hdA : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have hdC : C.det = C 0 0 * C 1 1 - C 0 1 * C 1 0 := Matrix.det_fin_two C
  rw [frob_fin_two, frob_fin_two] at hn
  obtain ⟨hai, hdi, hre, hcb, hpsc, hrqc⟩ := entries_of_trace_eq_one (A 0 0) (A 0 1) (A 1 0)
    (A 1 1) (C 0 0) (C 0 1) (C 1 0) (C 1 1) (by rw [← hdA, ← hdC, hdet]) htr (by linarith)
  have nsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  -- the coordinates `t`
  refine ⟨WithLp.toLp 2 ![1 - 2 * (A 0 0).re, 2 * (A 0 1).im, -2 * (A 0 1).re, 2 * (C 1 1).re,
    2 * (C 1 1).im, -2 * (C 0 1).re, -2 * (C 0 1).im], ?_, ?_, ?_⟩
  · rw [nsq (A 0 0), nsq (A 0 1), nsq (A 1 0), nsq (A 1 1), nsq (C 0 0), nsq (C 0 1),
      nsq (C 1 0), nsq (C 1 1), hcb, hpsc, hrqc, hai, hdi] at hn
    simp only [Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, neg_neg] at hn
    have hd : (A 1 1).re = 1 - (A 0 0).re := by linarith
    rw [hd] at hn
    have h7 := norm_sq_fin_seven (WithLp.toLp 2 ![1 - 2 * (A 0 0).re, 2 * (A 0 1).im,
      -2 * (A 0 1).re, 2 * (C 1 1).re, 2 * (C 1 1).im, -2 * (C 0 1).re, -2 * (C 0 1).im] :
        EuclideanSpace ℝ (Fin 7))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h7
    have h1 : ‖(WithLp.toLp 2 ![1 - 2 * (A 0 0).re, 2 * (A 0 1).im, -2 * (A 0 1).re,
        2 * (C 1 1).re, 2 * (C 1 1).im, -2 * (C 0 1).re, -2 * (C 0 1).im] :
          EuclideanSpace ℝ (Fin 7))‖ ^ 2 = 1 := by
      rw [h7]; linear_combination 2 * hn
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1 - 2 * (A 0 0).re, 2 * (A 0 1).im,
      -2 * (A 0 1).re, 2 * (C 1 1).re, 2 * (C 1 1).im, -2 * (C 0 1).re, -2 * (C 0 1).im] :
        EuclideanSpace ℝ (Fin 7))]
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [hcb, hai, hdi] <;>
      linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [hpsc, hrqc] <;>
      linarith

/-! ## The six-sphere of imaginary unit octonions -/

/-- The imaginary quaternion part `w_a = [[i t₀, t₁ + i t₂], [−t₁ + i t₂, −i t₀]]` of the
imaginary octonion with coordinates `t`. -/
def imagOctA (t : EuclideanSpace ℝ (Fin 7)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * t 0, t 1 + Complex.I * t 2; -t 1 + Complex.I * t 2, -(Complex.I * t 0)]

/-- The real quaternion part `w_b = [[t₃ + i t₄, t₅ + i t₆], [−t₅ + i t₆, t₃ − i t₄]]`. -/
def imagOctB (t : EuclideanSpace ℝ (Fin 7)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![t 3 + Complex.I * t 4, t 5 + Complex.I * t 6; -t 5 + Complex.I * t 6, t 3 - Complex.I * t 4]

/-- The point `½(1 + i w, 0)` of `𝕆_ℂ ⊕ 𝕆_ℂ`, written in `H_{4,2}`:
`(A, B, C, D) = (½(I + i w_a), 0, ½ adj w_b, 0)`. -/
def sixSpherePoint (t : EuclideanSpace ℝ (Fin 7)) : Space 4 2 :=
  ofBlocks ![(1 / 2 : ℂ) • (1 + Complex.I • imagOctA t), 0, (1 / 2 : ℂ) • (imagOctB t).adjugate, 0]

/-- The four blocks of `sixSpherePoint t`. -/
theorem sixSpherePoint_blocks (t : EuclideanSpace ℝ (Fin 7)) :
    block (sixSpherePoint t) 0 =
        !![(1 - (t 0 : ℂ)) / 2, (-(t 2 : ℂ) + Complex.I * t 1) / 2;
          (-(t 2 : ℂ) - Complex.I * t 1) / 2, (1 + (t 0 : ℂ)) / 2] ∧
      block (sixSpherePoint t) 1 = 0 ∧
      block (sixSpherePoint t) 2 =
        !![((t 3 : ℂ) - Complex.I * t 4) / 2, -((t 5 : ℂ) + Complex.I * t 6) / 2;
          ((t 5 : ℂ) - Complex.I * t 6) / 2, ((t 3 : ℂ) + Complex.I * t 4) / 2] ∧
      block (sixSpherePoint t) 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sixSpherePoint, block, ofBlocks, imagOctA, imagOctB, Matrix.adjugate_fin_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- `ν(w) = det w_a + det w_b = ‖t‖²`: the imaginary octonion `w` has norm one exactly when `t`
is a unit vector. -/
theorem octCNorm_imagOct (t : EuclideanSpace ℝ (Fin 7)) :
    octCNorm (imagOctA t, imagOctB t) = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
  rw [norm_sq_fin_seven]
  simp only [octCNorm, imagOctA, imagOctB, Matrix.det_fin_two_of]
  push_cast
  linear_combination (-((t 0 : ℂ) ^ 2 + (t 2 : ℂ) ^ 2 + (t 4 : ℂ) ^ 2 + (t 6 : ℂ) ^ 2)) *
    Complex.I_sq

/-- In the octonionic coordinates, `sixSpherePoint t` is `u = ½(1 + i w)`, `v = 0`, with
`w = (w_a, w_b)`. -/
theorem spinorU_sixSpherePoint (t : EuclideanSpace ℝ (Fin 7)) :
    spinorU (sixSpherePoint t) =
        (1 / 2 : ℂ) • (((1 : Matrix (Fin 2) (Fin 2) ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ)) +
          Complex.I • (imagOctA t, imagOctB t)) ∧
      spinorV (sixSpherePoint t) = 0 := by
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [spinorU, spinorV, sixSpherePoint, block, ofBlocks, imagOctA, imagOctB,
      Matrix.adjugate_fin_two] <;> ring

/-! ## Coherent states of `Π₁₀` -/

/-- `Π₁₀` annihilates `c^{⊗2}` exactly when the ten forms `P`, `R`, `ρ₁`, `ρ₂` vanish at `c`. -/
theorem pi10_tpow_eq_zero_iff (c : Space 4 2) :
    Pi10 (tpow 2 c) = 0 ↔ pForm c = 0 ∧ rForm c = 0 ∧ rho1 c = 0 ∧ rho2 c = 0 := by
  -- `r₁₀(c) = ‖Π₁₀ c^{⊗2}‖²` and `r₁₀ = (|P|² + |R|² + |ρ₁|² + |ρ₂|²)/2`
  have hnorm : detectionProbability Pi10 c = ‖Pi10 (tpow 2 c)‖ ^ 2 := by
    have hidem : Pi10 (Pi10 (tpow 2 c)) = Pi10 (tpow 2 c) :=
      (formSpan forms10).starProjection_eq_self_iff.mpr
        ((formSpan forms10).starProjection_apply_mem _)
    have hin : ⟪tpow 2 c, Pi10 (tpow 2 c)⟫_ℂ = ⟪Pi10 (tpow 2 c), Pi10 (tpow 2 c)⟫_ℂ := by
      conv_lhs => rw [← hidem]
      exact ((formSpan forms10).inner_starProjection_left_eq_right _ _).symm
    rw [detectionProbability, hin, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hfrob : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, frob M = 0 ↔ M = 0 := by
    intro M
    rw [frob_fin_two]
    constructor
    · intro h
      have hn := fun i j => sq_nonneg ‖M i j‖
      have h00 : ‖M 0 0‖ ^ 2 = 0 := by nlinarith [hn 0 0, hn 0 1, hn 1 0, hn 1 1]
      have h01 : ‖M 0 1‖ ^ 2 = 0 := by nlinarith [hn 0 0, hn 0 1, hn 1 0, hn 1 1]
      have h10 : ‖M 1 0‖ ^ 2 = 0 := by nlinarith [hn 0 0, hn 0 1, hn 1 0, hn 1 1]
      have h11 : ‖M 1 1‖ ^ 2 = 0 := by nlinarith [hn 0 0, hn 0 1, hn 1 0, hn 1 1]
      simp only [pow_eq_zero_iff (two_ne_zero), norm_eq_zero] at h00 h01 h10 h11
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    · rintro rfl
      simp
  have hP := frob_nonneg' (pForm c)
  have hR := frob_nonneg' (rForm c)
  constructor
  · intro h
    have h' := detectionProbability_Pi10 c
    rw [hnorm, h, norm_zero] at h'
    have q1 := sq_nonneg ‖rho1 c‖
    have q2 := sq_nonneg ‖rho2 c‖
    have e1 : frob (pForm c) = 0 := by nlinarith
    have e2 : frob (rForm c) = 0 := by nlinarith
    have e3 : ‖rho1 c‖ ^ 2 = 0 := by nlinarith
    have e4 : ‖rho2 c‖ ^ 2 = 0 := by nlinarith
    simp only [pow_eq_zero_iff (two_ne_zero), norm_eq_zero] at e3 e4
    exact ⟨(hfrob _).1 e1, (hfrob _).1 e2, e3, e4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have h' := detectionProbability_Pi10 c
    rw [hnorm, h1, h2, h3, h4, (hfrob 0).2 rfl] at h'
    simpa using h'

/-- For every coherent state `c` of `Π₁₀` (a unit vector
annihilated by `Π₁₀`), `|⟪x⋆, c⟫|² ≤ 1/2`. -/
theorem normSq_inner_xStar_le (c : Space 4 2) (hc : ‖c‖ = 1) (h0 : Pi10 (tpow 2 c) = 0) :
    ‖⟪xStar, c⟫_ℂ‖ ^ 2 ≤ 1 / 2 := by
  have hρ := ((pi10_tpow_eq_zero_iff c).1 h0).2.2.1
  have hdet : (block c 0).det = (block c 2).det := sub_eq_zero.mp hρ
  have hle := normSq_trace_le_of_det_eq _ _ hdet
  have hn := norm_sq_eq_frob_blocks c
  rw [hc] at hn
  have hB : 0 ≤ frob (block c 1) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 ≤ frob (block c 3) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [inner_xStar, norm_mul, mul_pow, hs]
  nlinarith

/-- Each `ζ · ½(1 + i w, 0)` with `|ζ| = 1` and `w` imaginary of norm one is a coherent state of
`Π₁₀` at which `|⟪x⋆, c⟫|² = 1/2`. -/
theorem isCoherent10_smul_sixSpherePoint (ζ : ℂ) (hζ : ‖ζ‖ = 1) (t : EuclideanSpace ℝ (Fin 7))
    (ht : ‖t‖ = 1) :
    ‖ζ • sixSpherePoint t‖ = 1 ∧ Pi10 (tpow 2 (ζ • sixSpherePoint t)) = 0 ∧
      ‖⟪xStar, ζ • sixSpherePoint t⟫_ℂ‖ ^ 2 = 1 / 2 := by
  have ht2 := norm_sq_fin_seven t
  rw [ht, one_pow] at ht2
  refine ⟨?_, ?_, ?_⟩
  · -- `‖½(1 + i w, 0)‖² = (2 + 2ν(w))/4 = 1`
    have hp : ‖sixSpherePoint t‖ ^ 2 = 1 := by
      rw [norm_sq_eq_frob_blocks]
      simp only [frob_fin_two, sixSpherePoint_blocks]
      simp only [Complex.sq_norm, Complex.normSq_apply]
      simp
      linear_combination (-(1 / 2) : ℝ) * ht2
    rw [norm_smul, hζ, one_mul]
    nlinarith [norm_nonneg (sixSpherePoint t)]
  · -- the ten forms vanish: `B = D = 0`, and `det A = (1 − t₀² − t₁² − t₂²)/4`,
    -- `det C = (t₃² + ⋯ + t₆²)/4`, equal as `‖t‖ = 1`
    rw [tpow_smul, map_smul, (pi10_tpow_eq_zero_iff _).mpr, smul_zero]
    have hc : ((t 0 : ℂ) ^ 2 + (t 1 : ℂ) ^ 2 + (t 2 : ℂ) ^ 2 + (t 3 : ℂ) ^ 2 + (t 4 : ℂ) ^ 2 +
        (t 5 : ℂ) ^ 2 + (t 6 : ℂ) ^ 2) = 1 := by exact_mod_cast ht2.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [pForm, sixSpherePoint_blocks]
    · simp [rForm, sixSpherePoint_blocks]
    · simp only [rho1, sixSpherePoint_blocks, Matrix.det_fin_two_of]
      linear_combination (-(1 : ℂ) / 4) * hc +
        ((t 1 : ℂ) ^ 2 / 4) * Complex.I_sq + ((t 4 : ℂ) ^ 2 / 4) * Complex.I_sq +
        ((t 6 : ℂ) ^ 2 / 4) * Complex.I_sq
    · simp [rho2, sixSpherePoint_blocks]
  · have hs : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = 1 / 2 := by
      rw [norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by norm_num)]
      norm_num
    have htr : block (ζ • sixSpherePoint t) 0 0 0 + block (ζ • sixSpherePoint t) 0 1 1 = ζ := by
      simp [block, ofBlocks, sixSpherePoint, imagOctA]
      ring_nf
    rw [inner_xStar, htr, norm_mul, mul_pow, hs, hζ]
    norm_num

/-- Equality case. For a coherent state `c` of `Π₁₀`,
`|⟪x⋆, c⟫|² = 1/2` if and only if, after a phase `ζ`, `c = ½(1 + i w, 0)` with `w` an imaginary
real octonion of norm one, here `w` with coordinates `t ∈ ℝ⁷`, `‖t‖ = 1`. -/
theorem normSq_inner_xStar_eq_iff (c : Space 4 2) (hc : ‖c‖ = 1) (h0 : Pi10 (tpow 2 c) = 0) :
    ‖⟪xStar, c⟫_ℂ‖ ^ 2 = 1 / 2 ↔
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ t : EuclideanSpace ℝ (Fin 7), ‖t‖ = 1 ∧ c = ζ • sixSpherePoint t := by
  constructor
  · intro h
    set A := block c 0
    set C := block c 2
    have hdet : A.det = C.det := sub_eq_zero.mp ((pi10_tpow_eq_zero_iff c).1 h0).2.2.1
    have hs : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = 1 / 2 := by
      rw [norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by norm_num)]
      norm_num
    rw [inner_xStar, norm_mul, mul_pow, hs] at h
    have htr : ‖A 0 0 + A 1 1‖ ^ 2 = 1 := by linarith
    -- every inequality of `normSq_inner_xStar_le` is an equality
    have hle := normSq_trace_le_of_det_eq A C hdet
    have hn := norm_sq_eq_frob_blocks c
    rw [hc] at hn
    have hB := frob_nonneg' (block c 1)
    have hD := frob_nonneg' (block c 3)
    have hAC : frob A + frob C = 1 := by linarith
    have hB0 : block c 1 = 0 := (frob_eq_zero_iff _).1 (by linarith)
    have hD0 : block c 3 = 0 := (frob_eq_zero_iff _).1 (by linarith)
    -- remove the phase `ζ = tr A`
    set ζ := A 0 0 + A 1 1
    have hζ : ‖ζ‖ = 1 := by nlinarith [norm_nonneg ζ]
    have hζζ : ζ * conj ζ = 1 := by
      rw [Complex.mul_conj', hζ]; norm_num
    have hdet' : (conj ζ • A).det = (conj ζ • C).det := by
      rw [Matrix.det_smul, Matrix.det_smul, hdet]
    have htr' : (conj ζ • A) 0 0 + (conj ζ • A) 1 1 = 1 := by
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [← mul_add, mul_comm]
      exact hζζ
    have hn' : frob (conj ζ • A) + frob (conj ζ • C) = 1 := by
      rw [frob_smul, frob_smul, Complex.norm_conj, hζ]; linarith
    obtain ⟨t, ht, hA, hC⟩ := exists_blocks_of_trace_eq_one _ _ hdet' htr' hn'
    refine ⟨ζ, hζ, t, ht, ?_⟩
    have hback : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M = ζ • (conj ζ • M) := fun M => by
      rw [smul_smul, hζζ, one_smul]
    have key : ∀ l, block c l = ζ • block (sixSpherePoint t) l := by
      obtain ⟨b0, b1, b2, b3⟩ := sixSpherePoint_blocks t
      intro l
      fin_cases l
      · show A = ζ • block (sixSpherePoint t) 0
        rw [b0, ← hA]; exact hback A
      · simp [hB0, b1]
      · show C = ζ • block (sixSpherePoint t) 2
        rw [b2, ← hC]; exact hback C
      · simp [hD0, b3]
    ext ⟨l, i, j⟩
    have := congrFun (congrFun (key l) i) j
    simpa [block] using this
  · rintro ⟨ζ, hζ, t, ht, rfl⟩
    exact (isCoherent10_smul_sixSpherePoint ζ hζ t ht).2.2

/-- The rays of the points `½(1 + i w, 0)` determine `w`: if `ζ · sixSpherePoint t` and
`ζ' · sixSpherePoint t'` agree for phases `ζ`, `ζ'`, then `t = t'` (and `ζ = ζ'`). -/
theorem sixSpherePoint_ray_injective {ζ ζ' : ℂ} (hζ : ‖ζ‖ = 1)
    {t t' : EuclideanSpace ℝ (Fin 7)} (h : ζ • sixSpherePoint t = ζ' • sixSpherePoint t') :
    ζ = ζ' ∧ t = t' := by
  have hb : ∀ (s : EuclideanSpace ℝ (Fin 7)) (l : Fin 4) (i j : Fin 2),
      sixSpherePoint s (l, i, j) = block (sixSpherePoint s) l i j := fun _ _ _ _ => rfl
  have e : ∀ l i j, ζ * block (sixSpherePoint t) l i j = ζ' * block (sixSpherePoint t') l i j :=
    fun l i j => by simpa [hb] using congrArg (fun x : Space 4 2 => x (l, i, j)) h
  obtain ⟨A, -, C, -⟩ := sixSpherePoint_blocks t
  obtain ⟨A', -, C', -⟩ := sixSpherePoint_blocks t'
  have e00 := e 0 0 0
  have e01 := e 0 0 1
  have e11 := e 0 1 1
  have c00 := e 2 0 0
  have c01 := e 2 0 1
  rw [A, A'] at e00 e01 e11
  rw [C, C'] at c00 c01
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at e00 e01 e11 c00 c01
  -- the trace of `A` is `1`, so the phases agree
  have hζζ : ζ = ζ' := by linear_combination e00 + e11
  subst hζζ
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have f00 := mul_left_cancel₀ hζ0 e00
  have f01 := mul_left_cancel₀ hζ0 e01
  have g00 := mul_left_cancel₀ hζ0 c00
  have g01 := mul_left_cancel₀ hζ0 c01
  refine ⟨rfl, ?_⟩
  have r := fun {a b : ℂ} (hab : a = b) => congrArg Complex.re hab
  have m := fun {a b : ℂ} (hab : a = b) => congrArg Complex.im hab
  have h0 := r f00
  have h1 := m f01
  have h2 := r f01
  have h3 := r g00
  have h4 := m g00
  have h5 := r g01
  have h6 := m g01
  simp at h0 h1 h2 h3 h4 h5 h6
  ext i
  fin_cases i <;> simp <;> linarith

/-- `t ↦ sixSpherePoint t` is affine with `‖sixSpherePoint t − sixSpherePoint t'‖² = ‖t − t'‖²/2`,
so the unit vectors `t` give a round six-sphere. -/
theorem norm_sq_sixSpherePoint_sub (t t' : EuclideanSpace ℝ (Fin 7)) :
    ‖sixSpherePoint t - sixSpherePoint t'‖ ^ 2 = ‖t - t'‖ ^ 2 / 2 := by
  rw [norm_sq_eq_frob_blocks, norm_sq_fin_seven]
  simp [frob_fin_two, block, ofBlocks, sixSpherePoint, imagOctA, imagOctB,
    Matrix.adjugate_fin_two, Complex.sq_norm, Complex.normSq_apply]
  ring

end QuantumLoops.Square
