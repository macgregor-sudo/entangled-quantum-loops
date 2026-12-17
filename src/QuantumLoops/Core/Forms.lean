/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Core.Copies
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Forms and vectors of `Symᵏ H`

A homogeneous polynomial `f` of degree `k` on `H` is given by a unique vector `v ∈ Symᵏ H` through
`f(x) = ⟪v, x^{⊗k}⟫` (the representing vectors in Section 2 of the paper). This file
formalizes quadratic forms through the predicate
`Represents` of the statement file, and the detection probability of the projector `formProj F`
onto the span of the vectors representing a family of quadratic forms that are orthogonal.

## Main results

* `eq_zero_of_inner_tpow`: a vector of `Symᵏ H` pairing to zero with every `x^{⊗k}` is zero.
* `represents_unique`, `represents_of_coeff`, `exists_represents`: the quadratic dictionary.
* `formSpan_eq_span`, `formSpan_le_symSub`, `finrank_formSpan`.
* `detectionProbability_formProj`, `detectionProbability_formProj_const`: for representing vectors
  that are pairwise orthogonal with squared norms `cᵢ`, the detection probability of `formProj F` at
  `x` is `∑ᵢ |Fᵢ(x)|²/cᵢ`. This gives `r(x) = (2/5)‖q(x)‖²` (`c = 5/2`) and the `Π₁₀` formula of
  `eq:square:r10` (`c = 2`) once the Gram matrices are computed.
* `inner_tpow_apply_eq_of_detection`: the detection probabilities of a
  self-adjoint operator on all pure powers determine its mixed pairings `⟪x^{⊗k}, E y^{⊗k}⟫`.
* `eq_of_inner_tpow_apply`, `eq_of_detectionProbability_eq`: an operator supported on `Symᵏ H` (such
  as a test) is determined by its pairings, or its detection probabilities, on pure powers.

## Proof

Since `Symᵏ H` is by definition the span of the tensor powers, a vector of `Symᵏ H` orthogonal to
every `x^{⊗k}` is orthogonal to itself; no polynomial identity theorem is needed. The projector onto
the span of orthogonal vectors is written out explicitly. The polarization formula expands
`(x + t y)^{⊗k}` over subsets of the copies and averages over the `(2k+1)`-th roots of unity
to extract the corresponding coefficient.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate

open Challenge.EntangledLoops

namespace QuantumLoops.Core

variable {m d : ℕ}

/-! ## Vectors of `Symᵏ H` as forms -/

/-- A vector is orthogonal to `Symᵏ H` as soon as it is orthogonal to the tensor powers, which
span `Symᵏ H` by definition. -/
theorem mem_orthogonal_symSub_of_inner_tpow {k : ℕ} {v : Copies m d k}
    (h : ∀ x : Space m d, ⟪v, tpow k x⟫_ℂ = 0) : v ∈ (symSub m d k)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, rfl⟩ := hu
    exact h x
  | zero => exact inner_zero_right _
  | add u w _ _ hu hw => rw [inner_add_right, hu, hw, add_zero]
  | smul c u _ hu => rw [inner_smul_right, hu, mul_zero]

/-- A vector of `Symᵏ H` whose form `x ↦ ⟪v, x^{⊗k}⟫` vanishes identically is zero. -/
theorem eq_zero_of_inner_tpow {k : ℕ} {v : Copies m d k} (hv : v ∈ symSub m d k)
    (h : ∀ x : Space m d, ⟪v, tpow k x⟫_ℂ = 0) : v = 0 := by
  -- `v` lies in `Symᵏ H` and is orthogonal to it (`Symᵏ H` is the span of the tensor powers).
  have ho := mem_orthogonal_symSub_of_inner_tpow h
  rw [Submodule.mem_orthogonal'] at ho
  exact inner_self_eq_zero.mp (ho v hv)

/-- Two vectors of `Symᵏ H` with the same form are equal. -/
theorem eq_of_inner_tpow {k : ℕ} {v w : Copies m d k} (hv : v ∈ symSub m d k)
    (hw : w ∈ symSub m d k) (h : ∀ x : Space m d, ⟪v, tpow k x⟫_ℂ = ⟪w, tpow k x⟫_ℂ) : v = w := by
  refine sub_eq_zero.mp (eq_zero_of_inner_tpow (Submodule.sub_mem _ hv hw) fun x => ?_)
  rw [inner_sub_left, h x, sub_self]

/-- A vector orthogonal to every `x^{⊗k}` is orthogonal to `Symᵏ H`. -/
theorem mem_orthogonal_symSub_iff {k : ℕ} (v : Copies m d k) :
    v ∈ (symSub m d k)ᗮ ↔ ∀ x : Space m d, ⟪v, tpow k x⟫_ℂ = 0 := by
  refine ⟨fun h x => ?_, mem_orthogonal_symSub_of_inner_tpow⟩
  rw [Submodule.mem_orthogonal'] at h
  exact h _ (tpow_mem_symSub k x)

/-! ## Quadratic forms -/

/-- The representing vector of a quadratic form is unique. -/
theorem represents_unique {w w' : Copies m d 2} {f : Space m d → ℂ} (hw : Represents w f)
    (hw' : Represents w' f) : w = w' :=
  eq_of_inner_tpow hw.1 hw'.1 fun x => by rw [hw.2 x, hw'.2 x]

/-- The quadratic form with symmetric coefficient array `A` (`A p q = A q p`),
`f(x) = ∑_{p,q} A_{pq} x_p x_q`, is represented by the vector with coordinates `conj (A_{ι₀ ι₁})`. -/
theorem represents_of_coeff (A : Idx m d → Idx m d → ℂ) (hA : ∀ p q, A p q = A q p) :
    Represents (WithLp.toLp 2 fun ι : Fin 2 → Idx m d => star (A (ι 0) (ι 1)))
      (fun x => ∑ p, ∑ q, A p q * x p * x q) := by
  refine ⟨?_, fun x => ?_⟩
  · -- Membership in `Sym² H`: the coefficient array is invariant under swapping the two copies.
    rw [mem_symSub_iff]
    intro σ ι
    have hσ : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
      have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
      revert h01
      generalize σ 0 = a
      generalize σ 1 = b
      fin_cases a <;> fin_cases b <;> simp
    rcases hσ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [h0, h1]
    · simp [h0, h1, hA]
  · -- The pairing: `⟪w, x ⊗ x⟫ = ∑_{ι} A_{ι₀ι₁} x_{ι₀} x_{ι₁}`, a sum over pairs of indices.
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, tpow, Fin.prod_univ_two]
    rw [← (piFinTwoEquiv fun _ => Idx m d).symm.sum_comp, Fintype.sum_prod_type]
    simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      simp only [Pi.star_apply, star_star, Fin.cons_zero, Fin.cons_one]
      ring

/-- Every quadratic form `f(x) = ∑_{p,q} A_{pq} x_p x_q` (no symmetry assumed) has a representing
vector. -/
theorem exists_represents (A : Idx m d → Idx m d → ℂ) :
    ∃ w : Copies m d 2, Represents w (fun x => ∑ p, ∑ q, A p q * x p * x q) := by
  -- Symmetrize the coefficients; the form does not change.
  obtain ⟨hmem, hinner⟩ :=
    represents_of_coeff (m := m) (d := d) (fun p q => (A p q + A q p) / 2) fun p q => by ring
  refine ⟨_, hmem, fun x => ?_⟩
  rw [hinner x]
  have hswap : ∑ p, ∑ q, A q p * x p * x q = ∑ p, ∑ q, A p q * x p * x q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hsplit : ∑ p, ∑ q, (A p q + A q p) / 2 * x p * x q =
      (∑ p, ∑ q, A p q * x p * x q + ∑ p, ∑ q, A q p * x p * x q) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => by ring
  simp only
  rw [hsplit, hswap]
  ring


/-- The representing vectors of a sum and a multiple: `Represents` is conjugate-linear. -/
theorem represents_add_smul {w w' : Copies m d 2} {f f' : Space m d → ℂ} (hw : Represents w f)
    (hw' : Represents w' f') (a b : ℂ) :
    Represents (star a • w + star b • w') (fun x => a * f x + b * f' x) := by
  refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ hw.1) (Submodule.smul_mem _ _ hw'.1),
    fun x => ?_⟩
  rw [inner_add_left, inner_smul_left, inner_smul_left, hw.2 x, hw'.2 x]
  simp

/-- The span of the representing vectors lies in `Sym² H`. -/
theorem formSpan_le_symSub {ι : Type} (F : ι → Space m d → ℂ) : formSpan F ≤ symSub m d 2 := by
  rw [formSpan, Submodule.span_le]
  rintro w ⟨i, hw⟩
  exact hw.1

/-- If `wᵢ` represents `Fᵢ` for every `i`, then `formSpan F` is the span of the `wᵢ`. -/
theorem formSpan_eq_span {ι : Type} (F : ι → Space m d → ℂ) (w : ι → Copies m d 2)
    (hw : ∀ i, Represents (w i) (F i)) : formSpan F = Submodule.span ℂ (Set.range w) := by
  -- By uniqueness, the vectors representing some `Fᵢ` are exactly the `wᵢ`.
  rw [formSpan]
  congr 1
  ext v
  constructor
  · rintro ⟨i, hv⟩
    exact ⟨i, represents_unique (hw i) hv⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, hw i⟩

/-- If the representing vectors are linearly independent, `dim formSpan F = |ι|`. -/
theorem finrank_formSpan {ι : Type} [Fintype ι] (F : ι → Space m d → ℂ) (w : ι → Copies m d 2)
    (hw : ∀ i, Represents (w i) (F i)) (hli : LinearIndependent ℂ w) :
    Module.finrank ℂ (formSpan F) = Fintype.card ι := by
  rw [formSpan_eq_span F w hw, finrank_span_eq_card hli]

/-- `formProj F` is the orthogonal projector onto `formSpan F`; it fixes the representing vectors. -/
theorem formProj_apply_of_represents {ι : Type} (F : ι → Space m d → ℂ) {w : Copies m d 2} {i : ι}
    (hw : Represents w (F i)) : formProj F w = w :=
  (formSpan F).starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨i, hw⟩)

/-- For pairwise orthogonal representing vectors `wᵢ` with squared norms `cᵢ > 0`, the projector
`formProj F` is `z ↦ ∑ᵢ (⟪wᵢ, z⟫/cᵢ) wᵢ`. -/
theorem formProj_apply_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → Space m d → ℂ) (w : ι → Copies m d 2) (hw : ∀ i, Represents (w i) (F i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (horth : ∀ i j, ⟪w i, w j⟫_ℂ = if i = j then (c i : ℂ) else 0) (z : Copies m d 2) :
    formProj F z = ∑ i, (⟪w i, z⟫_ℂ / (c i : ℂ)) • w i := by
  rw [formProj]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hw i⟩)
  · -- `z` minus the proposed projection is orthogonal to every `wⱼ`, hence to their span.
    intro u hu
    rw [formSpan_eq_span F w hw] at hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j, rfl⟩ := hu
      have hcj : (c j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc j).ne'
      rw [inner_sub_left, sum_inner, Finset.sum_eq_single j]
      · simp only [inner_smul_left, horth j j, ↓reduceIte]
        rw [map_div₀, inner_conj_symm,
          Complex.conj_ofReal, div_mul_cancel₀ _ hcj, sub_self]
      · intro i _ hij
        simp only [inner_smul_left, horth i j, hij, ↓reduceIte, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    | zero => exact inner_zero_right _
    | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul a u _ hu => rw [inner_smul_right, hu, mul_zero]

/-- Detection probability of `formProj F` for pairwise orthogonal representing vectors with squared
norms `cᵢ > 0`: `⟨x⊗x, formProj F x⊗x⟩ = ∑ᵢ |Fᵢ(x)|² / cᵢ`. -/
theorem detectionProbability_formProj {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → Space m d → ℂ) (w : ι → Copies m d 2) (hw : ∀ i, Represents (w i) (F i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (horth : ∀ i j, ⟪w i, w j⟫_ℂ = if i = j then (c i : ℂ) else 0) (x : Space m d) :
    detectionProbability (formProj F) x = ∑ i, ‖F i x‖ ^ 2 / c i := by
  rw [detectionProbability, formProj_apply_eq_sum F w hw c hc horth, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- Each term is `(Fᵢ(x)/cᵢ) · conj Fᵢ(x) = |Fᵢ(x)|²/cᵢ`.
  rw [inner_smul_right, (hw i).2 x, ← inner_conj_symm, (hw i).2 x, div_mul_eq_mul_div,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re]


/-- Detection probability of `formProj F` when the representing vectors are pairwise orthogonal
with a common squared norm `c > 0`: `c⁻¹ ∑ᵢ |Fᵢ(x)|²`. For the 27 entries of `q` (`c = 5/2`) this is
`r(x) = (2/5)‖q(x)‖²`; for the ten forms of `Π₁₀` (`c = 2`) it is the formula of
`eq:square:r10`. -/
theorem detectionProbability_formProj_const {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → Space m d → ℂ) (w : ι → Copies m d 2) (hw : ∀ i, Represents (w i) (F i))
    (c : ℝ) (hc : 0 < c) (horth : ∀ i j, ⟪w i, w j⟫_ℂ = if i = j then (c : ℂ) else 0)
    (x : Space m d) :
    detectionProbability (formProj F) x = c⁻¹ * ∑ i, ‖F i x‖ ^ 2 := by
  rw [detectionProbability_formProj F w hw (fun _ => c) (fun _ => hc) horth x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [div_eq_inv_mul]

/-- The pairings of `formProj F` between two pure squares, for orthogonal representing vectors with
squared norms `cᵢ`: `⟪x⊗x, formProj F (y⊗y)⟫ = ∑ᵢ conj(Fᵢ(x)) Fᵢ(y) / cᵢ`. -/
theorem inner_tpow_formProj_tpow {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → Space m d → ℂ) (w : ι → Copies m d 2) (hw : ∀ i, Represents (w i) (F i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (horth : ∀ i j, ⟪w i, w j⟫_ℂ = if i = j then (c i : ℂ) else 0) (x y : Space m d) :
    ⟪tpow 2 x, formProj F (tpow 2 y)⟫_ℂ = ∑ i, star (F i x) * F i y / (c i : ℂ) := by
  rw [formProj_apply_eq_sum F w hw c hc horth, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, (hw i).2 y, ← inner_conj_symm, (hw i).2 x, ← Complex.star_def]
  ring

/-! ## Operators determined by pure powers -/

/-- The mixed tensor with factor `y` in the copies of `S` and `x` in the others:
`ι ↦ ∏_{i ∈ S} y_{ι i} ∏_{i ∉ S} x_{ι i}`. -/
def mixedTensor (k : ℕ) (x y : Space m d) (S : Finset (Fin k)) : Copies m d k :=
  WithLp.toLp 2 fun ι => (∏ i ∈ S, y (ι i)) * ∏ i ∈ Finset.univ \ S, x (ι i)

/-- With no copy of `y`, the mixed tensor is `x^{⊗k}`. -/
theorem mixedTensor_empty (k : ℕ) (x y : Space m d) : mixedTensor k x y ∅ = tpow k x := by
  ext ι
  simp [mixedTensor, tpow]

/-- With every copy `y`, the mixed tensor is `y^{⊗k}`. -/
theorem mixedTensor_univ (k : ℕ) (x y : Space m d) :
    mixedTensor k x y Finset.univ = tpow k y := by
  ext ι
  simp [mixedTensor, tpow]

/-- Binomial expansion of a tensor power: `(x + t y)^{⊗k} = ∑_S t^{|S|} · mixedTensor k x y S`,
the sum over subsets `S` of the copies. -/
theorem tpow_add_smul_eq_sum (k : ℕ) (x y : Space m d) (t : ℂ) :
    tpow k (x + t • y) = ∑ S : Finset (Fin k), t ^ S.card • mixedTensor k x y S := by
  ext ι
  simp only [tpow, mixedTensor, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, WithLp.ofLp_add, Pi.add_apply]
  rw [show (∏ j, (x (ι j) + t * y (ι j))) = ∏ j, (t * y (ι j) + x (ι j)) from
    Finset.prod_congr rfl fun j _ => add_comm _ _, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  ring

/-- The pairing of `E` on `(x + t y)^{⊗k}`, expanded over pairs of subsets. -/
theorem inner_tpow_add_smul (k : ℕ) (E : Op m d k) (x y : Space m d) (t : ℂ) :
    ⟪tpow k (x + t • y), E (tpow k (x + t • y))⟫_ℂ =
      ∑ S : Finset (Fin k), ∑ S' : Finset (Fin k),
        star t ^ S.card * t ^ S'.card * ⟪mixedTensor k x y S, E (mixedTensor k x y S')⟫_ℂ := by
  rw [tpow_add_smul_eq_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun S' _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, map_pow]
  simp only [Complex.star_def]
  ring

/-- Averaging the powers of a primitive `n`-th root of unity: `n⁻¹ ∑_{j<n} (ζ^e)^j` is `1` if
`n ∣ e` and `0` otherwise. -/
theorem inv_mul_sum_pow_pow_of_isPrimitiveRoot {ζ : ℂ} {n : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (hn : n ≠ 0) (e : ℕ) :
    (n : ℂ)⁻¹ * ∑ j : Fin n, (ζ ^ e) ^ (j : ℕ) = if n ∣ e then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (ζ ^ e) ^ j)]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd e).mpr h]
    simp [hn]
  · have h1 : ζ ^ e ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd e).mp h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm e n, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div, mul_zero]

/-- For `a, b ≤ k`, `2k+1` divides `2k a + b + k + 1` exactly when `a = 0` and `b = k`. -/
theorem two_mul_add_one_dvd_iff {k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) :
    2 * k + 1 ∣ 2 * k * a + b + k + 1 ↔ a = 0 ∧ b = k := by
  constructor
  · rintro ⟨c, hc⟩
    -- `(2k+1)(c - a) = b + k + 1 - a` lies in `[1, 2k+1]`, so `c = a + 1`.
    have hca : c = a + 1 := by
      rcases Nat.lt_or_ge c (a + 1) with h | h
      · have : (2 * k + 1) * c ≤ (2 * k + 1) * a := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      · rcases Nat.lt_or_ge c (a + 2) with h' | h'
        · omega
        · have : (2 * k + 1) * (a + 2) ≤ (2 * k + 1) * c := Nat.mul_le_mul_left _ h'
          nlinarith
    subst hca
    constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, by ring⟩

/-- For a self-adjoint `E` and a primitive `(2k+1)`-th root of unity `ζ`,
`⟪x^{⊗k}, E y^{⊗k}⟫ = (2k+1)⁻¹ ∑_{j} ζ^{−jk} · det_E(x + ζʲ y)`, where `det_E` is the detection
probability. So detection probabilities on pure powers determine all mixed pairings. -/
theorem inner_tpow_apply_eq_of_detection {k : ℕ} (E : Op m d k) (hE : IsSelfAdjoint E) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * k + 1)) (x y : Space m d) :
    ⟪tpow k x, E (tpow k y)⟫_ℂ =
      ((2 * k + 1 : ℕ) : ℂ)⁻¹ * ∑ j : Fin (2 * k + 1),
        (ζ ^ ((j : ℕ) * k))⁻¹ * (detectionProbability E (x + ζ ^ (j : ℕ) • y) : ℂ) := by
  set n := 2 * k + 1 with hn_def
  have hn : n ≠ 0 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn
  -- `ζ` has modulus one, so `conj ζ = ζ⁻¹ = ζ^{2k}`.
  have hconj : star ζ = ζ ^ (2 * k) := by
    refine mul_left_cancel₀ hζ0 ?_
    rw [← pow_succ', ← hn_def, hζ.pow_eq_one, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hζ.norm'_eq_one hn]
    simp
  -- `(ζ^{jk})⁻¹ = ζ^{j(k+1)}`.
  have hinv : ∀ j : ℕ, (ζ ^ (j * k))⁻¹ = ζ ^ (j * (k + 1)) := fun j => by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_add, show j * k + j * (k + 1) = n * j by rw [hn_def]; ring, pow_mul,
      hζ.pow_eq_one, one_pow]
  -- Each coefficient is a power of `ζ^e` with `e = 2k|S| + |S'| + k + 1`.
  have hcoef : ∀ (j a b : ℕ), (ζ ^ (j * k))⁻¹ * (star (ζ ^ j) ^ a * (ζ ^ j) ^ b) =
      (ζ ^ (2 * k * a + b + k + 1)) ^ j := fun j a b => by
    rw [hinv, star_pow, hconj, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
      ← pow_add]
    congr 1
    ring
  -- Expand each detection probability over pairs of subsets and exchange the sums.
  have hdet : ∀ j : ℕ, (detectionProbability E (x + ζ ^ j • y) : ℂ) =
      ⟪tpow k (x + ζ ^ j • y), E (tpow k (x + ζ ^ j • y))⟫_ℂ := fun j =>
    hE.isSymmetric.coe_re_inner_self_apply _
  set a : Finset (Fin k) → Finset (Fin k) → ℂ :=
    fun S S' => ⟪mixedTensor k x y S, E (mixedTensor k x y S')⟫_ℂ with ha
  set e : Finset (Fin k) → Finset (Fin k) → ℕ := fun S S' => 2 * k * S.card + S'.card + k + 1
    with he
  have hexp : ∀ j : Fin n, (ζ ^ ((j : ℕ) * k))⁻¹ * (detectionProbability E (x + ζ ^ (j : ℕ) • y) : ℂ)
      = ∑ S, ∑ S', (ζ ^ e S S') ^ (j : ℕ) * a S S' := fun j => by
    rw [hdet, inner_tpow_add_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [he, ← hcoef]
    ring
  rw [Finset.sum_congr rfl fun j _ => hexp j, Finset.sum_comm, Finset.mul_sum]
  -- After exchanging the sums, the average over `j` keeps only `S = ∅`, `S' = univ`.
  have hsum : ∀ S S' : Finset (Fin k), (n : ℂ)⁻¹ * ∑ j : Fin n, (ζ ^ e S S') ^ (j : ℕ) * a S S' =
      if S = ∅ ∧ S' = Finset.univ then a S S' else 0 := fun S S' => by
    rw [← Finset.sum_mul, ← mul_assoc, inv_mul_sum_pow_pow_of_isPrimitiveRoot hζ hn, he]
    simp only
    have hcard : S'.card = k ↔ S' = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
    have hS : S.card ≤ k := (Finset.card_le_univ S).trans_eq (Fintype.card_fin k)
    have hS' : S'.card ≤ k := (Finset.card_le_univ S').trans_eq (Fintype.card_fin k)
    have hiff : n ∣ 2 * k * S.card + S'.card + k + 1 ↔ S = ∅ ∧ S' = Finset.univ := by
      rw [hn_def, two_mul_add_one_dvd_iff hS hS', Finset.card_eq_zero, hcard]
    split_ifs with hd h h
    · simp
    · exact absurd (hiff.mp hd) h
    · exact absurd (hiff.mpr h) hd
    · simp
  have hS : ∀ S : Finset (Fin k),
      (n : ℂ)⁻¹ * ∑ j : Fin n, ∑ S', (ζ ^ e S S') ^ (j : ℕ) * a S S' =
        ∑ S', if S = ∅ ∧ S' = Finset.univ then a S S' else 0 := fun S => by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S' _ => hsum S S'
  rw [Finset.sum_congr rfl fun S _ => hS S]
  rw [Finset.sum_eq_single ∅ (fun S _ hS => by simp [hS]) (by simp),
    Finset.sum_eq_single Finset.univ (fun S' _ hS' => by simp [hS']) (by simp)]
  simp [ha, mixedTensor_empty, mixedTensor_univ]

/-- For a self-adjoint `E` the pairing on a pure power is real: it equals the detection
probability. -/
theorem inner_tpow_apply_self_eq {k : ℕ} (E : Op m d k) (hE : IsSelfAdjoint E) (x : Space m d) :
    ⟪tpow k x, E (tpow k x)⟫_ℂ = (detectionProbability E x : ℂ) := by
  rw [detectionProbability]
  exact (hE.isSymmetric.coe_re_inner_self_apply (tpow k x)).symm

/-- Pairings on pure powers determine an operator on `Symᵏ H`: if `⟪x^{⊗k}, A y^{⊗k}⟫ =
⟪x^{⊗k}, B y^{⊗k}⟫` for all `x, y`, then the compressions `P A P` and `P B P` to `Symᵏ H` agree. -/
theorem compress_eq_of_inner_tpow_apply {k : ℕ} (A B : Op m d k)
    (h : ∀ x y : Space m d, ⟪tpow k x, A (tpow k y)⟫_ℂ = ⟪tpow k x, B (tpow k y)⟫_ℂ) :
    symProj m d k ∘L A ∘L symProj m d k = symProj m d k ∘L B ∘L symProj m d k := by
  set D := A - B with hD
  -- `D` pairs to zero on pure powers, hence on `Symᵏ H × Symᵏ H` by sesquilinearity.
  have h0 : ∀ x y : Space m d, ⟪tpow k x, D (tpow k y)⟫_ℂ = 0 := fun x y => by
    rw [hD, _root_.sub_apply, inner_sub_right, h x y, sub_self]
  have h1 : ∀ u ∈ symSub m d k, ∀ y : Space m d, ⟪u, D (tpow k y)⟫_ℂ = 0 := by
    intro u hu y
    have : D (tpow k y) ∈ (symSub m d k)ᗮ :=
      mem_orthogonal_symSub_of_inner_tpow fun x => by rw [← inner_conj_symm, h0, map_zero]
    exact (Submodule.mem_orthogonal _ _).mp this u hu
  have h2 : ∀ u ∈ symSub m d k, ∀ v ∈ symSub m d k, ⟪u, D v⟫_ℂ = 0 := by
    intro u hu v hv
    have : ContinuousLinearMap.adjoint D u ∈ (symSub m d k)ᗮ :=
      mem_orthogonal_symSub_of_inner_tpow fun y => by
        rw [ContinuousLinearMap.adjoint_inner_left, h1 u hu y]
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal' _ _).mp this v hv
  -- So the compression `P D P` vanishes.
  have h3 : symProj m d k ∘L D ∘L symProj m d k = 0 := by
    ext1 v
    refine ext_inner_left ℂ fun u => ?_
    rw [_root_.zero_apply, inner_zero_right, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, symProj, ← Submodule.inner_starProjection_left_eq_right]
    exact h2 _ (Submodule.starProjection_apply_mem _ _) _
      (Submodule.starProjection_apply_mem _ _)
  rw [hD, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub] at h3
  exact sub_eq_zero.mp h3

/-- Operators supported on `Symᵏ H` (`P A = A = A P`, as for every test) are equal as soon as their
pairings on pure powers agree. -/
theorem eq_of_inner_tpow_apply {k : ℕ} {A B : Op m d k}
    (hA : symProj m d k ∘L A = A ∧ A ∘L symProj m d k = A)
    (hB : symProj m d k ∘L B = B ∧ B ∘L symProj m d k = B)
    (h : ∀ x y : Space m d, ⟪tpow k x, A (tpow k y)⟫_ℂ = ⟪tpow k x, B (tpow k y)⟫_ℂ) : A = B := by
  -- An operator supported on `Symᵏ H` equals its compression.
  have hcomp : ∀ C : Op m d k, symProj m d k ∘L C = C ∧ C ∘L symProj m d k = C →
      symProj m d k ∘L C ∘L symProj m d k = C := fun C hC => by
    rw [← ContinuousLinearMap.comp_assoc, hC.1, hC.2]
  rw [← hcomp A hA, ← hcomp B hB]
  exact compress_eq_of_inner_tpow_apply A B h

/-- Self-adjoint operators supported on `Symᵏ H` (for instance tests) are equal as soon as their
detection probabilities agree on every vector of `H`. -/
theorem eq_of_detectionProbability_eq {k : ℕ} {A B : Op m d k} (hA' : IsSelfAdjoint A)
    (hB' : IsSelfAdjoint B)
    (hA : symProj m d k ∘L A = A ∧ A ∘L symProj m d k = A)
    (hB : symProj m d k ∘L B = B ∧ B ∘L symProj m d k = B)
    (h : ∀ x : Space m d, detectionProbability A x = detectionProbability B x) : A = B := by
  -- Polarize with a primitive `(2k+1)`-th root of unity.
  have hζ := Complex.isPrimitiveRoot_exp (2 * k + 1) (by omega)
  refine eq_of_inner_tpow_apply hA hB fun x y => ?_
  rw [inner_tpow_apply_eq_of_detection A hA' hζ, inner_tpow_apply_eq_of_detection B hB' hζ]
  simp only [h]

end QuantumLoops.Core
