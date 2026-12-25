/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Triangle.Remarks

/-!
# The arc argument on every loop, and on the square (`note:tolerance`)

This file carries the argument for the triangle (`QuantumLoops.Triangle.arc_annihilates`) over to a
loop of any length `m = n + 1` and any dimension `d`, and in particular to the square (`m = 4`,
`d = 2`).

Fix a tolerance `φ > 0`, the half-width of the arc of determinants. Frames in `U(d)^m` are within
the tolerance `φ` if their determinants lie within `φ` of a common phase
(`QuantumLoops.Triangle.DetAdmissible`). Let `E` be a `k`-copy operator annihilating `ψ₀(g)^{⊗k}`
for every `g` within the tolerance. Then `E` annihilates `(revState i g)^{⊗k}` for every special
unitary `g` and every link `i`.

Proof (the steps of the triangle). Put `y(w) = a + w b`, where `a` carries the link blocks of
`ψ₀(g)` except link `i` and `b` carries link `i` alone; `y(−1) = revState i g`. For `z = e^{it/m}`
the frames `z^{cₗ} Uₗ` with `cₗ ∈ {0, …, m − 1}` the residue of `ℓ − i − 1` modulo `m` have link
blocks `z⁻¹ Vₗ` for `ℓ ≠ i` and `z^{m−1} Vᵢ`, so their state `ψ₀` is `z⁻¹ y(z^m)`. Their
determinants are `e^{i cₗ d t/m}`, within the tolerance for small `t > 0`. So the polynomial
`E y(w)^{⊗k}` vanishes on an arc of the unit circle, hence identically, and `w = −1` gives the
claim. On the square this gives frames `(U₁, zU₂, z²U₃, z³U₄)` when reversing the fourth link.
Rotating the exponents treats any other link.

## Main results

* `QuantumLoops.Square.arc_annihilates_loop`: every loop, every `d`, every `k`.
* `QuantumLoops.Square.arc_annihilates`, `QuantumLoops.Square.arc_power_zero`: the
  square; such an operator has detection probability zero on every reversed state, so power zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops QuantumLoops.Core QuantumLoops.Loops QuantumLoops.Triangle

namespace QuantumLoops.Square

/-- A polynomial identity on any loop: if `E (a + w b)^{⊗k}` vanishes for infinitely many `w`, it
vanishes for every `w` (each coordinate is a polynomial in `w`). -/
theorem apply_tpow_eq_zero_of_infinite {m d k : ℕ} (E : Op m d k) (a b : Space m d)
    {S : Set ℂ} (hS : S.Infinite) (h : ∀ w ∈ S, E (tpow k (a + w • b)) = 0) (w : ℂ) :
    E (tpow k (a + w • b)) = 0 := by
  ext κ
  -- the coordinate `κ` of `E (a + w b)^{⊗k}` as a polynomial in `w`
  set P : Polynomial ℂ := ∑ ι : Fin k → Idx m d,
    Polynomial.C ((E (EuclideanSpace.single ι 1)) κ) *
      ∏ j, (Polynomial.C (a (ι j)) + Polynomial.C (b (ι j)) * Polynomial.X) with hP
  have hev : ∀ w : ℂ, P.eval w = (E (tpow k (a + w • b))) κ := by
    intro w
    have hv := ((EuclideanSpace.basisFun (Fin k → Idx m d) ℂ).sum_repr (tpow k (a + w • b))).symm
    have hE' : E (tpow k (a + w • b)) =
        ∑ ι, (tpow k (a + w • b) ι) • E (EuclideanSpace.single ι 1) := by
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    rw [hE', hP, Polynomial.eval_finsetSum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ι _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X, smul_eq_mul, tpow_apply,
      PiLp.add_apply, PiLp.smul_apply]
    ring_nf
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P (hS.mono fun w hw => ?_)
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hev, h w hw, PiLp.zero_apply]
  rw [← hev, hP0, Polynomial.eval_zero]
  rfl

/-- Points `e^{it}`, `0 < t < min(ε, π)`, form an infinite set for `ε > 0`. -/
theorem infinite_arc {ε : ℝ} (hε : 0 < ε) :
    ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Ioo 0 (min ε Real.pi)).Infinite := by
  refine (Set.Ioo_infinite (lt_min hε Real.pi_pos)).image fun t ht s hs hts => ?_
  have h := congrArg Complex.re hts
  simp only [Complex.exp_ofReal_mul_I_re] at h
  exact Real.injOn_cos ⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩
    ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩ h

/-- A unit scalar times a unitary matrix is unitary. -/
theorem smul_mem_unitaryGroup_of_norm {d : ℕ} {z : ℂ} (hz : ‖z‖ = 1)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    z • U ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm,
    Matrix.mem_unitaryGroup_iff.mp hU]
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

/-- The phase exponent of site `ℓ` in the frames used for link `i`: the residue of
`ℓ − i − 1` modulo `n + 1`, in `{0, …, n}`. -/
def arcExponent {n : ℕ} (i l : Fin (n + 1)) : ℕ := ((l - i - 1 : Fin (n + 1)) : ℕ)

theorem arcExponent_le {n : ℕ} (i l : Fin (n + 1)) : arcExponent i l ≤ n :=
  Nat.lt_succ_iff.mp (l - i - 1).isLt

/-- The scalar on link `ℓ`: `z^{cₗ} (z⁻¹)^{c_{ℓ+1}}` is `z⁻¹ z^{n+1}` on link `i` and `z⁻¹`
elsewhere. -/
theorem arcExponent_scalar {n : ℕ} (i l : Fin (n + 1)) {z : ℂ} (hz : z ≠ 0) :
    z ^ arcExponent i l * z⁻¹ ^ arcExponent i (finRotate (n + 1) l) =
      if l = i then z⁻¹ * z ^ (n + 1) else z⁻¹ := by
  have hnext : arcExponent i (finRotate (n + 1) l) = ((l - i : Fin (n + 1)) : ℕ) := by
    unfold arcExponent
    rw [finRotate_apply, show l + 1 - i - 1 = l - i by rw [sub_right_comm, add_sub_cancel_right]]
  rw [hnext]
  unfold arcExponent
  rw [show l - i - 1 = (l - i) - 1 by rfl, Fin.coe_sub_one]
  by_cases hli : l = i
  · subst hli
    simp only [sub_self, ↓reduceIte, Fin.val_zero, pow_zero, mul_one]
    field_simp
    rw [pow_succ]
  · have ha : l - i ≠ 0 := sub_ne_zero.mpr hli
    simp only [ha, hli, ↓reduceIte]
    obtain ⟨s, hs⟩ : ∃ s, ((l - i : Fin (n + 1)) : ℕ) = s + 1 :=
      ⟨((l - i : Fin (n + 1)) : ℕ) - 1, by
        have : ((l - i : Fin (n + 1)) : ℕ) ≠ 0 := by
          rwa [Ne, Fin.val_eq_zero_iff]
        omega⟩
    rw [hs, Nat.add_sub_cancel, inv_pow, pow_succ]
    field_simp

/-- `note:tolerance` on every loop. Let `m = n + 1`, any `d` and `k`, and a tolerance `φ > 0`. A
`k`-copy operator `E` that annihilates `ψ₀(g)^{⊗k}` for every `g ∈ U(d)^m` within the tolerance
annihilates `(revState i g)^{⊗k}` for every `g ∈ SU(d)^m` and every link `i`. No positivity of `E`
is needed. -/
theorem arc_annihilates_loop {n d k : ℕ} {φ : ℝ} (hφ : 0 < φ) (E : Op (n + 1) d k)
    (hE : ∀ g : UFrames (n + 1) d, DetAdmissible φ g → E (tpow k (refStateU g)) = 0)
    (i : Fin (n + 1)) (g : Frames (n + 1) d) : E (tpow k (revState i g)) = 0 := by
  set c : ℂ := ((Real.sqrt (((n + 1 : ℕ) : ℝ) * (d : ℝ)) : ℂ)⁻¹) with hc
  -- `y(w) = a + w b`: the links of `ψ₀(g)` with `w` on link `i`
  set a : Space (n + 1) d := c • ofBlocks (fun l => if l = i then 0 else link g l) with ha
  set b : Space (n + 1) d := c • ofBlocks (fun l => if l = i then link g l else 0) with hb
  have hrev : revState i g = a + (-1 : ℂ) • b := by
    ext ⟨l, r, s⟩
    simp only [revState, ha, hb, hc, ofBlocks, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  set ε : ℝ := φ / (d + 1) with hε
  have hε0 : 0 < ε := div_pos hφ hd1
  -- on the arc `w = e^{it}`, `0 < t < min ε π`, `y(w)` is a phase times a state `ψ₀(g)` with `g`
  -- within the tolerance
  have key : ∀ w ∈ (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Ioo 0 (min ε Real.pi),
      E (tpow k (a + w • b)) = 0 := by
    rintro _ ⟨t, ht, rfl⟩
    have htε : t ≤ ε := ht.2.le.trans (min_le_left _ _)
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    set z : ℂ := Complex.exp (((t / (n + 1) : ℝ) : ℂ) * Complex.I) with hzdef
    have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have hzm : z ^ (n + 1) = Complex.exp (t * Complex.I) := by
      rw [hzdef, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    have hstar : star z = z⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz1]; simp
    have hzc : ∀ e : ℕ, ‖z ^ e‖ = 1 := fun e => by rw [norm_pow, hz1, one_pow]
    -- the frames `(z^{cₗ} Uₗ)`, within the tolerance
    let gz : UFrames (n + 1) d := fun l => ⟨z ^ arcExponent i l • (g l : Matrix (Fin d) (Fin d) ℂ),
      smul_mem_unitaryGroup_of_norm (hzc _) (Matrix.mem_specialUnitaryGroup_iff.mp (g l).2).1⟩
    have hadm : DetAdmissible φ gz := by
      refine ⟨0, fun l => ⟨(arcExponent i l * d : ℕ) * (t / (n + 1)), ⟨?_, ?_⟩, ?_⟩⟩
      · have : (0 : ℝ) ≤ (arcExponent i l * d : ℕ) * (t / (n + 1)) :=
          mul_nonneg (Nat.cast_nonneg _) (div_nonneg ht.1.le hn1.le)
        linarith
      · -- `cₗ d t/(n+1) ≤ d t ≤ (d+1) ε = φ`
        have hcl : (arcExponent i l : ℝ) ≤ n + 1 := by
          have := arcExponent_le i l
          exact_mod_cast Nat.le_succ_of_le this
        have h1 : ((arcExponent i l * d : ℕ) : ℝ) * (t / (n + 1)) ≤ d * t := by
          rw [Nat.cast_mul, mul_div_assoc', div_le_iff₀ hn1]
          have : (arcExponent i l : ℝ) * d * t ≤ (n + 1) * d * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcl (Nat.cast_nonneg _))
              ht.1.le
          linarith
        have h2 : (d : ℝ) * t ≤ φ := by
          have : (d + 1 : ℝ) * t ≤ (d + 1) * ε := mul_le_mul_of_nonneg_left htε hd1.le
          rw [hε, mul_div_cancel₀ _ hd1.ne'] at this
          nlinarith [ht.1]
        linarith
      · simp only [gz, Matrix.det_smul, Fintype.card_fin,
          (Matrix.mem_specialUnitaryGroup_iff.mp (g l).2).2, mul_one]
        rw [← pow_mul, hzdef, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
    have hlink : ∀ l, linkU gz l = (if l = i then z⁻¹ * z ^ (n + 1) else z⁻¹) • link g l := by
      intro l
      simp only [linkU, link, gz]
      rw [star_smul, smul_mul_smul_comm, star_pow, hstar, arcExponent_scalar i l hz0]
    have href : refStateU gz = z⁻¹ • (a + z ^ (n + 1) • b) := by
      ext ⟨l, r, s⟩
      simp only [refStateU, hlink, ha, hb, hc, ofBlocks, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.smul_apply]
      split_ifs <;> simp only [Matrix.zero_apply] <;> push_cast <;> ring
    have h := hE gz hadm
    rw [href, tpow_smul, map_smul] at h
    show E (tpow k (a + Complex.exp (t * Complex.I) • b)) = 0
    rw [← hzm]
    exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (inv_ne_zero hz0))
  rw [hrev]
  exact apply_tpow_eq_zero_of_infinite E a b (infinite_arc hε0) key (-1)

/-- `note:tolerance` on the square. Fix a tolerance `φ > 0` (no upper bound). On the square
(`m = 4`, `d = 2`), a `k`-copy operator `E` that annihilates `ψ₀(g)^{⊗k}` for every `g ∈ U(2)⁴`
within the tolerance annihilates `(revState i g)^{⊗k}` for every `g ∈ SU(2)⁴` and every link `i`. -/
theorem arc_annihilates {k : ℕ} {φ : ℝ} (hφ : 0 < φ) (E : Op 4 2 k)
    (hE : ∀ g : UFrames 4 2, DetAdmissible φ g → E (tpow k (refStateU g)) = 0)
    (i : Fin 4) (g : Frames 4 2) : E (tpow k (revState i g)) = 0 :=
  arc_annihilates_loop (n := 3) hφ E hE i g

/-- `note:tolerance` on the square, conclusion on power: such an operator has detection probability
zero on every reversed state of special unitary frames, which are within the tolerance
(`detAdmissible_toUFrames`), so its power is zero. -/
theorem arc_power_zero {k : ℕ} {φ : ℝ} (hφ : 0 < φ) (E : Op 4 2 k)
    (hE : ∀ g : UFrames 4 2, DetAdmissible φ g → E (tpow k (refStateU g)) = 0) :
    (∀ (g : Frames 4 2) (i : Fin 4), detectionProbability E (revState i g) = 0) ∧
      power E = 0 := by
  have h : ∀ (g : Frames 4 2) (i : Fin 4), detectionProbability E (revState i g) = 0 := by
    intro g i
    simp [detectionProbability, Square.arc_annihilates hφ E hE i g]
  exact ⟨h, by simp only [power, h]; simp⟩

end QuantumLoops.Square
