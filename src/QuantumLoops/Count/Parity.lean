/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Count.Centre
public import QuantumLoops.Loops.Criterion
public import QuantumLoops.Tools.Extend

/-!
# Even dimension (The all-copy parity criterion)

Write `v₂(n)` for the exponent of `2` in `n` (`padicValNat 2 n`). If `v₂(m) < v₂(d)`, reversing a
link is a change of frames up to a global phase: with `λ = exp(πi/2^{v₂(m)})`, `λᵐ = -1` and
`λᵈ = 1`, the blocks of `λ⁻¹ ψᵢ(1)√(md)` are `±λ⁻¹ I ∈ SU(d)` (as `d` is even) with product `I`. So
every unambiguous test annihilates every reversed loop, on any number of copies.

For even `d` this is also the only case in which the congruences of the central character degree count (link-count
vectors `n`, `n'` with the same total, all entries of `n - n'` congruent modulo `d` and the entry at
link `i` odd) have no solution: an odd common residue `c` with `mc ≡ 0 (mod d)` exists exactly when
`v₂(m) ≥ v₂(d)`.

## Main results

* `QuantumLoops.Count.parity_apply_eq_zero`, `QuantumLoops.Count.parity_power_zero`.
* `QuantumLoops.Count.parity_congruence_iff`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Count

open Challenge.EntangledLoops QuantumLoops.Tools QuantumLoops.Core QuantumLoops.Loops

variable {m d : ℕ}

/-! ## Two-adic valuations -/

/-- `v₂(2ᵃ c) = a` for odd `c`. -/
theorem padicValNat_two_pow_mul_odd (a c : ℕ) (hc : Odd c) : padicValNat 2 (2 ^ a * c) = a := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  rw [Nat.padicValNat_def, Nat.multiplicity_mul (by positivity) hc0,
    multiplicity_pow_self_of_prime Nat.prime_two.prime,
    (multiplicity_eq_zero (Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, Nat.pos_of_ne_zero hc0⟩)).mpr
      (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]), add_zero]

/-- For `n ≠ 0`, `2ᵇ ∣ n` iff `b ≤ v₂(n)`. -/
theorem two_pow_dvd_iff_le_padicValNat {n b : ℕ} (hn : n ≠ 0) : 2 ^ b ∣ n ↔ b ≤ padicValNat 2 n := by
  rw [Nat.padicValNat_def]; exact multiplicity_dvd_iff_le hn

/-- If `v₂(m) < v₂(d)` (and `m ≠ 0`) there is a `d`-th root of unity `λ` with `λᵐ = -1`, namely
`λ = exp(πi/2^{v₂(m)})`. -/
theorem exists_pow_eq_one_pow_eq_neg_one (hm : m ≠ 0) (h : padicValNat 2 m < padicValNat 2 d) :
    ∃ μ : ℂ, μ ^ d = 1 ∧ μ ^ m = -1 := by
  obtain ⟨a, m', hm', rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  rw [padicValNat_two_pow_mul_odd a m' hm'] at h
  have hd0 : d ≠ 0 := by rintro rfl; simp [Nat.padicValNat_def] at h
  obtain ⟨e, rfl⟩ : 2 ^ (a + 1) ∣ d := (two_pow_dvd_iff_le_padicValNat hd0).mpr h
  set μ : ℂ := Complex.exp (Real.pi * Complex.I / 2 ^ a)
  have hμ : μ ^ 2 ^ a = -1 := by
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
    exact Complex.exp_pi_mul_I
  refine ⟨μ, ?_, ?_⟩
  · have : 2 ^ (a + 1) * e = 2 ^ a * (2 * e) := by ring
    rw [this, pow_mul, hμ, pow_mul]
    norm_num
  · rw [pow_mul, hμ, hm'.neg_one_pow]

/-- If `v₂(m) < v₂(d)` then `d` is even. -/
theorem even_of_padicValNat_lt (h : padicValNat 2 m < padicValNat 2 d) : Even d := by
  have hd0 : d ≠ 0 := by rintro rfl; simp [Nat.padicValNat_def] at h
  rw [even_iff_two_dvd]
  exact (pow_one 2) ▸ (two_pow_dvd_iff_le_padicValNat hd0).mpr (by omega)

/-! ## A reversed loop is a reference state up to phase -/

/-- The key step of the all-copy parity criterion: for even `d` and `λ` with `λᵈ = 1`, `λᵐ = -1`, the blocks of
`λ⁻¹ ψᵢ(1) √(md)` are `±λ⁻¹ I ∈ SL_d(ℂ)` with product `I`. Hence a degree-`k` form vanishing on the
reference states vanishes at `ψᵢ(1)`. -/
theorem inner_tpow_revState_one_eq_zero (hd : Even d) {μ : ℂ} (hμd : μ ^ d = 1)
    (hμm : μ ^ m = -1) {k : ℕ} {v : Copies m d k}
    (hv : ∀ g : Frames m d, ⟪v, tpow k (refState g)⟫_ℂ = 0) (i : Fin m) :
    ⟪v, tpow k (revState i 1)⟫_ℂ = 0 := by
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; norm_num at hμm
    · rw [zero_pow hm.ne'] at hμm; norm_num at hμm
  -- The signs `ε_ℓ` of the reversed loop and the scalar blocks `ε_ℓ λ⁻¹ I`.
  set ε : Fin m → ℂ := fun l => if l = i then -1 else 1 with hε
  have hεd : ∀ l, (ε l * μ⁻¹) ^ d = 1 := by
    intro l
    rw [mul_pow, inv_pow, hμd, inv_one, mul_one]
    simp only [hε]
    split_ifs
    · exact hd.neg_one_pow
    · exact one_pow _
  let X : Fin m → Matrix.SpecialLinearGroup (Fin d) ℂ := fun l =>
    ⟨algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) (ε l * μ⁻¹), by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
        mul_one, hεd]⟩
  have hX : (List.ofFn X).prod = 1 := by
    apply Subtype.ext
    let F : Matrix.SpecialLinearGroup (Fin d) ℂ →* Matrix (Fin d) (Fin d) ℂ :=
      { toFun := fun A => A, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have h1 : F (List.ofFn X).prod = ((List.ofFn fun l => ε l * μ⁻¹).map
        (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ))).prod := by
      rw [map_list_prod, List.map_ofFn, List.map_ofFn]
      rfl
    have h2 : ∏ l, (ε l * μ⁻¹) = 1 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
        hμm, hε, Fintype.prod_ite_eq']
      norm_num
    change F (List.ofFn X).prod = 1
    rw [h1, ← map_list_prod, List.prod_ofFn, h2, map_one]
  have key := Extend.inner_tpow_eq_zero_of_prod v hv ((Real.sqrt (m * d) : ℂ)⁻¹ * μ) X hX
  convert key using 3
  ext ⟨l, r, c⟩
  simp only [revState, link, ofBlocks, X, hε, PiLp.smul_apply, smul_eq_mul,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
  by_cases hrc : r = c <;> by_cases hl : l = i <;> simp [Matrix.one_apply, hrc, hl] <;> field_simp

/-- The all-copy parity criterion: if `v₂(m) < v₂(d)`, every unambiguous test on any number of copies
annihilates every reversed loop. -/
theorem parity_apply_eq_zero (h : padicValNat 2 m < padicValNat 2 d) (k : ℕ) (E : Op m d k)
    (hE : IsUnambiguous E) (g : Frames m d) (i : Fin m) : E (tpow k (revState i g)) = 0 := by
  have hm : 0 < m := Fin.pos i
  obtain ⟨μ, hμd, hμm⟩ := exists_pow_eq_one_pow_eq_neg_one hm.ne' h
  -- `Π_W` annihilates `ψ₁(1)^{⊗k}`, hence detects no reversed loop (`lem:tests` (b)).
  have h0 : (unambSpace m d k).starProjection (tpow k (revState ⟨0, hm⟩ 1)) = 0 :=
    QuantumLoops.Tools.starProjection_apply_eq_zero_of_mem_orthogonal _
      ((Submodule.mem_orthogonal _ _).mpr fun v hv =>
        inner_tpow_revState_one_eq_zero (even_of_padicValNat_lt h) hμd hμm
          (inner_tpow_refState_of_mem_unambSpace hv) _)
  have hW : detectionProbability (unambSpace m d k).starProjection (revState i g) = 0 := by
    rw [detectionProbability_unambProj_revState hm g i, detectionProbability_starProjection, h0,
      norm_zero, zero_pow two_ne_zero]
  refine (apply_tpow_eq_zero_iff hE.1.1 _).mpr (le_antisymm ?_ (detectionProbability_nonneg hE.1.1 _))
  exact (detectionProbability_le_unambProj hE _).trans hW.le

/-- The all-copy parity criterion: if `v₂(m) < v₂(d)`, no unambiguous test on any number of copies has
positive power: `p*⁽ᵏ⁾(m, d) = 0` for every `k`. -/
theorem parity_power_zero (h : padicValNat 2 m < padicValNat 2 d) (k : ℕ) : pStar m d k = 0 := by
  refine le_antisymm (pStar_le fun E hE => ?_) pStar_nonneg
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [power]
  · calc power E ≤ detectionProbability E (revState ⟨0, hm⟩ 1) :=
          power_le_detectionProbability hE.1.1 1 _
      _ = 0 := by
        rw [detectionProbability, parity_apply_eq_zero h k E hE 1 _, inner_zero_right,
          Complex.zero_re]

/-- All-copy parity criterion. For even `d ≥ 2` the congruences of the central character degree count at
link `i` have no solution at any number of copies `k` iff `v₂(m) < v₂(d)`. -/
theorem parity_congruence_iff (hd : 2 ≤ d) (hev : Even d) (i : Fin m) :
    (¬ ∃ (k : ℕ) (n n' : Fin m → ℕ), ∑ l, n l = k ∧ ∑ l, n' l = k ∧
        (∀ l l' : Fin m, ((n l : ℤ) - n' l) ≡ ((n l' : ℤ) - n' l') [ZMOD d]) ∧
        Odd ((n i : ℤ) - n' i)) ↔
      padicValNat 2 m < padicValNat 2 d := by
  have hm0 : m ≠ 0 := (Fin.pos i).ne'
  have hd0 : d ≠ 0 := by omega
  obtain ⟨b, d', hd', hdd⟩ := Nat.exists_eq_two_pow_mul_odd hd0
  have hvd : padicValNat 2 d = b := by rw [hdd]; exact padicValNat_two_pow_mul_odd b d' hd'
  constructor
  · -- A solution `w = n - n'` gives `d ∣ m w_i` with `w_i` odd, so `2^{v₂(d)} ∣ m`.
    intro hno
    by_contra hle
    push Not at hle
    apply hno
    have hb : 2 ^ b ∣ m := (two_pow_dvd_iff_le_padicValNat hm0).mpr (hvd ▸ hle)
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with rfl | h
      · rw [pow_zero, one_mul] at hdd
        exact absurd (hdd ▸ hev) (Nat.not_even_iff_odd.mpr hd')
      · exact h
    have hm2 : 2 ≤ m := by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hb
      have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb1
      omega
    -- An index `j ≠ i`.
    obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ i :=
      ⟨if (i : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
        split_ifs with h <;> intro e <;> simp [Fin.ext_iff] at e <;> omega⟩
    -- `w = d'` off `j` and `d'(1 - m)` at `j`.
    set w : Fin m → ℤ := fun l => (d' : ℤ) - if l = j then (d' : ℤ) * m else 0 with hw
    have hsum : ∑ l, w l = 0 := by
      simp only [hw, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hwi : w i = d' := by simp [hw, hj.symm]
    refine ⟨∑ l, (w l).toNat, fun l => (w l).toNat, fun l => (-w l).toNat, rfl, ?_, ?_, ?_⟩
    · have h1 : ((∑ l, (-w l).toNat : ℕ) : ℤ) = ((∑ l, (w l).toNat : ℕ) : ℤ) := by
        have := congrArg (fun f => ∑ l : Fin m, f l)
          (funext fun l => Int.toNat_sub_toNat_neg (w l))
        simp only [Finset.sum_sub_distrib] at this
        push_cast
        linarith
      exact_mod_cast h1
    · intro l l'
      simp only [Int.toNat_sub_toNat_neg]
      have key : ∀ l, w l ≡ d' [ZMOD d] := by
        intro l
        rw [Int.modEq_iff_dvd, hw]
        simp only [sub_sub_cancel]
        split_ifs
        · obtain ⟨t, ht⟩ := hb
          exact ⟨t, by rw [hdd, ht]; push_cast; ring⟩
        · exact dvd_zero _
      exact (key l).trans (key l').symm
    · simp only [Int.toNat_sub_toNat_neg, hwi]
      exact_mod_cast hd'
  · -- No solution: else `d ∣ m c` with `c` odd.
    rintro hlt ⟨k, n, n', hn, hn', hcong, hodd⟩
    set c : ℤ := (n i : ℤ) - n' i
    have hdvd : (d : ℤ) ∣ m * c := by
      have hs : ∑ l : Fin m, ((n l : ℤ) - n' l) = 0 := by
        rw [Finset.sum_sub_distrib]; push_cast [← Nat.cast_sum, hn, hn']; ring
      have : (m : ℤ) * c = ∑ l : Fin m, (c - ((n l : ℤ) - n' l)) := by
        rw [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sub_zero]
      rw [this]
      exact Finset.dvd_sum fun l _ => (Int.modEq_iff_dvd.mp (hcong l i))
    have h2 : 2 ^ b ∣ m * c.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
      exact (Dvd.intro _ hdd.symm).trans this
    have hc : Odd c.natAbs := Int.natAbs_odd.mpr hodd
    have h3 : 2 ^ b ∣ m :=
      (Nat.Coprime.pow_left b (Nat.coprime_two_left.mpr hc)).dvd_of_dvd_mul_right h2
    have := (two_pow_dvd_iff_le_padicValNat hm0).mp h3
    omega

end QuantumLoops.Count
