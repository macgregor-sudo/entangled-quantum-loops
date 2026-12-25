/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Loops.Criterion
public import QuantumLoops.Count.TriangleKForms
public import QuantumLoops.Count.TriangleKValues

/-!
# Copies needed on an oriented loop: the forms

Two forms on `H = M_d(ℂ)^m` that vanish on every reference state and not on the reversed state with
link `0` reversed at identity frames, and the step from one number of copies to more.

* For `d` odd, `det x₀ − det x₁` has degree `d`; it is `c^d − c^d = 0` on the reference states
  (blocks `c V_ℓ`, `det V_ℓ = 1`, `c = (md)^{-1/2}`) and `(−c)^d − c^d = −2c^d` at the reversal.
* For `g = gcd(m, d) > 1` and `j = d/g` odd, put `r = m/g`, `X = x₀ ⋯ x_{m−r−1}`,
  `Y = x_{m−r} ⋯ x_{m−1}`, and let `A`, `B` be the first `j` and the last `d − j` columns of `I`.
  The form `det[X A | B] − det[A | Y B]` has degree `(m − r) j = r (d − j)`. On a reference state
  `X = c^{m−r} V`, `Y = c^r V'` with `V V' = I`, so `V' V = I`, `det V' = 1`, and multiplying the
  first matrix on the left by `V'` gives `c^{(m−r)j} det[A | V' B]`, equal to the second term.
  At the reversal it is `(−c^{m−r})^j − c^{r(d−j)} = −2c^{(m−r)j}`.
* A form of degree `k` times the `(k' − k)`-th power of a coordinate that is nonzero at the reversal
  is a form of degree `k'` with the same two properties, so positive power persists for more
  copies.

Positive power follows from the form criterion `QuantumLoops.Loops.pStar_pos_iff_form`,
a consequence of `lem:tests` (b).

## Main results

* `QuantumLoops.Count.pStar_pos_of_isForm`: a form gives positive power.
* `QuantumLoops.Count.pStar_pos_of_le`: positive power at `k` gives positive power at `k' ≥ k`.
* `QuantumLoops.Count.pStar_pos_of_odd`: `p*⁽ᵈ⁾(m,d) > 0` for `d` odd.
* `QuantumLoops.Count.pStar_pos_of_gcd`: `p*⁽ᵏ⁾(m,d) > 0` at `k = (m − m/g) j` for `g > 1`,
  `j` odd.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops
open QuantumLoops.Count.TriangleK (IsForm isForm_coord isForm_const isForm_block colSplit
  colSplit_apply mul_colSplit colSplit_one_one det_colSplit_smul_left det_colSplit_smul_right
  sum_ite_lt)

namespace QuantumLoops.Count

namespace Threshold

variable {m d : ℕ}

/-! ## Blocks of the reference states and of `ψ₁(1)` -/

/-- The normalization `c = (md)^{-1/2}` of the states. -/
abbrev loopScale (m d : ℕ) : ℂ := ((Real.sqrt (m * d) : ℂ)⁻¹)

/-- The normalization is nonzero for `m, d > 0`. -/
theorem loopScale_ne_zero (hm : 0 < m) (hd : 0 < d) : loopScale m d ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt (m * d) := Real.sqrt_pos.mpr (by positivity)
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr this.ne')

/-- The blocks of a reference state are `c V_ℓ`, with `V_ℓ` the link blocks. -/
theorem block_refState_eq (g : Frames m d) (l : Fin m) :
    block (refState g) l = loopScale m d • link g l := by
  ext r c
  rfl

/-- The blocks of `ψ₁(1)` (Lean link `0` reversed at identity frames) are `c(-I, I, …, I)`. -/
theorem block_revState_eq (hm : 0 < m) (l : Fin m) :
    block (revState ⟨0, hm⟩ (1 : Frames m d)) l =
      (if l = ⟨0, hm⟩ then -loopScale m d else loopScale m d) •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext r c
  by_cases hl : l = ⟨0, hm⟩
  · subst hl
    change loopScale m d * _ = _
    simp [link, ofBlocks]
  · change loopScale m d * _ = _
    simp [link, ofBlocks, hl]

/-- A link block of special unitary frames has determinant one. -/
theorem det_link_eq_one (g : Frames m d) (l : Fin m) : (link g l).det = 1 := by
  have h1 := (Matrix.mem_specialUnitaryGroup_iff.mp (g l).2).2
  have h2 := (Matrix.mem_specialUnitaryGroup_iff.mp (g (finRotate m l)).2).2
  rw [link, Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, h1, h2,
    star_one, mul_one]

/-! ## Products of consecutive blocks -/

/-- The entries of a product of `n` blocks are forms of degree `n`. -/
theorem isForm_prod_map_block (ls : List (Fin m)) (a b : Fin d) :
    IsForm ls.length (fun x : Space m d => (ls.map (block x)).prod a b) := by
  induction ls generalizing a b with
  | nil => exact isForm_const _
  | cons l t ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine (IsForm.sum _ _ fun s _ => (isForm_block l a s).mul (ih s b)).of_eq ?_
    simp [add_comm]

/-- Scalars come out of a product: `∏ (μ_ℓ V_ℓ) = (∏ μ_ℓ) ∏ V_ℓ`. -/
theorem prod_map_smul (ls : List (Fin m)) (μ : Fin m → ℂ)
    (V : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    (ls.map fun l => μ l • V l).prod = (ls.map μ).prod • (ls.map V).prod := by
  induction ls with
  | nil => simp
  | cons l t ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- A product of link blocks has determinant one. -/
theorem det_prod_map_link (g : Frames m d) (ls : List (Fin m)) :
    (ls.map (link g)).prod.det = 1 := by
  induction ls with
  | nil => simp
  | cons l t ih => simp only [List.map_cons, List.prod_cons, Matrix.det_mul, ih,
      det_link_eq_one, mul_one]

/-- The link blocks of the first `n` links and of the others multiply to `I`. -/
theorem prod_take_mul_prod_drop_link (g : Frames m d) (n : ℕ) :
    (((List.finRange m).take n).map (link g)).prod *
      (((List.finRange m).drop n).map (link g)).prod = 1 := by
  rw [List.map_take, List.map_drop, List.prod_take_mul_prod_drop, ← List.ofFn_eq_map]
  exact Core.prod_link g

/-- A product of scalars that are `c` away from link `0`. -/
theorem prod_map_sign_of_ne (hm : 0 < m) (c : ℂ) (ls : List (Fin m))
    (h : ∀ l ∈ ls, l ≠ ⟨0, hm⟩) :
    (ls.map fun l => if l = ⟨0, hm⟩ then -c else c).prod = c ^ ls.length := by
  rw [List.map_congr_left (g := fun _ => c) fun l hl => by simp [h l hl]]
  simp

/-- The scalar product over the first `n ≥ 1` links is `−c^n`, over the others `c^{m−n}`. -/
theorem prod_map_sign_take_drop (hm : 0 < m) (c : ℂ) {n : ℕ} (hn : 0 < n) :
    (((List.finRange m).take n).map fun l => if l = ⟨0, hm⟩ then -c else c).prod =
        -c ^ (min n m) ∧
      (((List.finRange m).drop n).map fun l => if l = ⟨0, hm⟩ then -c else c).prod =
        c ^ (m - n) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hz : (⟨0, hm⟩ : Fin (m' + 1)) = 0 := rfl
  have hne : ∀ l ∈ (List.finRange m').map Fin.succ, l ≠ ⟨0, hm⟩ := by
    intro l hl
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hl
    rw [hz]
    exact Fin.succ_ne_zero a
  rw [List.finRange_succ, List.take_succ_cons, List.drop_succ_cons]
  constructor
  · rw [List.map_cons, List.prod_cons, prod_map_sign_of_ne hm c _
      fun l hl => hne l (List.mem_of_mem_take hl)]
    simp only [hz.symm, ↓reduceIte, List.length_take, List.length_map, List.length_finRange]
    rw [show min (n' + 1) (m' + 1) = min n' m' + 1 by omega, pow_succ]
    ring
  · rw [prod_map_sign_of_ne hm c _ fun l hl => hne l (List.mem_of_mem_drop hl)]
    simp

end Threshold

/-- Positive power from a form: a form of degree `k` on the loop that vanishes on every reference
state and not at `ψ₁(1)` gives `p*⁽ᵏ⁾(m,d) > 0` (`lem:tests` (b)). -/
theorem pStar_pos_of_isForm {m d k : ℕ} (hm : 0 < m) {f : Space m d → ℂ} (hf : IsForm k f)
    (h0 : ∀ g, f (refState g) = 0) (h1 : f (revState ⟨0, hm⟩ (1 : Frames m d)) ≠ 0) :
    0 < pStar m d k := by
  obtain ⟨v, hv, hvf⟩ := hf.exists_symSub
  exact (Loops.pStar_pos_iff_form hm).mpr
    ⟨v, hv, fun g => by rw [hvf, h0], by rw [hvf]; exact h1⟩

/-- More copies keep positive power: for `m, d > 0`, `p*⁽ᵏ⁾(m,d) > 0` and `k ≤ k'` give
`p*⁽ᵏ'⁾(m,d) > 0` (multiply the form by a power of a coordinate that is nonzero at `ψ₁(1)`). -/
theorem pStar_pos_of_le {m d k k' : ℕ} (hm : 0 < m) (hd : 0 < d) (h : 0 < pStar m d k)
    (hk : k ≤ k') : 0 < pStar m d k' := by
  obtain ⟨v, -, h0, h1⟩ := (Loops.pStar_pos_iff_form hm).mp h
  let p : Idx m d := (⟨0, hm⟩, ⟨0, hd⟩, ⟨0, hd⟩)
  have hf : IsForm k (fun x : Space m d => ⟪v, tpow k x⟫_ℂ) := ⟨v, fun _ => rfl⟩
  have hp : IsForm (k' - k) (fun x : Space m d => x p ^ (k' - k)) := by
    have := IsForm.prod (Finset.range (k' - k)) (fun _ => 1) (fun _ (x : Space m d) => x p)
      fun _ _ => isForm_coord p
    simpa using this
  refine pStar_pos_of_isForm hm ((hf.mul hp).of_eq (by omega)) (fun g => by simp [h0 g]) ?_
  refine mul_ne_zero h1 (pow_ne_zero _ ?_)
  -- the coordinate `(link 0)₀₀` of `ψ₁(1)` is `−c`
  have e : (revState ⟨0, hm⟩ (1 : Frames m d)) p =
      block (revState ⟨0, hm⟩ (1 : Frames m d)) ⟨0, hm⟩ ⟨0, hd⟩ ⟨0, hd⟩ := rfl
  rw [e, Threshold.block_revState_eq hm]
  simp [Threshold.loopScale_ne_zero hm hd]

/-- Odd dimension: on a loop with `m ≥ 2` links, `det x₀ − det x₁` gives `p*⁽ᵈ⁾(m,d) > 0` for
odd `d`. -/
theorem pStar_pos_of_odd {m d : ℕ} (hm : 2 ≤ m) (hd : Odd d) : 0 < pStar m d d := by
  have hm0 : 0 < m := by omega
  have hd0 : 0 < d := hd.pos
  let i1 : Fin m := ⟨1, by omega⟩
  have hdet : IsForm d (fun x : Space m d => (block x ⟨0, hm0⟩).det) :=
    (IsForm.det (fun x => block x ⟨0, hm0⟩) (fun _ => 1) fun r c => isForm_block _ r c).of_eq
      (by simp)
  have hdet1 : IsForm d (fun x : Space m d => (block x i1).det) :=
    (IsForm.det (fun x => block x i1) (fun _ => 1) fun r c => isForm_block _ r c).of_eq
      (by simp)
  refine pStar_pos_of_isForm hm0 (hdet.sub hdet1) (fun g => ?_) ?_
  · simp only [Threshold.block_refState_eq, Matrix.det_smul, Threshold.det_link_eq_one, sub_self]
  · have hne : i1 ≠ ⟨0, hm0⟩ := by simp [i1, Fin.ext_iff]
    simp only [Threshold.block_revState_eq hm0, Matrix.det_smul, Matrix.det_one,
      Fintype.card_fin, hne, ↓reduceIte, hd.neg_pow, mul_one]
    have := Threshold.loopScale_ne_zero hm0 hd0
    intro h
    have : (2 : ℂ) * Threshold.loopScale m d ^ d = 0 := by linear_combination -h
    simp_all

open Threshold in
/-- Common divisor: on a loop with `m > 0` links, for `g = gcd(m, d) > 1` with `j = d/g` odd,
the form `det[X A | B] − det[A | Y B]` gives `p*⁽ᵏ⁾(m,d) > 0` at `k = (m − m/g) j`. -/
theorem pStar_pos_of_gcd {m d : ℕ} (hm : 0 < m) (hg : 1 < Nat.gcd m d)
    (hj : Odd (d / Nat.gcd m d)) :
    0 < pStar m d ((m - m / Nat.gcd m d) * (d / Nat.gcd m d)) := by
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hj
    · exact h
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd m d := ⟨_, rfl⟩
  rw [← hgdef] at hg hj ⊢
  have hg0 : 0 < g := by omega
  obtain ⟨r, hr⟩ : g ∣ m := hgdef ▸ Nat.gcd_dvd_left m d
  obtain ⟨j, hjd⟩ : g ∣ d := hgdef ▸ Nat.gcd_dvd_right m d
  have hmr : m / g = r := by rw [hr]; exact Nat.mul_div_cancel_left r hg0
  have hdj : d / g = j := by rw [hjd]; exact Nat.mul_div_cancel_left j hg0
  rw [hdj] at hj
  rw [hmr, hdj]
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; omega
    · exact h
  have hjpos : 0 < j := hj.pos
  obtain ⟨n, hn⟩ : ∃ n, n = m - r := ⟨_, rfl⟩
  rw [← hn]
  have hn' : n = r * (g - 1) := by
    rw [hn, hr, Nat.mul_sub_one, mul_comm]
  have hnpos : 0 < n := by rw [hn']; exact Nat.mul_pos hrpos (by omega)
  have hnm : n ≤ m := by omega
  have hdjj : d - j = j * (g - 1) := by rw [hjd, Nat.mul_sub_one, mul_comm]
  have hjle : j ≤ d := hjd ▸ Nat.le_mul_of_pos_left j hg0
  have hdeg : n * j = r * (d - j) := by rw [hn', hdjj]; ring
  have hmn : m - n = r := by omega
  set c := loopScale m d with hc
  have hc0 : c ≠ 0 := loopScale_ne_zero hm hd0
  have hlenX : ((List.finRange m).take n).length = n := by simp; omega
  have hlenY : ((List.finRange m).drop n).length = r := by simp; omega
  -- the degree count by columns
  have hX : IsForm (n * j)
      (fun x : Space m d =>
        (colSplit j (((List.finRange m).take n).map (block x)).prod 1).det) := by
    refine (IsForm.det _ (fun c : Fin d => if (c : ℕ) < j then n else 0) fun a b => ?_).of_eq
      (by rw [sum_ite_lt hjle]; ring)
    by_cases hb : (b : ℕ) < j
    · simp only [colSplit_apply, hb, ↓reduceIte]
      exact (isForm_prod_map_block _ a b).of_eq hlenX
    · simp only [colSplit_apply, hb, ↓reduceIte]
      exact isForm_const _
  have hY : IsForm (n * j)
      (fun x : Space m d =>
        (colSplit j 1 (((List.finRange m).drop n).map (block x)).prod).det) := by
    refine (IsForm.det _ (fun c : Fin d => if (c : ℕ) < j then 0 else r) fun a b => ?_).of_eq
      (by rw [sum_ite_lt hjle, hdeg]; ring)
    by_cases hb : (b : ℕ) < j
    · simp only [colSplit_apply, hb, ↓reduceIte]
      exact isForm_const _
    · simp only [colSplit_apply, hb, ↓reduceIte]
      exact (isForm_prod_map_block _ a b).of_eq hlenY
  refine pStar_pos_of_isForm hm (hX.sub hY) (fun g' => ?_) ?_
  · -- on a reference state: `X = c^n V`, `Y = c^r V'`, `V' V = I`, `det V' = 1`
    have hb : block (refState g') = fun l => c • link g' l := funext (block_refState_eq g')
    simp only [hb, prod_map_smul, List.map_const', List.prod_replicate, hlenX, hlenY]
    set V := (((List.finRange m).take n).map (link g')).prod
    set V' := (((List.finRange m).drop n).map (link g')).prod
    have hVV' : V * V' = 1 := prod_take_mul_prod_drop_link g' n
    have hV'V : V' * V = 1 := mul_eq_one_comm.mp hVV'
    have hdet : V'.det = 1 := det_prod_map_link g' _
    have e1 : (colSplit j (c ^ n • V) 1).det = (colSplit j (c ^ n • 1) V').det := by
      calc (colSplit j (c ^ n • V) 1).det = V'.det * (colSplit j (c ^ n • V) 1).det := by
            rw [hdet, one_mul]
        _ = (V' * colSplit j (c ^ n • V) 1).det := (Matrix.det_mul _ _).symm
        _ = (colSplit j (c ^ n • 1) V').det := by
            rw [mul_colSplit, Matrix.mul_smul, hV'V, Matrix.mul_one]
    rw [e1, det_colSplit_smul_left hjle, det_colSplit_smul_right hjle, ← pow_mul, ← pow_mul,
      hdeg, sub_self]
  · -- at `ψ₁(1)`: `X = −c^n I`, `Y = c^r I`
    have hb : block (revState ⟨0, hm⟩ (1 : Frames m d)) =
        fun l => (if l = ⟨0, hm⟩ then -c else c) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
      funext (block_revState_eq hm)
    obtain ⟨h1, h2⟩ := prod_map_sign_take_drop hm c hnpos
    simp only [hb, prod_map_smul, List.map_const', List.prod_replicate, one_pow, h1, h2,
      Nat.min_eq_left hnm, hmn]
    rw [det_colSplit_smul_left hjle, det_colSplit_smul_right hjle, colSplit_one_one,
      Matrix.det_one, hj.neg_pow, ← pow_mul, ← pow_mul, hdeg]
    intro h
    have : (2 : ℂ) * c ^ (r * (d - j)) = 0 := by linear_combination -h
    simp [hc0] at this

end QuantumLoops.Count
