/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Count.TriangleKForms
public import Mathlib.Data.Nat.Prime.Int

/-!
# The two forms of `note:threshold` and the counting bound

On the triangle (`m = 3`) the reference states have blocks `c V_ℓ` with `c = (3d)^{-1/2}` and
`V_ℓ ∈ SU(d)`, `V₀V₁V₂ = I`, and `ψ₁(1)` has blocks `c(-I, I, I)` (first link, index `0`).

* `detForm x = det x₀ − det x₁`, of degree `d`, vanishes on the reference states and equals
  `-2c^d ≠ 0` at `ψ₁(1)` when `d` is odd.
* For `d = 3j`, `colForm j x = det[x₀x₁A | B] − det[A | x₂B]` (with `A`, `B` the first `j` and
  last `2j` columns of `I`), of degree `2j`, vanishes on the reference states since
  `V₂ [V₀V₁A | B] = [A | V₂B]` and `det V₂ = 1`, and equals `-2c^{2j} ≠ 0` at `ψ₁(1)` when `j` is
  odd.

For triangles the character count of `note:threshold` gives the following bound. Integers
`w_ℓ = n_ℓ − n'_ℓ` with `n, n'` summing to `k`, all congruent modulo `d`, and `w_i` odd force `d`
odd, and `k ≥ d` if `3 ∤ d`, `k ≥ 2d/3` if `3 ∣ d`. The Lean route writes `3 w_ℓ = d b_ℓ` with
integers `b_ℓ` of zero sum, all congruent modulo `3`, and `b_i ≠ 0`; then `∑|b_ℓ| ≥ 4`, and
`∑|b_ℓ| ≥ 6` when all `b_ℓ` are multiples of `3` (which holds when `3 ∤ d`).

## Main results

* `QuantumLoops.Count.TriangleK.isForm_detForm`, `detForm_refState`, `detForm_revState`.
* `QuantumLoops.Count.TriangleK.isForm_colForm`, `colForm_refState`, `colForm_revState`.
* `QuantumLoops.Count.TriangleK.triangle_count_even`, `triangle_count_bound`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Count.TriangleK

variable {d : ℕ}

/-! ## Blocks of the reference states and of `ψ₁(1)` on the triangle -/

/-- The normalization `c = (3d)^{-1/2}` of the triangle's states. -/
abbrev triScale (d : ℕ) : ℂ := ((Real.sqrt ((3 : ℕ) * d) : ℂ)⁻¹)

/-- The normalization is nonzero for `d > 0`. -/
theorem triScale_ne_zero (hd : 0 < d) : triScale d ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt ((3 : ℕ) * d) := Real.sqrt_pos.mpr (by positivity)
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr this.ne')

/-- The blocks of a reference state are `c V_ℓ`, with `V_ℓ` the link blocks. -/
theorem block_refState (g : Frames 3 d) (l : Fin 3) :
    block (refState g) l = triScale d • link g l := by
  ext r c
  rfl

/-- The blocks of `ψ₁(1)` (Lean link `0` reversed) are `c(-I, I, I)`. -/
theorem block_revState_zero_one (l : Fin 3) :
    block (revState 0 (1 : Frames 3 d)) l =
      (if l = 0 then -triScale d else triScale d) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext r c
  by_cases hl : l = 0
  · subst hl
    change triScale d * _ = _
    simp [link, ofBlocks]
  · change triScale d * _ = _
    simp [link, ofBlocks, hl]

/-- A link block of special unitary frames has determinant one. -/
theorem det_link (g : Frames 3 d) (l : Fin 3) : (link g l).det = 1 := by
  have h1 := (Matrix.mem_specialUnitaryGroup_iff.mp (g l).2).2
  have h2 := (Matrix.mem_specialUnitaryGroup_iff.mp (g (finRotate 3 l)).2).2
  rw [link, Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, h1, h2,
    star_one, mul_one]

/-- Around the triangle, `V₂ V₀ V₁ = I`. -/
theorem link_two_mul_link_zero_mul_link_one (g : Frames 3 d) :
    link g 2 * (link g 0 * link g 1) = 1 := by
  have hu : ∀ l : Fin 3,
      star (g l : Matrix (Fin d) (Fin d) ℂ) * (g l : Matrix (Fin d) (Fin d) ℂ) = 1 := fun l =>
    (Matrix.mem_unitaryGroup_iff'.mp
      (Matrix.mem_specialUnitaryGroup_iff.mp (g l).2).1)
  have h0 : finRotate 3 0 = 1 := rfl
  have h1 : finRotate 3 1 = 2 := rfl
  have h2 : finRotate 3 2 = 0 := rfl
  simp only [link, h0, h1, h2]
  have e : (g 2 : Matrix (Fin d) (Fin d) ℂ) * star (g 0 : Matrix (Fin d) (Fin d) ℂ) *
      ((g 0 : Matrix (Fin d) (Fin d) ℂ) * star (g 1 : Matrix (Fin d) (Fin d) ℂ) *
        ((g 1 : Matrix (Fin d) (Fin d) ℂ) * star (g 2 : Matrix (Fin d) (Fin d) ℂ))) =
      (g 2 : Matrix (Fin d) (Fin d) ℂ) * (star (g 0 : Matrix (Fin d) (Fin d) ℂ) *
        (g 0 : Matrix (Fin d) (Fin d) ℂ)) * (star (g 1 : Matrix (Fin d) (Fin d) ℂ) *
        (g 1 : Matrix (Fin d) (Fin d) ℂ)) * star (g 2 : Matrix (Fin d) (Fin d) ℂ) := by
    simp only [Matrix.mul_assoc]
  rw [e, hu 0, hu 1, Matrix.mul_one, Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp (g 2).2).1

/-! ## The form `det x₀ − det x₁` -/

/-- `det x₀ − det x₁`. -/
def detForm (x : Space 3 d) : ℂ := (block x 0).det - (block x 1).det

/-- `det x₀ − det x₁` is a form of degree `d`. -/
theorem isForm_detForm : IsForm d (detForm (d := d)) := by
  have h : ∀ l : Fin 3, IsForm d (fun x : Space 3 d => (block x l).det) := fun l =>
    (IsForm.det (fun x => block x l) (fun _ => 1) fun r c => isForm_block l r c).of_eq
      (by simp)
  exact (h 0).sub (h 1)

/-- `det x₀ − det x₁` vanishes on every reference state: both terms are `c^d`. -/
theorem detForm_refState (g : Frames 3 d) : detForm (refState g) = 0 := by
  simp only [detForm, block_refState, Matrix.det_smul, det_link, sub_self]

/-- At `ψ₁(1)`, `det x₀ − det x₁ = (−c)^d − c^d = −2c^d` for odd `d`. -/
theorem detForm_revState (hd : Odd d) :
    detForm (revState 0 (1 : Frames 3 d)) = -2 * triScale d ^ d := by
  simp only [detForm, block_revState_zero_one, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, hd.neg_pow]
  ring

/-! ## The form `det[x₀x₁A | B] − det[A | x₂B]` for `d = 3j` -/

/-- `det[x₀x₁A | B] − det[A | x₂B]`, with `A`, `B` the first `j` and the other columns of `I`. -/
def colForm (j : ℕ) (x : Space 3 d) : ℂ :=
  (colSplit j (block x 0 * block x 1) 1).det - (colSplit j 1 (block x 2)).det

/-- `∑_{c < n} (if c < j then a else b) = a j + b (n - j)` for `j ≤ n`. -/
theorem sum_ite_lt {n j : ℕ} (hj : j ≤ n) (a b : ℕ) :
    ∑ c : Fin n, (if (c : ℕ) < j then a else b) = a * j + b * (n - j) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then a else b) n,
    ← Finset.sum_range_add_sum_Ico _ hj]
  congr 1
  · rw [Finset.sum_congr (g := fun _ => a) rfl fun i hi => by simp [Finset.mem_range.mp hi]]
    simp [mul_comm]
  · rw [Finset.sum_congr (g := fun _ => b) rfl
      fun i hi => by simp [not_lt.mpr (Finset.mem_Ico.mp hi).1]]
    simp [mul_comm]

/-- Degree count by columns: `colForm j` has degree `2j` when `d = 3j`. -/
theorem isForm_colForm {j : ℕ} (hdj : d = 3 * j) : IsForm (2 * j) (colForm (d := d) j) := by
  have hj : j ≤ d := by omega
  have h1 : IsForm (2 * j) (fun x : Space 3 d => (colSplit j (block x 0 * block x 1) 1).det) := by
    refine (IsForm.det _ (fun c : Fin d => if (c : ℕ) < j then 2 else 0) fun r c => ?_).of_eq
      (by rw [sum_ite_lt hj]; ring)
    by_cases hc : (c : ℕ) < j
    · simp only [colSplit_apply, hc, ↓reduceIte]
      exact isForm_block_mul 0 1 r c
    · simp only [colSplit_apply, hc, ↓reduceIte]
      exact isForm_const _
  have h2 : IsForm (2 * j) (fun x : Space 3 d => (colSplit j 1 (block x 2)).det) := by
    refine (IsForm.det _ (fun c : Fin d => if (c : ℕ) < j then 0 else 1) fun r c => ?_).of_eq
      (by rw [sum_ite_lt hj]; omega)
    by_cases hc : (c : ℕ) < j
    · simp only [colSplit_apply, hc, ↓reduceIte]
      exact isForm_const _
    · simp only [colSplit_apply, hc, ↓reduceIte]
      exact isForm_block 2 r c
  exact h1.sub h2

/-- `det[x₀x₁A | B] − det[A | x₂B]` vanishes on every reference state: multiplying the first
matrix on the left by `V₂`, of determinant one, gives `[c²A | V₂B]`, and column scaling gives
`c^{2j} det[A | V₂B]` for both terms. -/
theorem colForm_refState {j : ℕ} (hdj : d = 3 * j) (g : Frames 3 d) :
    colForm j (refState g) = 0 := by
  have hj : j ≤ d := by omega
  set c := triScale d
  set V0 := link g 0
  set V1 := link g 1
  set V2 := link g 2
  have hV : V2 * (V0 * V1) = 1 := link_two_mul_link_zero_mul_link_one g
  have hdet2 : V2.det = 1 := det_link g 2
  simp only [colForm, block_refState]
  -- multiply the first matrix on the left by `V₂`, of determinant one
  have e1 : (colSplit j (c • V0 * c • V1) 1).det = (colSplit j ((c * c) • 1) V2).det := by
    calc (colSplit j (c • V0 * c • V1) 1).det
        = V2.det * (colSplit j (c • V0 * c • V1) 1).det := by rw [hdet2, one_mul]
      _ = (V2 * colSplit j (c • V0 * c • V1) 1).det := (Matrix.det_mul _ _).symm
      _ = (colSplit j ((c * c) • 1) V2).det := by
        rw [mul_colSplit, smul_mul_smul_comm, Matrix.mul_smul, hV, Matrix.mul_one]
  rw [e1, det_colSplit_smul_left hj, det_colSplit_smul_right hj]
  have : d - j = 2 * j := by omega
  rw [this]
  ring

/-- At `ψ₁(1)`, `det[x₀x₁A | B] − det[A | x₂B] = (−c²)^j − c^{2j} = −2c^{2j}` for odd `j`. -/
theorem colForm_revState {j : ℕ} (hdj : d = 3 * j) (hj : Odd j) :
    colForm j (revState 0 (1 : Frames 3 d)) = -2 * triScale d ^ (2 * j) := by
  have hjd : j ≤ d := by omega
  set c := triScale d
  simp only [colForm, block_revState_zero_one, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
  have e1 : (-c) • (1 : Matrix (Fin d) (Fin d) ℂ) * c • 1 = (-(c * c)) • 1 := by
    rw [smul_mul_smul_comm, Matrix.mul_one, neg_mul]
  rw [e1, det_colSplit_smul_left hjd, det_colSplit_smul_right hjd, colSplit_one_one,
    Matrix.det_one, hj.neg_pow]
  have : d - j = 2 * j := by omega
  rw [this]
  ring

/-! ## The counting bound -/

/-- Integers `b₀, b₁, b₂` of zero sum, all congruent modulo `3`, one of them nonzero:
`∑|b_ℓ| ≥ 4`, and `∑|b_ℓ| ≥ 6` when `3 ∣ b₀`. -/
theorem abs_sum_bound (b : Fin 3 → ℤ) (hsum : b 0 + b 1 + b 2 = 0)
    (h1 : 3 ∣ b 1 - b 0) (h2 : 3 ∣ b 2 - b 0) (i : Fin 3) (hi : b i ≠ 0) :
    4 ≤ |b 0| + |b 1| + |b 2| ∧ (3 ∣ b 0 → 6 ≤ |b 0| + |b 1| + |b 2|) := by
  obtain ⟨a1, ha1⟩ := h1
  obtain ⟨a2, ha2⟩ := h2
  fin_cases i <;> simp at hi <;>
  rcases abs_cases (b 0) with ⟨e0, _⟩ | ⟨e0, _⟩ <;>
  rcases abs_cases (b 1) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
  rcases abs_cases (b 2) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
  rw [e0, e1, e2] <;> refine ⟨by omega, fun ⟨t, ht⟩ => by omega⟩

/-- Even dimension: no pair of link-count vectors on the triangle has all differences congruent
modulo `d` and an odd difference. -/
theorem triangle_count_even {k : ℕ} (n n' : Fin 3 → ℕ) (hn : ∑ l, n l = k) (hn' : ∑ l, n' l = k)
    (hd : Even d) (hcong : ∀ l l' : Fin 3, ((n l : ℤ) - n' l) ≡ ((n l' : ℤ) - n' l') [ZMOD d])
    (i : Fin 3) (hodd : Odd ((n i : ℤ) - n' i)) : False := by
  obtain ⟨e, rfl⟩ := hd
  simp only [Fin.sum_univ_three] at hn hn'
  have h : ∀ l, ∃ t : ℤ, ((n l : ℤ) - n' l) - ((n i : ℤ) - n' i) = 2 * t := by
    intro l
    obtain ⟨a, ha⟩ := (hcong i l).dvd
    exact ⟨e * a, by push_cast at ha; linear_combination ha⟩
  obtain ⟨t0, h0⟩ := h 0
  obtain ⟨t1, h1⟩ := h 1
  obtain ⟨t2, h2⟩ := h 2
  obtain ⟨r, hr⟩ := hodd
  omega

/-- The lower bound from `note:threshold` for triangles of odd local dimension. -/
theorem triangle_count_bound {k : ℕ} (n n' : Fin 3 → ℕ) (hn : ∑ l, n l = k)
    (hn' : ∑ l, n' l = k)
    (hcong : ∀ l l' : Fin 3, ((n l : ℤ) - n' l) ≡ ((n l' : ℤ) - n' l') [ZMOD d])
    (i : Fin 3) (hodd : Odd ((n i : ℤ) - n' i)) :
    (if 3 ∣ d then 2 * d / 3 else d) ≤ k := by
  simp only [Fin.sum_univ_three] at hn hn'
  set w : Fin 3 → ℤ := fun l => (n l : ℤ) - n' l with hw
  obtain ⟨a1, ha1⟩ := (hcong 0 1).dvd
  obtain ⟨a2, ha2⟩ := (hcong 0 2).dvd
  have hsum : w 0 + w 1 + w 2 = 0 := by simp only [hw]; omega
  -- `3 w_ℓ = d b_ℓ`
  let b : Fin 3 → ℤ := ![-(a1 + a2), 2 * a1 - a2, 2 * a2 - a1]
  have e1 : w 1 - w 0 = d * a1 := ha1
  have e2 : w 2 - w 0 = d * a2 := ha2
  have hb : ∀ l, 3 * w l = d * b l := by
    intro l
    fin_cases l
    · simp only [b, Fin.zero_eta, Matrix.cons_val_zero]
      linear_combination hsum - e1 - e2
    · simp only [b, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination hsum + 2 * e1 - e2
    · simp only [b, Fin.reduceFinMk, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      linear_combination hsum - e1 + 2 * e2
  have hbsum : b 0 + b 1 + b 2 = 0 := by simp [b]; ring
  have hb1 : (3 : ℤ) ∣ b 1 - b 0 := ⟨a1, by simp [b]; ring⟩
  have hb2 : (3 : ℤ) ∣ b 2 - b 0 := ⟨a2, by simp [b]; ring⟩
  have hdpos : (0 : ℤ) < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exfalso
      subst h
      have := hb i
      simp only [Nat.cast_zero, zero_mul] at this
      obtain ⟨r, hr⟩ := hodd
      simp only [hw] at this
      omega
    · exact_mod_cast h
  have hbi : b i ≠ 0 := by
    intro h0
    have := hb i
    rw [h0, mul_zero] at this
    obtain ⟨r, hr⟩ := hodd
    simp only [hw] at this
    omega
  obtain ⟨H4, H6⟩ := abs_sum_bound b hbsum hb1 hb2 i hbi
  -- `3 ∑|w_ℓ| = d ∑|b_ℓ| ≤ 6k`
  have habs : ∀ l, |w l| ≤ n l + n' l := fun l => abs_le.mpr ⟨by simp only [hw]; omega,
    by simp only [hw]; omega⟩
  have hkey : (d : ℤ) * (|b 0| + |b 1| + |b 2|) ≤ 6 * k := by
    have h3 : ∀ l, 3 * |w l| = d * |b l| := fun l => by
      rw [show (3 : ℤ) * |w l| = |3 * w l| by rw [abs_mul]; norm_num, hb l, abs_mul,
        abs_of_pos hdpos]
    have := habs 0
    have := habs 1
    have := habs 2
    have := h3 0
    have := h3 1
    have := h3 2
    have hk : (k : ℤ) = n 0 + n 1 + n 2 := by exact_mod_cast hn.symm
    have hk' : (k : ℤ) = n' 0 + n' 1 + n' 2 := by exact_mod_cast hn'.symm
    linarith
  split_ifs with h3d
  · obtain ⟨j, rfl⟩ := h3d
    have : (3 * j : ℤ) * 4 ≤ 6 * k := by
      have := mul_le_mul_of_nonneg_left H4 hdpos.le
      push_cast at this hkey ⊢
      linarith
    omega
  · have h3b : (3 : ℤ) ∣ b 0 := by
      have hdiv : (3 : ℤ) ∣ d * b 0 := ⟨w 0, (hb 0).symm⟩
      rcases Prime.dvd_or_dvd Int.prime_three hdiv with h | h
      · exact absurd (Int.natCast_dvd_natCast.mp (by exact_mod_cast h)) h3d
      · exact h
    have := mul_le_mul_of_nonneg_left (H6 h3b) hdpos.le
    have : (d : ℤ) * 6 ≤ 6 * k := by linarith
    omega

end QuantumLoops.Count.TriangleK
