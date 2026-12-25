/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Core.Frames
public import QuantumLoops.Count.TriangleKForms

@[expose] public section
noncomputable section
open scoped Matrix

namespace QuantumLoops.Routes

abbrev RouteMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- The product difference `F − adj B`, where `F` is the product of the first run of blocks and `B`,
written `Ξ` in the paper, is the product of the second run. -/
def routeDifference {d : ℕ} (F B : RouteMatrix d) : RouteMatrix d :=
  F - B.adjugate

/-- The identity of `lem:return` holds for arbitrary matrices, including singular `B`. -/
theorem routeDifference_mul {d : ℕ} (F B : RouteMatrix d) :
    routeDifference F B * B = F * B - B.det • (1 : RouteMatrix d) := by
  rw [routeDifference, sub_mul, Matrix.adjugate_mul]

theorem routeDifference_eq_zero_iff {d : ℕ} (F B : RouteMatrix d) (hB : B.det = 1) :
    routeDifference F B = 0 ↔ F * B = 1 := by
  constructor
  · intro h
    have e := routeDifference_mul F B
    rw [h, zero_mul, hB, one_smul] at e
    exact sub_eq_zero.mp e.symm
  · intro h
    have e := routeDifference_mul F B
    rw [h, hB, one_smul, sub_self] at e
    have hi : B * B.adjugate = 1 := by rw [Matrix.mul_adjugate, hB, one_smul]
    have ee := congrArg (fun M : RouteMatrix d => M * B.adjugate) e
    rwa [Matrix.mul_assoc, hi, Matrix.mul_one, zero_mul] at ee

private theorem prod_scaled_route {d : ℕ} (z : ℂ) (B : List (RouteMatrix d)) :
    (B.map (z • ·)).prod = z ^ B.length • B.prod := by
  induction B with
  | nil => simp
  | cons M B ih =>
    rw [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm, List.length_cons, pow_succ,
      mul_comm (z ^ B.length), List.prod_cons]

theorem scaledRouteDifference {d : ℕ} (z : ℂ) (F B : List (RouteMatrix d)) :
    routeDifference (F.map (z • ·)).prod (B.map (z • ·)).prod =
      z ^ F.length • F.prod - z ^ (B.length * (d - 1)) • B.prod.adjugate := by
  rw [routeDifference, prod_scaled_route, prod_scaled_route, Matrix.adjugate_smul,
    Fintype.card_fin, ← pow_mul]

/-- On a reference tuple, common nontrivial positive scaling preserves the vanishing of the product
difference exactly when the two sides have the same degree. -/
theorem scaledRouteDifference_eq_zero_iff {d : ℕ} {r : ℝ} (hd : 2 ≤ d) (hr : 0 < r) (hr1 : r < 1)
    (F B : List (RouteMatrix d)) (hB : B.prod.det = 1) (hFB : F.prod * B.prod = 1) :
    routeDifference (F.map ((r : ℂ) • ·)).prod (B.map ((r : ℂ) • ·)).prod = 0 ↔
      F.length = B.length * (d - 1) := by
  have hF : F.prod = B.prod.adjugate :=
    sub_eq_zero.mp ((routeDifference_eq_zero_iff F.prod B.prod hB).mpr hFB)
  have hi : B.prod.adjugate * B.prod = 1 := by rw [Matrix.adjugate_mul, hB, one_smul]
  rw [scaledRouteDifference, hF, ← sub_smul]
  constructor
  · intro h
    have hA : B.prod.adjugate ≠ 0 := by
      intro e
      have h1 : (0 : RouteMatrix d) ≠ 1 := by
        let i : Fin d := ⟨0, by omega⟩
        intro he
        have hh := congrFun (congrFun he i) i
        simp at hh
      exact h1 (by simpa [e] using hi)
    have e := sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hA)
    exact (pow_right_injective₀ hr hr1.ne) (by exact_mod_cast e)
  · intro h
    rw [h, sub_self, zero_smul]

/-- The product difference with one block in the first run, at the reference state `p` of the
triangle, compares I/3 and I/81. -/
theorem unequal_identity_triangle :
    routeDifference (((1 : ℂ) / 3) • (1 : RouteMatrix 3))
      ((((1 : ℂ) / 3) • (1 : RouteMatrix 3)) * (((1 : ℂ) / 3) • 1)) =
      ((1 : ℂ) / 3) • (1 : RouteMatrix 3) - ((1 : ℂ) / 81) • 1 := by
  rw [routeDifference, smul_mul_smul_comm, Matrix.one_mul, Matrix.adjugate_smul,
    Matrix.adjugate_one, Fintype.card_fin]
  norm_num

/-- The common normalization on an `m`-link loop preserves the vanishing of a product difference
exactly when both products have the same polynomial degree. -/
theorem normalizedRouteDifference_eq_zero_iff {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    (F B : List (RouteMatrix d)) (hB : B.prod.det = 1) (hFB : F.prod * B.prod = 1) :
    routeDifference (F.map (((Real.sqrt (m * d) : ℂ)⁻¹) • ·)).prod
      (B.map (((Real.sqrt (m * d) : ℂ)⁻¹) • ·)).prod = 0 ↔
      F.length = B.length * (d - 1) := by
  have hmd : 1 < (m : ℝ) * d := by
    have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hs : 1 < Real.sqrt (m * d) := by
    have e := Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) * d by positivity)
    nlinarith [Real.sqrt_nonneg ((m : ℝ) * d)]
  have h := scaledRouteDifference_eq_zero_iff hd (r := (Real.sqrt (m * d))⁻¹)
    (by positivity) (inv_lt_one_of_one_lt₀ hs) F B hB hFB
  push_cast at h
  exact h

/-- A product difference with two blocks in the first run has degree two on both sides on exactly
the two loops of Theorem A. -/
theorem quadratic_cut_iff {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) :
    (m - 2) * (d - 1) = 2 ↔ (m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2) := by
  constructor
  · intro h
    have hm' : m - 2 ≤ 2 :=
      Nat.le_of_dvd (by decide) ⟨d - 1, h.symm⟩
    have hd' : d - 1 ≤ 2 :=
      Nat.le_of_dvd (by decide) ⟨m - 2, by rw [Nat.mul_comm, h]⟩
    have hm4 : m ≤ 4 := by omega
    have hd3 : d ≤ 3 := by omega
    interval_cases m <;> interval_cases d <;> norm_num at *
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide


open Count.TriangleK in
/-- The complementary-minor comparison, the difference of the two complementary column
determinants. -/
def gradedComparison {d : ℕ} (c : ℕ) (F B : RouteMatrix d) : ℂ :=
  (colSplit c F 1).det - (colSplit c 1 B).det

open Count.TriangleK in
/-- The complementary column determinants carry degrees `c * F.length` and
`(d - c) * B.length` under common scaling of the link blocks. -/
theorem gradedComparison_scaled {d c : ℕ} (hc : c ≤ d) (z : ℂ) (F B : List (RouteMatrix d)) :
    gradedComparison c (F.map (z • ·)).prod (B.map (z • ·)).prod =
      z ^ (c * F.length) * (colSplit c F.prod 1).det -
        z ^ ((d - c) * B.length) * (colSplit c 1 B.prod).det := by
  rw [gradedComparison, prod_scaled_route, prod_scaled_route, det_colSplit_smul_left hc,
    det_colSplit_smul_right hc, ← pow_mul, ← pow_mul, Nat.mul_comm F.length, Nat.mul_comm B.length]

open Count.TriangleK in
/-- The complementary-minor comparison without scaling is zero on a reference tuple. -/
theorem gradedComparison_closed {d : ℕ} (c : ℕ) (F B : RouteMatrix d) (hB : B.det = 1)
    (hFB : F * B = 1) : gradedComparison c F B = 0 := by
  have hF : F = B.adjugate := sub_eq_zero.mp ((routeDifference_eq_zero_iff F B hB).mpr hFB)
  have hBF : B * F = 1 := by rw [hF, Matrix.mul_adjugate, hB, one_smul]
  apply sub_eq_zero.mpr
  calc
    (colSplit c F 1).det = (B * colSplit c F 1).det := by rw [Matrix.det_mul, hB, one_mul]
    _ = (colSplit c 1 B).det := by rw [mul_colSplit, hBF, mul_one]

open Count.TriangleK in
/-- Equal complementary degrees preserve the vanishing on reference states of the
complementary-minor comparison under the common normalization of the links. -/
theorem gradedComparison_scaled_closed {d c : ℕ} (hc : c ≤ d) (z : ℂ)
    (F B : List (RouteMatrix d)) (hB : B.prod.det = 1) (hFB : F.prod * B.prod = 1)
    (hdeg : c * F.length = (d - c) * B.length) :
    gradedComparison c (F.map (z • ·)).prod (B.map (z • ·)).prod = 0 := by
  have e : (colSplit c F.prod 1).det = (colSplit c 1 B.prod).det :=
    sub_eq_zero.mp (gradedComparison_closed c _ _ hB hFB)
  rw [gradedComparison_scaled hc, hdeg, e, sub_self]


end QuantumLoops.Routes
