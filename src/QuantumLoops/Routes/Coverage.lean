/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Main.Holonomy
public import QuantumLoops.Main.Classification
public import QuantumLoops.Count.Threshold
public import QuantumLoops.Count.Diamond
public import QuantumLoops.Square.Optimal
public import QuantumLoops.Triangle.Unique

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

open Challenge.EntangledLoops QuantumLoops.Core

namespace QuantumLoops.Routes

/-- On every loop, the largest unambiguous projector has constant detection probability on reversed
states. -/
theorem projector_reversal {m d k : ℕ} (hm : 3 ≤ m) (g : Frames m d) (i : Fin m) :
    detectionProbability (unambSpace m d k).starProjection (revState i g) = pStar m d k := by
  rw [Loops.detectionProbability_unambProj_revState (by omega), Loops.pStar_eq (by omega)]

/-- The two optimal probabilities have the common expression in `thm:power`. -/
theorem exceptional_power (m d : ℕ) (h : (m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2)) :
    pStar m d 2 = 16 / ((m : ℝ)^2 * d * (d + 2)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Triangle.pStar_triangle]
    norm_num
  · rw [Square.pStar_eq_one_eighth]
    norm_num

/-- Detection probability of every optimal test of the triangle for special unitary links of any
product. -/
theorem triangle_wilson (V : Fin 3 → Matrix.specialUnitaryGroup (Fin 3) ℂ) (E : Op 3 3 2)
    (hE : IsUnambiguous E) (hp : power E = pStar 3 3 2) :
    detectionProbability E (loopState V) = 4 / 45 * (1 - wilson V) := by
  rw [Triangle.pStar_triangle] at hp
  rw [(Triangle.power_eq_iff_eq_Pi27 E hE).mp hp]
  exact Main.holonomy.1 V

/-- Detection probability of every optimal test of the square for special unitary links of any
product. -/
theorem square_wilson (V : Fin 4 → Matrix.specialUnitaryGroup (Fin 2) ℂ) (E : Op 4 2 2)
    (hE : IsUnambiguous E) (hp : power E = pStar 4 2 2) :
    detectionProbability E (loopState V) = 1 / 16 * (1 - wilson V) := by
  rw [Square.pStar_eq_one_eighth] at hp
  obtain ⟨h1, h2⟩ := (Square.power_eq_one_eighth_iff E hE).mp hp
  exact Main.holonomy.2.1 V E h1 h2

/-- In the remaining dimensions, every unambiguous two-copy test gives zero on
special-unitary links of arbitrary product. -/
theorem nonexceptional_wilson {m d : ℕ} (hm : 3 ≤ m)
    (hmd : ¬ ((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2)))
    (V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ) (E : Op m d 2)
    (hE : IsUnambiguous E) : detectionProbability E (loopState V) = 0 := by
  simp [detectionProbability, Main.holonomy.2.2 m d hm hmd V E hE]

/-- The zero one-copy test is the only unambiguous one-copy test. -/
theorem one_copy_zero_test {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    {E : Op m d 1} (hE : IsUnambiguous E) : E = 0 := by
  have e := (Loops.isUnambiguous_iff E).mp hE
  rw [Count.unambSpace_one_eq_bot hm hd, Submodule.starProjection_bot] at e
  exact le_antisymm e.2 hE.1.1

/-- The projectors `Π₂₇` on the triangle and `Π₈` on the square attain the optimal probability on
every reversed state. -/
theorem exceptional_reversal_probability :
    (∀ (g : Frames 3 3) i, detectionProbability Pi27 (revState i g) = pStar 3 3 2) ∧
    (∀ (g : Frames 4 2) i, detectionProbability Pi8 (revState i g) = pStar 4 2 2) := by
  exact ⟨fun g i => (Triangle.detectionProbability_Pi27_revState g i).trans
      Triangle.pStar_triangle.symm,
    fun g i => (Square.detectionProbability_Pi8_revState i g).trans
      Square.pStar_eq_one_eighth.symm⟩


/-- Six qutrit links require precisely three copies for positive power. -/
theorem six_qutrit_copies {k : ℕ} : 0 < pStar 6 3 k ↔ 3 ≤ k := by
  rw [Count.pStar_pos_iff_threshold (by decide) (by decide)]
  norm_num [Nat.odd_iff]
  omega


/-- The square's projector interval exactly describes all optimal tests, including unambiguity. -/
theorem square_optimal_iff (E : Op 4 2 2) :
    IsUnambiguous E ∧ power E = pStar 4 2 2 ↔ Pi8 ≤ E ∧ E ≤ Pi11 := by
  rw [Square.pStar_eq_one_eighth]
  constructor
  · rintro ⟨hE, hp⟩
    exact (Square.power_eq_one_eighth_iff E hE).mp hp
  · rintro ⟨h8, h11⟩
    have hL : (Loops.reversalSpan 4 2 2).starProjection ≤ E := by
      rw [Square.reversalSpan_eq_formSpan_forms8]
      exact h8
    have hW : E ≤ (unambSpace 4 2 2).starProjection := by
      rw [Square.unambProj_eq_Pi11]
      exact h11
    have hE := Loops.isUnambiguous_of_le_of_le hL hW
    exact ⟨hE, (Square.power_eq_one_eighth_iff E hE).mpr ⟨h8, h11⟩⟩


/-- In a reference state, the pair occupies each link with probability `1/m`. -/
theorem refState_link_weight {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (g : Frames m d) (l : Fin m) : frob (block (refState g) l) = 1 / (m : ℝ) := by
  have hU := (Matrix.mem_specialUnitaryGroup_iff.mp (link_mem_specialUnitaryGroup g l)).1
  have hnorm : frob (link g l) = (d : ℝ) := Count.sum_norm_sq_of_mem_unitaryGroup hU
  have hfrob (z : ℂ) (B : Matrix (Fin d) (Fin d) ℂ) :
      frob (z • B) = ‖z‖ ^ 2 * frob B := by
    simp [frob, mul_pow, Finset.mul_sum]
  rw [refState, block_smul, block_ofBlocks, hfrob, hnorm,
    norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  have hmd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp


end QuantumLoops.Routes
