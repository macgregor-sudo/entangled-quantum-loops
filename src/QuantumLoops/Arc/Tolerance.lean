/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Square.Arc
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Independent frame determinants in a common open arc

Only the unit-circle part of the open ambient set matters for unitary determinants. At each
interior frame the polynomial argument applies to sufficiently small independent site phases.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix Topology InnerProductSpace

open Challenge.EntangledLoops QuantumLoops.Core QuantumLoops.Loops QuantumLoops.Square

namespace QuantumLoops.Arc

/-- Each site's determinant lies in the prescribed set. -/
def determinantFrames {m d : ℕ} (A : Set ℂ) : Set (UFrames m d) :=
  {g | ∀ l, (g l : Matrix (Fin d) (Fin d) ℂ).det ∈ A}

private theorem annihilates_at_interior {n d k : ℕ} {A : Set ℂ} (hA : IsOpen A)
    (E : Op (n + 1) d k)
    (hE : ∀ g ∈ determinantFrames A, E (tpow k (refStateU g)) = 0)
    (i : Fin (n + 1)) (g : UFrames (n + 1) d) (hg : g ∈ determinantFrames A) :
    E (tpow k (revStateU i g)) = 0 := by
  let c : ℂ := ((Real.sqrt ((n + 1) * d) : ℂ)⁻¹)
  let a : Space (n + 1) d := c • ofBlocks (fun l => if l = i then 0 else linkU g l)
  let b : Space (n + 1) d := c • ofBlocks (fun l => if l = i then linkU g l else 0)
  have hrev : revStateU i g = a + (-1 : ℂ) • b := by
    ext ⟨l, r, s⟩
    simp only [revStateU, a, b, c, ofBlocks, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  let z (t : ℝ) : ℂ := Complex.exp (((t / (n + 1) : ℝ) : ℂ) * Complex.I)
  have hzn (t : ℝ) : ‖z t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hzg (t : ℝ) : z t ≠ 0 := Complex.exp_ne_zero _
  have hz0 : z 0 = 1 := by simp [z]
  have hzc : Continuous z := by fun_prop
  let shift (t : ℝ) : UFrames (n + 1) d := fun l =>
    ⟨z t ^ arcExponent i l • (g l : Matrix (Fin d) (Fin d) ℂ),
      smul_mem_unitaryGroup_of_norm (by simp [norm_pow, hzn t]) (g l).2⟩
  let angles : Set ℝ :=
    ⋂ l : Fin (n + 1), (fun t => (z t ^ arcExponent i l) ^ d *
      (g l : Matrix (Fin d) (Fin d) ℂ).det) ⁻¹' A
  have hOpen : IsOpen angles := by
    apply isOpen_iInter_of_finite
    intro l
    exact hA.preimage (by fun_prop)
  have hZero : 0 ∈ angles := by
    simpa [angles, hz0, determinantFrames] using hg
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hZero)
  have key : ∀ w ∈ (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Ioo 0 (min ε Real.pi),
      E (tpow k (a + w • b)) = 0 := by
    rintro _ ⟨t, ht, rfl⟩
    have hsmall : t ∈ angles := by
      apply hBall
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_left _ _)
    have hshift : shift t ∈ determinantFrames A := by
      intro l
      have h := Set.mem_iInter.mp hsmall l
      simpa [shift, Matrix.det_smul, Fintype.card_fin] using h
    have hstar : star (z t) = (z t)⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hzn t]
      simp
    have hzm : z t ^ (n + 1) = Complex.exp (t * Complex.I) := by
      change Complex.exp (((t / (n + 1) : ℝ) : ℂ) * Complex.I) ^ (n + 1) = _
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    have hlink (l : Fin (n + 1)) :
        linkU (shift t) l =
          (if l = i then (z t)⁻¹ * z t ^ (n + 1) else (z t)⁻¹) • linkU g l := by
      simp only [linkU, shift]
      rw [star_smul, smul_mul_smul_comm, star_pow, hstar, arcExponent_scalar i l (hzg t)]
    have href : refStateU (shift t) = (z t)⁻¹ • (a + z t ^ (n + 1) • b) := by
      ext ⟨l, r, s⟩
      simp only [refStateU, hlink, a, b, c, ofBlocks, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.smul_apply]
      split_ifs <;> simp only [Matrix.zero_apply] <;> push_cast <;> ring
    have h := hE (shift t) hshift
    rw [href, tpow_smul, map_smul, hzm] at h
    exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (inv_ne_zero (hzg t)))
  rw [hrev]
  exact apply_tpow_eq_zero_of_infinite E a b (infinite_arc hε) key (-1)

private theorem continuous_reversed_tpow {m d k : ℕ} (i : Fin m) :
    Continuous (fun g : UFrames m d => tpow k (revStateU i g)) := by
  have hc (p : Idx m d) : Continuous (fun g : UFrames m d => revStateU i g p) := by
    rcases p with ⟨l, a, b⟩
    have hsite (j : Fin m) :
        Continuous (fun g : UFrames m d => (g j : Matrix (Fin d) (Fin d) ℂ)) :=
      continuous_subtype_val.comp (continuous_apply j)
    have hlink : Continuous (fun g : UFrames m d => linkU g l a b) :=
      ((hsite l).matrix_mul (hsite (finRotate m l)).matrix_conjTranspose).matrix_elem a b
    change Continuous (fun g : UFrames m d => ((Real.sqrt (m * d) : ℂ)⁻¹) *
      (if l = i then -linkU g l else linkU g l) a b)
    by_cases h : l = i
    · subst l
      simp only [↓reduceIte, Matrix.neg_apply]
      exact Continuous.mul continuous_const hlink.neg
    · simp only [h, ↓reduceIte]
      fun_prop
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => continuous_finsetProd _ fun l _ => hc (j l))

/-- For an open arc, a positive test vanishing on the enlarged reference states (those with frames
in `determinantFrames A`) vanishes on the reversed states, including limits of enlarged frames. A
common scalar shift places all special unitary frames in the arc without changing their link
matrices. -/
theorem determinantArc_tolerance {n d k : ℕ} (hd : 0 < d) {A : Set ℂ} (hA : IsOpen A)
    (hPhase : ∃ u ∈ A, ‖u‖ = 1) (E : Op (n + 1) d k) (hpos : 0 ≤ E)
    (hE : ∀ g ∈ determinantFrames A, detectionProbability E (refStateU g) = 0) :
    (∀ (i : Fin (n + 1)) (g : Frames (n + 1) d), detectionProbability E (revState i g) = 0) ∧
    (∀ (i : Fin (n + 1)) (g : UFrames (n + 1) d), g ∈ closure (determinantFrames A) →
      detectionProbability E (revStateU i g) = 0) := by
  have hAnn (g : UFrames (n + 1) d) (hg : g ∈ determinantFrames A) :
      E (tpow k (refStateU g)) = 0 := (apply_tpow_eq_zero_iff hpos _).mpr (hE g hg)
  have hCl (i : Fin (n + 1)) (g : UFrames (n + 1) d) (hg : g ∈ closure (determinantFrames A)) :
      detectionProbability E (revStateU i g) = 0 := by
    apply (apply_tpow_eq_zero_iff hpos _).mp
    have hClosed : IsClosed {f : UFrames (n + 1) d | E (tpow k (revStateU i f)) = 0} :=
      isClosed_eq (E.continuous.comp (continuous_reversed_tpow i)) continuous_const
    apply (closure_minimal ?_ hClosed) hg
    exact fun f hf => annihilates_at_interior hA E hAnn i f hf
  refine ⟨?_, hCl⟩
  intro i g
  obtain ⟨u, hu, hnu⟩ := hPhase
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq u hd
  have hnc : ‖c‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg c) hd.ne').mp
    rwa [← norm_pow, hc]
  let gU : UFrames (n + 1) d := fun l =>
    ⟨c • (g l : Matrix (Fin d) (Fin d) ℂ),
      smul_mem_unitaryGroup_of_norm hnc (Matrix.mem_specialUnitaryGroup_iff.mp (g l).2).1⟩
  have hgU : gU ∈ determinantFrames A := by
    intro l
    simpa [gU, Matrix.det_smul, hc, (Matrix.mem_specialUnitaryGroup_iff.mp (g l).2).2] using hu
  have hlink (l : Fin (n + 1)) : linkU gU l = link g l := by
    simp only [linkU, gU, link]
    rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hnc]
    simp
  have hrev : revStateU i gU = revState i g := by simp [revStateU, revState, hlink]
  rw [← hrev]
  exact hCl i gU (subset_closure hgU)

end QuantumLoops.Arc
