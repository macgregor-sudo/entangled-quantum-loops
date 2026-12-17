/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Excess.Max
public import QuantumLoops.Excess.Zero

/-! Nonnegative excess in every orthogonal direction characterizes the two extrema. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Excess

open Challenge.EntangledLoops Measure
open Core (block_ofBlocks block_add block_sub block_smul inner_eq_sum_trace ext_block)

/-- An off-diagonal direction on the first link, mixing the two indices other than k. -/
private def mix (k : Fin 3) : Space 3 3 :=
  ofBlocks ![Matrix.single (k + 1) (k + 2) 1 + Matrix.single (k + 2) (k + 1) 1, 0, 0]

private theorem mix_norm_sq (k : Fin 3) : ‖mix k‖ ^ 2 = 2 := by
  rw [Triangle.norm_sq_eq_sum_blocks]
  fin_cases k <;> norm_num [mix, Matrix.single_apply, Fin.sum_univ_three]

private theorem diag_inner_mix (l : Fin 3 → ℝ) (k : Fin 3) :
    ⟪diagState l, mix k⟫_ℂ = 0 := by
  rw [inner_eq_sum_trace]
  fin_cases k <;>
    norm_num [diagState, mix, Matrix.single_apply, Matrix.diagonal, Matrix.trace,
      Matrix.mul_apply, Fin.sum_univ_three]

private theorem qMap_mix (k : Fin 3) :
    qMap (mix k) = diagState (fun j => if j = k then -1 else 0) := by
  apply ext_block
  intro j
  rw [Triangle.block_qMap]
  fin_cases k <;> fin_cases j <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [mix, diagState, Matrix.single_apply, Matrix.diagonal, Matrix.adjugate_fin_three]

private theorem polar_diag_mix (l : Fin 3 → ℝ) (k : Fin 3) :
    qPolarization (diagState l) (mix k) = (-(l k : ℂ)) • mix k := by
  rw [qPolarization_eq]
  apply ext_block
  intro j
  fin_cases j <;> rw [block_smul, block_smul]
  · change (2 : ℂ) • block (qPolar (diagState l) (mix k)) 0 = _
    rw [block_qPolar_zero]
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [diagState, mix, adjPol, Matrix.adjugate_fin_three, Matrix.diagonal,
        Matrix.single_apply] <;> ring
  · change (2 : ℂ) • block (qPolar (diagState l) (mix k)) 1 = _
    rw [block_qPolar_one]
    simp [diagState, mix, adjPol]
  · change (2 : ℂ) • block (qPolar (diagState l) (mix k)) 2 = _
    rw [block_qPolar_two]
    simp [diagState, mix, adjPol]

private theorem qMap_diagState (l : Fin 3 → ℝ) :
    qMap (diagState l) = diagState (fun k => l (k + 1) * l (k + 2)) := by
  apply ext_block
  intro j
  rw [Triangle.block_qMap]
  fin_cases j <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [diagState, Matrix.diagonal, Matrix.adjugate_fin_three]; ring

private theorem inner_diagState (l m : Fin 3 → ℝ) :
    ⟪diagState l, diagState m⟫_ℂ = (↑(∑ j, l j * m j) : ℂ) := by
  rw [inner_eq_sum_trace]
  simp [diagState, Matrix.diagonal, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]

private theorem excess_diag_mix (l : Fin 3 → ℝ) (k : Fin 3) :
    excess (diagState l) (mix k) = 8 / 45 * (l k ^ 2 - l (k + 1) * l (k + 2)) := by
  rw [excess_eq_fourPoint, fourPoint_eq, polar_diag_mix, norm_smul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, mix_norm_sq, qMap_diagState, qMap_mix, inner_diagState, Complex.ofReal_re,
    sq_abs]
  fin_cases k <;> norm_num [Fin.sum_univ_three] <;> ring

private theorem excess_smul_real (a v : Space 3 3) (c : ℝ) :
    excess a ((c : ℂ) • v) = c ^ 2 * excess a v := by
  rw [excess_eq_fourPoint, excess_eq_fourPoint, fourPoint_eq, fourPoint_eq, Triangle.qMap_smul,
    qPolarization_eq, qPolar_smul_right, smul_comm (2 : ℂ), ← qPolarization_eq, norm_smul,
    inner_smul_right, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

private theorem excess_phase {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3}
    (hg : g ∈ compactE6) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (a v : Space 3 3) :
    excess (ζ • g a) (ζ • g v) = excess a v := by
  rw [excess_eq_fourPoint, excess_eq_fourPoint, fourPoint_phase hg hζ]

private theorem eq_of_min {x y z : ℝ} (hz : 0 < z) (hzx : z ≤ x) (hzy : z ≤ y)
    (h : x * y ≤ z ^ 2) : x = z ∧ y = z := by
  have hy : 0 < y := hz.trans_le hzy
  have h₁ := mul_nonneg (sub_nonneg.mpr hzy) hz.le
  have h₂ := mul_nonneg (sub_nonneg.mpr hzx) hy.le
  have s₁ : (y - z) * z ≤ 0 := by linarith
  have s₂ : (x - z) * y ≤ 0 := by linarith
  exact ⟨le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_left s₂ hy)) hzx,
    le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_left s₁ hz)) hzy⟩

private theorem diag_extreme_at_min {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hzx : z ≤ x) (hzy : z ≤ y)
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1) (h : x * y ≤ z ^ 2) :
    2 / 5 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) = 0 ∨
      2 / 5 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) = 2 / 15 := by
  rcases hz.eq_or_lt with hz0 | hzpos
  · left
    have hxy := le_antisymm (by simpa [← hz0] using h) (mul_nonneg hx hy)
    rcases mul_eq_zero.mp hxy with hx0 | hy0
    · simp [← hz0, hx0]
    · simp [← hz0, hy0]
  · right
    obtain ⟨hxz, hyz⟩ := eq_of_min hzpos hzx hzy h
    rw [hxz, hyz] at hn ⊢
    have hsq : z ^ 2 = 1 / 3 := by linarith
    rw [hsq]
    norm_num

private theorem diag_extreme (l : Fin 3 → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hn : ‖diagState l‖ = 1)
    (h : ∀ k : Fin 3, l (k + 1) * l (k + 2) ≤ l k ^ 2) :
    rDet (diagState l) = 0 ∨ rDet (diagState l) = 2 / 15 := by
  have hs := norm_sq_diagState l
  rw [hn, one_pow] at hs
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ l Finset.univ_nonempty
  have h1 := hk (k + 1) (Finset.mem_univ _)
  have h2 := hk (k + 2) (Finset.mem_univ _)
  have hr := diag_extreme_at_min (hl (k + 1)) (hl (k + 2)) (hl k) h1 h2
    (by fin_cases k <;> simp at * <;> linarith) (h k)
  rw [rDet_diagState]
  fin_cases k <;> simp at hr <;>
    rcases hr with hr | hr <;> first | (left; linarith) | (right; linarith)

private theorem diag_nonnegative_mix {a : Space 3 3} {l : Fin 3 → ℝ}
    {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) (ha : a = ζ • g (diagState l))
    (h : ∀ v : Space 3 3, ‖v‖ = 1 → ⟪a, v⟫_ℂ = 0 → 0 ≤ excess a v) (k : Fin 3) :
    l (k + 1) * l (k + 2) ≤ l k ^ 2 := by
  let c : ℝ := ‖mix k‖⁻¹
  have hn : ‖mix k‖ ≠ 0 := by
    intro hz
    have hh := mix_norm_sq k
    rw [hz] at hh
    norm_num at hh
  have hc : 0 < c ^ 2 := by positivity
  let w := (c : ℂ) • mix k
  have hw : ‖w‖ = 1 := by
    rw [show ‖w‖ = ‖(c : ℂ)‖ * ‖mix k‖ by exact norm_smul _ _,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ c)]
    exact inv_mul_cancel₀ hn
  have hv := h (ζ • g w) (by rwa [norm_phase hζ]) (by
    rw [ha, inner_phase hζ, show w = (c : ℂ) • mix k by rfl, inner_smul_right, diag_inner_mix, mul_zero])
  rw [ha, excess_phase hg hζ, show w = (c : ℂ) • mix k by rfl, excess_smul_real, excess_diag_mix] at hv
  have hh := nonneg_of_mul_nonneg_right hv hc
  linarith

/-- Only the zeros and maximizers have nonnegative excess in every perpendicular unit direction
    (rem:converse). -/
theorem excess_nonnegative_all_iff {a : Space 3 3} (ha : ‖a‖ = 1) :
    (∀ v : Space 3 3, ‖v‖ = 1 → ⟪a, v⟫_ℂ = 0 → 0 ≤ excess a v) ↔
      rDet a = 0 ∨ rDet a = 2 / 15 := by
  constructor
  · intro h
    obtain ⟨ζ, hζ, g, hg, l, hl, hd⟩ := quoted_a a
    change a = ζ • g (diagState l) at hd
    have hn : ‖diagState l‖ = 1 := by rwa [hd, norm_phase hζ] at ha
    rw [hd, rDet_phase hg hζ]
    exact diag_extreme l hl hn (diag_nonnegative_mix hg hζ hd h)
  · rintro (hz | hm) v _ hv
    · rw [rDet_eq_zero_iff] at hz
      rw [excess_eq_fourPoint, fourPoint_eq_of_qMap_eq_zero hz]
      positivity
    · rw [excess_eq_fourPoint, fourPoint_maximizer ha hm hv]
      positivity

theorem excess_nonnegative_all_orthogonal_iff {a : Space 3 3} (ha : ‖a‖ = 1) :
    (∀ v : Space 3 3, ⟪a, v⟫_ℂ = 0 → 0 ≤ excess a v) ↔
      rDet a = 0 ∨ rDet a = 2 / 15 := by
  constructor
  · intro h
    exact (excess_nonnegative_all_iff ha).1 (fun v _ hv => h v hv)
  · rintro (hz | hm) v hv
    · rw [rDet_eq_zero_iff] at hz
      rw [excess_eq_fourPoint, fourPoint_eq_of_qMap_eq_zero hz]
      positivity
    · rw [excess_eq_fourPoint, fourPoint_maximizer ha hm hv]
      positivity

end QuantumLoops.Excess
