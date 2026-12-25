/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Triangle.Q
public import QuantumLoops.Tools.Extend
public import QuantumLoops.Triangle.Space

/-!
# The optimal test on the triangle

`thm:power` and `thm:optimal` (a), including a spanning result using only two reversed links.

* (a) `Π₂₇` is unambiguous (`isUnambiguous_Pi27`) and detects every reversed state `revState i g`
  with probability `16/135` (`detectionProbability_Pi27_revState`); hence `power Π₂₇ = 16/135`
  (`power_Pi27`) and `16/135 ≤ p*(3,3)` (`le_pStar_triangle`). The test `Π₂₇` annihilates `ψ₀(g) ⊗ ψ₀(g)` because `q(ψ₀(g)) = 0`.
* The vectors `q(revState i g)` span `ℂ²⁷`; the reversals of the first two links already do
  (`span_qMap_revState`, `span_qMap_revState_two_links`). The key input is that a linear form on
  `M_d(ℂ)` that is constant on `SU(d)` vanishes (`eq_zero_of_forall_su_eq_const`), proved from the
  polynomial statement `homogeneous_eq_zero_of_su` and the scalar matrices `ω·1`, `ω` a primitive
  `d`-th root of unity.
* (b), (c) `p*(3,3) = 16/135` (`pStar_triangle`), and an unambiguous test of power `16/135` equals
  `Π₂₇` (`eq_Pi27_of_power`). These use `thm:forms`, `W = span of the vectors of the entries of q`
  (`unambSpace 3 3 2 = formSpan qEntries`, `space_eq`). With it `Π_W = Π₂₇`, and for
  `y = revState i g` the vectors `Π₂₇ (y ⊗ y) = (2/5) Q† q(y)` span the range `Q† ℂ²⁷` of `Π₂₇`, so
  the reversal span `L` of `lem:tests` is all of `W`.

## Conventions

Links are indexed by `Fin 3`. For the first-link reversal (`i = 0`), the frame used here has
`g 2 = 1`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Triangle

/-! ## Part (a). Detection on a reversed state -/

/-- `thm:power`: `Π₂₇` is unambiguous. It is a test, and it annihilates
`ψ₀(g) ⊗ ψ₀(g)` because `q(ψ₀(g)) = 0`. -/
theorem isUnambiguous_Pi27 : IsUnambiguous Pi27 :=
  ⟨isTest_Pi27, fun g => (Pi27_tpow_eq_zero_iff _).2 (qMap_refState g)⟩

/-- `thm:power`: `Π₂₇` detects every reversed state `revState i g` with probability `16/135`. -/
theorem detectionProbability_Pi27_revState (g : Frames 3 3) (i : Fin 3) :
    detectionProbability Pi27 (revState i g) = 16 / 135 :=
  rDet_revState i g

/-- The power of `Π₂₇` is `16/135`. -/
theorem power_Pi27 : power Pi27 = 16 / 135 :=
  Core.power_eq_of_forall (by norm_num) fun g i => detectionProbability_Pi27_revState g i

/-- The optimal two-copy power on the triangle is at least `16/135`. -/
theorem le_pStar_triangle : (16 / 135 : ℝ) ≤ pStar 3 3 2 :=
  power_Pi27 ▸ Core.le_pStar isUnambiguous_Pi27

/-! ## The vectors `q(revState i g)` span `ℂ²⁷` -/

/-- A linear form `U ↦ ∑ᵢⱼ conj(Yᵢⱼ) Uᵢⱼ` on `M_d(ℂ)`, `d ≥ 2`, that is constant on `SU(d)` is zero:
`Y = 0`. The constant vanishes because `SU(d)` is stable under the scalar `ω`, a primitive `d`-th
root of unity; a linear form vanishing on `SU(d)` is zero by `homogeneous_eq_zero_of_su`. -/
theorem eq_zero_of_forall_su_eq_const {d : ℕ} (hd : 1 < d) (Y : Matrix (Fin d) (Fin d) ℂ) (c : ℂ)
    (h : ∀ U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ, ∑ i, ∑ j, conj (Y i j) * U i j = c) :
    Y = 0 := by
  -- A primitive `d`-th root of unity `ω`; the scalar `ω • U` lies in `SU(d)` with `U`.
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / d) with hωdef
  have hω : IsPrimitiveRoot ω d := Complex.isPrimitiveRoot_exp d (by omega)
  have hωn : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have hωω : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hωn]; norm_num
  have hmem : ∀ U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ,
      ω • U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ := by
    intro U hU
    rw [Matrix.mem_specialUnitaryGroup_iff] at hU ⊢
    obtain ⟨hU1, hU2⟩ := hU
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff] at hU1 ⊢
      rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, hU1, smul_smul, hωω, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, hω.pow_eq_one, hU2, one_mul]
  -- The constant is zero: `c = φ(ω·1) = ω φ(1) = ω c` and `ω ≠ 1`.
  have hc : c = 0 := by
    have h1 := h 1 (one_mem _)
    have h2 := h (ω • 1) (hmem 1 (one_mem _))
    have h3 : ∑ i, ∑ j, conj (Y i j) * (ω • (1 : Matrix (Fin d) (Fin d) ℂ)) i j =
        ω * ∑ i, ∑ j, conj (Y i j) * (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h3, h1] at h2
    have h4 : (ω - 1) * c = 0 := by rw [sub_mul, h2]; ring
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (hω.ne_one hd))
  subst hc
  -- The linear polynomial `∑ conj(Yᵢⱼ) Xᵢⱼ` vanishes on `SU(d)`, hence is zero (`homogeneous_eq_zero_of_su`).
  let f : MvPolynomial (Fin d × Fin d) ℂ :=
    ∑ p : Fin d × Fin d, MvPolynomial.C (conj (Y p.1 p.2)) * MvPolynomial.X p
  have hf : f.IsHomogeneous 1 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun p _ => ?_
    simpa using (MvPolynomial.isHomogeneous_C _ (conj (Y p.1 p.2))).mul
      (MvPolynomial.isHomogeneous_X ℂ p)
  have heval : ∀ v : Fin d × Fin d → ℂ,
      MvPolynomial.eval v f = ∑ p : Fin d × Fin d, conj (Y p.1 p.2) * v p := by
    intro v; simp [f]
  have hf0 : f = 0 := Tools.Extend.homogeneous_eq_zero_of_su f hf fun U hU => by
    rw [heval, Fintype.sum_prod_type]; exact h U hU
  ext i j
  have := heval (fun p => if p = (i, j) then 1 else 0)
  rw [hf0, map_zero] at this
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  simpa using this.symm

/-- The pairing of `y ∈ ℂ²⁷` with a vector, block by block. -/
theorem inner_eq_sum_blocks (y x : Space 3 3) :
    ⟪y, x⟫_ℂ = ∑ l, ∑ i, ∑ j, conj (block y l i j) * block x l i j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, block]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `thm:power` paired with `y`: `⟪y, q(revState i g)⟫ = (2/9) ∑_{l ≠ i} ⟪yₗ, Uₗ₊₁Uₗ†⟫`. -/
theorem inner_qMap_revState (y : Space 3 3) (i : Fin 3) (g : Frames 3 3) :
    ⟪y, qMap (revState i g)⟫_ℂ = ∑ l, if l = i then 0 else (2 / 9 : ℂ) *
      ∑ a, ∑ b, conj (block y l a b) *
        ((g (l + 1) : Matrix (Fin 3) (Fin 3) ℂ) * star (g l : Matrix (Fin 3) (Fin 3) ℂ)) a b := by
  rw [inner_eq_sum_blocks]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [block_qMap_revState]
  split_ifs
  · simp
  · simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring

/-- The reversals of the first two links span `ℂ²⁷` under `q`. -/
theorem span_qMap_revState_two_links :
    Submodule.span ℂ (Set.range fun g : Frames 3 3 => qMap (revState 0 g)) ⊔
      Submodule.span ℂ (Set.range fun g : Frames 3 3 => qMap (revState 1 g)) = ⊤ := by
  set S := Submodule.span ℂ (Set.range fun g : Frames 3 3 => qMap (revState 0 g)) ⊔
      Submodule.span ℂ (Set.range fun g : Frames 3 3 => qMap (revState 1 g))
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro y hy
  have h0 : ∀ g : Frames 3 3, ⟪y, qMap (revState 0 g)⟫_ℂ = 0 := fun g =>
    (Submodule.inner_right_of_mem_orthogonal
      (le_sup_left (b := Submodule.span ℂ (Set.range fun g : Frames 3 3 => qMap (revState 1 g)))
        (Submodule.subset_span (Set.mem_range_self g))) hy) |> fun h => by rw [← inner_conj_symm, h, map_zero]
  have h1 : ∀ g : Frames 3 3, ⟪y, qMap (revState 1 g)⟫_ℂ = 0 := fun g =>
    (Submodule.inner_right_of_mem_orthogonal
      (le_sup_right (a := Submodule.span ℂ (Set.range fun g : Frames 3 3 => qMap (revState 0 g)))
        (Submodule.subset_span (Set.mem_range_self g))) hy) |> fun h => by rw [← inner_conj_symm, h, map_zero]
  -- Write `φ_Y(U) = ∑ conj(Yᵢⱼ) Uᵢⱼ`.
  let φ : Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ → ℂ :=
    fun Y U => ∑ a, ∑ b, conj (Y a b) * U a b
  -- Link 0 reversed, frames `(U₀, U₁, 1)`: `φ_{y₁}(U₁†) + φ_{y₂}(U₀) = 0`.
  have k0 : ∀ U₀ U₁ : Matrix.specialUnitaryGroup (Fin 3) ℂ,
      φ (block y 1) (star (U₁ : Matrix (Fin 3) (Fin 3) ℂ)) + φ (block y 2) U₀ = 0 := by
    intro U₀ U₁
    have h := h0 ![U₀, U₁, 1]
    rw [inner_qMap_revState, Fin.sum_univ_three] at h
    simp only [φ]
    have h2 : (2 / 9 : ℂ) ≠ 0 := by norm_num
    simp [show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] at h
    simp only [Matrix.star_apply, RCLike.star_def]
    rw [← mul_add] at h
    exact (mul_eq_zero.1 h).resolve_left h2
  -- Link 1 reversed, frames `(1, U₁, 1)`: `φ_{y₀}(U₁) + φ_{y₂}(1) = 0`.
  have k1 : ∀ U₁ : Matrix.specialUnitaryGroup (Fin 3) ℂ,
      φ (block y 0) U₁ + φ (block y 2) 1 = 0 := by
    intro U₁
    have h := h1 ![1, U₁, 1]
    rw [inner_qMap_revState, Fin.sum_univ_three] at h
    simp only [φ]
    simp [show (2 : Fin 3) + 1 = 0 from rfl] at h
    rw [← mul_add] at h
    exact (mul_eq_zero.1 h).resolve_left (by norm_num)
  have hy0 : block y 0 = 0 := eq_zero_of_forall_su_eq_const (by norm_num) _ (-φ (block y 2) 1)
    fun U hU => by have := k1 ⟨U, hU⟩; simp only [φ] at this ⊢; linear_combination this
  have hy2 : block y 2 = 0 := eq_zero_of_forall_su_eq_const (by norm_num) _
    (-φ (block y 1) (star (1 : Matrix (Fin 3) (Fin 3) ℂ)))
    fun U hU => by
      have := k0 ⟨U, hU⟩ 1
      simp only [φ, OneMemClass.coe_one] at this ⊢
      linear_combination this
  have hy1 : block y 1 = 0 := eq_zero_of_forall_su_eq_const (by norm_num) _ (-φ (block y 2) 1)
    fun U hU => by
      have hs : star U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
        rw [Matrix.mem_specialUnitaryGroup_iff] at hU ⊢
        exact ⟨Unitary.star_mem hU.1, by
          rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hU.2, star_one]⟩
      have := k0 1 ⟨star U, hs⟩
      simp only [φ, star_star, OneMemClass.coe_one] at this ⊢
      linear_combination this
  ext ⟨l, a, b⟩
  fin_cases l
  · exact congrFun (congrFun hy0 a) b
  · exact congrFun (congrFun hy1 a) b
  · exact congrFun (congrFun hy2 a) b

/-- Proof of `thm:optimal`: the vectors `q(revState i g)`, over all frames and links, span `ℂ²⁷`. -/
theorem span_qMap_revState :
    Submodule.span ℂ (Set.range fun p : Frames 3 3 × Fin 3 => qMap (revState p.2 p.1)) = ⊤ := by
  rw [eq_top_iff, ← span_qMap_revState_two_links]
  refine sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨g, rfl⟩; exact ⟨(g, 0), rfl⟩
  · rintro _ ⟨g, rfl⟩; exact ⟨(g, 1), rfl⟩

/-! ## The projector and uniqueness -/

/-- `thm:forms`, projector form: `Π_W = Π₂₇` on the triangle. -/
theorem unambProj_eq_Pi27 :
    (unambSpace 3 3 2).starProjection = Pi27 := by
  rw [space_eq]; rfl

/-- The span `L` of the projections `Π_W (y ⊗ y)`, `y = revState i g`, of
`lem:tests` is all of `W` (by `thm:forms`). -/
theorem reversalSpan_eq_unambSpace :
    Loops.reversalSpan 3 3 2 = unambSpace 3 3 2 := by
  refine le_antisymm Loops.reversalSpan_le_unambSpace ?_
  rw [space_eq, formSpan_qEntries, ← range_Qadj]
  rintro _ ⟨y, rfl⟩
  have hy : y ∈ Submodule.span ℂ
      (Set.range fun p : Frames 3 3 × Fin 3 => qMap (revState p.2 p.1)) := by
    rw [span_qMap_revState]; exact Submodule.mem_top
  -- `Q† q(y) = (5/2) Π₂₇ (y ⊗ y)`, `y = revState i g`, lies in `L`; `Q†` is linear.
  refine Submodule.span_induction (p := fun y _ => Qadj y ∈ Loops.reversalSpan 3 3 2)
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨p, rfl⟩
    have h : Qadj (qMap (revState p.2 p.1)) =
        (5 / 2 : ℂ) • (unambSpace 3 3 2).starProjection (tpow 2 (revState p.2 p.1)) := by
      rw [unambProj_eq_Pi27, Pi27_apply, Qlin_tpow, smul_smul]; norm_num
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- `thm:power`: the optimal two-copy power on the triangle is `p*(3,3) = 16/135`. -/
theorem pStar_triangle : pStar 3 3 2 = 16 / 135 := by
  rw [← Loops.power_unambProj, unambProj_eq_Pi27, power_Pi27]

/-- `thm:optimal`: an unambiguous two-copy test of power `16/135` on the triangle is `Π₂₇`. -/
theorem eq_Pi27_of_power (E : Op 3 3 2)
    (hE : IsUnambiguous E) (hp : power E = 16 / 135) : E = Pi27 := by
  have h := Loops.optimum_unique (by norm_num : 0 < 3) (reversalSpan_eq_unambSpace) E hE
  rw [pStar_triangle, unambProj_eq_Pi27] at h
  exact h.1 hp

/-- `thm:optimal` (a): an unambiguous test has power `16/135` iff it is `Π₂₇`. -/
theorem power_eq_iff_eq_Pi27 (E : Op 3 3 2)
    (hE : IsUnambiguous E) : power E = 16 / 135 ↔ E = Pi27 := by
  have h := Loops.optimum_unique (by norm_num : 0 < 3) (reversalSpan_eq_unambSpace) E hE
  rwa [pStar_triangle, unambProj_eq_Pi27] at h

end QuantumLoops.Triangle
