/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Loops.Criterion
public import QuantumLoops.Triangle.QMono
public import QuantumLoops.Triangle.QRev

/-!
# The test `Π₂₇` of the triangle

`def:routes:test`, the triangle route map, `thm:optimal`, `thm:power` and the rank of the triangle test of the
paper. The statement file defines `Π₂₇` (`Pi27`) as the orthogonal projector onto the span of the
vectors of `Sym² ℂ²⁷` representing the 27 entries of `q`. The vectors `qVec p` of
`QuantumLoops.Triangle.QMono` represent these entries and are pairwise orthogonal with squared norm
`5/2` (`QQ† = (5/2)·1`). This file expresses `Π₂₇` using `Q`:

* `Π₂₇ = (2/5) Q†Q` (`Pi27_apply`, `Pi27_eq`), with `Q` the linear map with `Q(x ⊗ x) = q(x)`;
  equivalently `⟪v, Π₂₇ v'⟫ = (2/5)⟪Qv, Qv'⟫` (`inner_Pi27`, the rank of the triangle test);
* `Π₂₇` has rank `27`, range `Q† ℂ²⁷` and kernel `ker Q` (`range_Pi27`, `ker_Pi27`,
  `finrank_formSpan_qEntries`);
* its detection probability is `r(x) = (2/5)‖q(x)‖²` (`rDet_eq`) and its pairings on pure squares are
  `⟪x ⊗ x, Π₂₇ y ⊗ y⟫ = (2/5)⟪q(x), q(y)⟫` (`inner_tpow_Pi27_tpow`);
* a unit vector is coherent iff `q(x) = 0` (`isCoherent_iff`);
* `r(ψᵢ(g)) = 16/135` and `r(ψ₀(g)) = 0` (`rDet_revState`, `rDet_refState`);
* `q` is covariant under the frame action and the cyclic shift (`block_qMap_frameAction`,
  `qMap_shiftMap`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Triangle

/-- The Gram matrix of the `qVec p` in the form used by the detection formulas of `Core`. -/
theorem inner_qVec_qVec' (p p' : Idx 3 3) :
    ⟪qVec p, qVec p'⟫_ℂ = if p = p' then (((5 / 2 : ℝ)) : ℂ) else 0 := by
  rw [inner_qVec_qVec]; push_cast; rfl

/-! ## Span, rank, test -/

/-- The span of the vectors representing the entries of `q` is the span of the `qVec p`. -/
theorem formSpan_qEntries : formSpan qEntries = Submodule.span ℂ (Set.range qVec) :=
  Core.formSpan_eq_span qEntries qVec represents_qVec

/-- `thm:optimal`: `Π₂₇` has rank `27`. -/
theorem finrank_formSpan_qEntries : Module.finrank ℂ (formSpan qEntries) = 27 := by
  rw [Core.finrank_formSpan qEntries qVec represents_qVec linearIndependent_qVec]
  rfl

/-- `Π₂₇` is a test. -/
theorem isTest_Pi27 : IsTest Pi27 := Core.isTest_formProj qEntries

/-! ## The operator formula `Π₂₇ = (2/5) Q†Q` -/

/-- `thm:optimal`: `Π₂₇ v = (2/5) Q†Q v` for every `v`. -/
theorem Pi27_apply (v : Copies 3 3 2) : Pi27 v = (2 / 5 : ℂ) • Qadj (Qlin v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [formSpan_qEntries, ← range_Qadj]
    exact Submodule.smul_mem _ _ ⟨_, rfl⟩
  · intro w hw
    rw [formSpan_qEntries] at hw
    -- it suffices to test against the generators `qVec p`
    refine Submodule.span_induction (p := fun w _ => ⟪v - (2 / 5 : ℂ) • Qadj (Qlin v), w⟫_ℂ = 0)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨p, rfl⟩
      rw [← inner_conj_symm]
      have h : ⟪qVec p, v - (2 / 5 : ℂ) • Qadj (Qlin v)⟫_ℂ = 0 := by
        rw [inner_sub_right, inner_smul_right, ← Qlin_apply, ← Qlin_apply, Qlin_Qadj]
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
      rw [h, map_zero]
    · simp
    · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]

/-- Operator form of the rank-27 projector in `thm:optimal` (a). `Π₂₇ = (2/5) Q†Q`. -/
theorem Pi27_eq :
    (Pi27 : Copies 3 3 2 →ₗ[ℂ] Copies 3 3 2) = (2 / 5 : ℂ) • (LinearMap.adjoint Qlin ∘ₗ Qlin) := by
  ext1 v
  rw [adjoint_Qlin]
  exact Pi27_apply v

/-- The rank of the triangle test: `⟪v, Π₂₇ v'⟫ = (2/5)⟪Qv, Qv'⟫` for all `v, v'`, where `Q` is the linear map with
`Q(x ⊗ x) = q(x)` (`Qlin_tpow`) and `Q((x ⊗ y + y ⊗ x)/2) = (q(x + y) − q(x) − q(y))/2`
(`Qlin_symTensor`). -/
theorem inner_Pi27 (v v' : Copies 3 3 2) :
    ⟪v, Pi27 v'⟫_ℂ = (2 / 5 : ℂ) * ⟪Qlin v, Qlin v'⟫_ℂ := by
  rw [Pi27_apply, inner_smul_right, ← inner_conj_symm, inner_Qadj_left, inner_conj_symm]

/-- `thm:optimal`: the range of `Π₂₇` is `Q† ℂ²⁷`. -/
theorem range_Pi27 :
    LinearMap.range (Pi27 : Copies 3 3 2 →ₗ[ℂ] Copies 3 3 2) = LinearMap.range (LinearMap.adjoint Qlin) := by
  rw [adjoint_Qlin, range_Qadj, ← formSpan_qEntries]
  exact Submodule.range_starProjection _

/-- `thm:optimal`: the kernel of `Π₂₇` is `ker Q`. -/
theorem ker_Pi27 :
    LinearMap.ker (Pi27 : Copies 3 3 2 →ₗ[ℂ] Copies 3 3 2) = LinearMap.ker Qlin := by
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Pi27_apply]
  constructor
  · intro h
    have h' : Qadj (Qlin v) = Qadj 0 := by
      rw [map_zero]
      exact (smul_eq_zero.1 h).resolve_left (by norm_num)
    exact Qadj_injective h'
  · intro h; rw [h, map_zero, smul_zero]

/-! ## Detection probability -/

/-- `thm:optimal`: the detection probability of `Π₂₇` is `r(x) = (2/5)‖q(x)‖²`. -/
theorem rDet_eq (x : Space 3 3) : rDet x = 2 / 5 * ‖qMap x‖ ^ 2 := by
  rw [rDet, Pi27, Core.detectionProbability_formProj_const qEntries qVec represents_qVec (5 / 2)
    (by norm_num) inner_qVec_qVec' x, EuclideanSpace.norm_sq_eq]
  simp only [qEntries]
  norm_num

/-- The pairings of `Π₂₇` on pure squares: `⟪x ⊗ x, Π₂₇ (y ⊗ y)⟫ = (2/5)⟪q(x), q(y)⟫`. -/
theorem inner_tpow_Pi27_tpow (x y : Space 3 3) :
    ⟪tpow 2 x, Pi27 (tpow 2 y)⟫_ℂ = (2 / 5 : ℂ) * ⟪qMap x, qMap y⟫_ℂ := by
  rw [inner_Pi27, Qlin_tpow, Qlin_tpow]

/-- `Π₂₇` annihilates `x ⊗ x` exactly when `q(x) = 0`. -/
theorem Pi27_tpow_eq_zero_iff (x : Space 3 3) : Pi27 (tpow 2 x) = 0 ↔ qMap x = 0 := by
  rw [Core.apply_tpow_eq_zero_iff isTest_Pi27.1, ← rDet, rDet_eq]
  constructor
  · intro h
    have : ‖qMap x‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 this)
  · intro h; rw [h, norm_zero]; norm_num

/-- The coherent states of `Π₂₇` are the unit vectors in the zero set of `q`. -/
theorem isCoherent_iff (x : Space 3 3) : IsCoherent x ↔ ‖x‖ = 1 ∧ qMap x = 0 := by
  rw [IsCoherent, Pi27_tpow_eq_zero_iff]

/-! ## Reference states and reversed loops -/

/-- `Π₂₇` detects no reference state: `r(ψ₀(g)) = 0`. -/
theorem rDet_refState (g : Frames 3 3) : rDet (refState g) = 0 := by
  rw [rDet_eq, qMap_refState]; simp

/-- `thm:power`, numerical clause: `r(ψᵢ(g)) = 16/135` for every frame and every link. -/
theorem rDet_revState (i : Fin 3) (g : Frames 3 3) : rDet (revState i g) = 16 / 135 := by
  rw [rDet_eq, norm_sq_qMap_revState]; norm_num

/-! ## Covariance -/

/-- The frame law of `q`: block `l` of `q(g·x)` is `Uₗ₊₁ q(x)ₗ Uₗ†`. -/
theorem block_qMap_frameAction (g : Frames 3 3) (x : Space 3 3) (l : Fin 3) :
    block (qMap (Core.frameAction g x)) l =
      (g (l + 1) : Matrix (Fin 3) (Fin 3) ℂ) * block (qMap x) l *
        star (g l : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hx : Core.frameAction g x = ofBlocks fun l => (g l : Matrix (Fin 3) (Fin 3) ℂ) *
      block x l * star (g (l + 1) : Matrix (Fin 3) (Fin 3) ℂ) := by
    apply Core.ext_block; intro l
    rw [Core.block_frameAction, finRotate_apply, Core.block_ofBlocks]
  rw [hx, block_qMap_frame]

/-- `q` commutes with the cyclic shift: `q(σx) = σ q(x)`. -/
theorem qMap_shiftMap (x : Space 3 3) : qMap (Core.shiftMap x) = Core.shiftMap (qMap x) := by
  have hs : ∀ y : Space 3 3, Core.shiftMap y = ofBlocks fun l => block y (l + 1) := by
    intro y
    apply Core.ext_block; intro l
    rw [Core.block_shiftMap, finRotate_apply, Core.block_ofBlocks]
  rw [hs, hs, qMap_shift]

end QuantumLoops.Triangle
