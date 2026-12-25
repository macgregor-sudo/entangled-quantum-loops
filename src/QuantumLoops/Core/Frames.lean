/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Core.Copies
public import QuantumLoops.Tools.PolarFamily

/-!
# Frames, their action, reference states and the products of two runs

The frame group `G = SU(d)^m` acts on `H = M_d(ℂ)^m` by `g · x = (U₁x₁U₂†, …, U_m x_m U₁†)`
(`eq:routes:frames`), unitarily, and on `k` copies by the tensor power of this action. The
reference state and the reversed states are the images of those at the identity frame. This file
also states `lem:closed` (reference states are the normalized tuples of special unitary link
blocks with product `I`, and the same with `U(d)`), the equality in `lem:return` of the
two terms of a product difference on a reference tuple, the cyclic shift of the links, and the norms
of these states.

## Main definitions

* `frameAction g : Space m d ≃ₗᵢ[ℂ] Space m d`, the frame action;
  `copiesAction k g = (g·)^{⊗k}` on `Copies m d k`.
* `shiftMap : Space m d ≃ₗᵢ[ℂ] Space m d`, `(σx)_ℓ = x_{ℓ+1}`.
* `UFrames`, `linkU`, `refStateU`: frames in `U(d)^m`.

## Main results

* `frameAction_refState`, `frameAction_revState`, `revState_eq_frameAction`:
  `g·(revState i h) = revState i (gh)`.
* `copiesAction_tpow`: `(g·)^{⊗k} x^{⊗k} = (g·x)^{⊗k}`.
* `shiftMap_refState`, `shiftMap_revState`: the shift sends `ψ₀(g)` to `ψ₀(g ∘ rot)` and
  `revState i g` to `revState (i−1) (g ∘ rot)`.
* `refState_iff_links`, `refStateU_iff_links` (`lem:closed`).
* `inner_tpow_refState_eq_zero_iff`: a form vanishes on all reference states iff it vanishes on
  every tuple of special unitary link blocks with product `I`.
* `path_prod_eq_adjugate`, `prod_two_eq_adjugate` (`lem:return`).
* `norm_refState`, `norm_revState`, `norm_loopState`.

## Conventions

Links are indexed by `Fin m`. Link `l` joins site `l` to `finRotate m l`. Products of
link blocks are `(List.ofFn V).prod = V 0 * V 1 * ⋯ * V (m−1)`. Products along the loop are
computed in the groups `SU(d)` and `U(d)`, where telescoping and the inverse are available, and
transported to matrices by the coercion; on `SU(d)` the inverse is the adjugate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Core

variable {m d : ℕ}

/-! ## Blocks, the block inner product and telescoping products -/

/-- A vector whose blocks are unitary matrices has norm `√(md)`. -/
private theorem norm_ofBlocks_of_unitary (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hB : ∀ l, (B l)ᴴ * B l = 1) : ‖ofBlocks B‖ = Real.sqrt (m * d) := by
  rw [@norm_eq_sqrt_re_inner ℂ, Core.inner_eq_sum_trace]
  simp [hB, Matrix.trace_one]

/-- The normalized vector `(√(md))⁻¹ (B₁, …, B_m)` with unitary blocks has norm `1` if `md > 0`. -/
private theorem norm_smul_ofBlocks_of_unitary (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hB : ∀ l, (B l)ᴴ * B l = 1) :
    ‖((Real.sqrt (m * d) : ℂ)⁻¹) • ofBlocks B‖ = (Real.sqrt (m * d))⁻¹ * Real.sqrt (m * d) := by
  rw [norm_smul, norm_ofBlocks_of_unitary B hB, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

private theorem sqrt_inv_mul_self_eq_one (hm : 0 < m) (hd : 0 < d) :
    (Real.sqrt (m * d))⁻¹ * Real.sqrt (m * d) = 1 := by
  have : (0 : ℝ) < m * d := by positivity
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr this).ne'

private theorem sqrt_inv_mul_self_le_one : (Real.sqrt (m * d))⁻¹ * Real.sqrt (m * d) ≤ 1 := by
  rcases eq_or_ne (Real.sqrt (m * d)) 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ h]

/-- A special unitary matrix satisfies `U† U = 1`. -/
theorem su_conjTranspose_mul_self (U : Matrix.specialUnitaryGroup (Fin d) ℂ) :
    (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * U = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2.1

/-- A special unitary matrix satisfies `U U† = 1`. -/
theorem su_mul_star_self (U : Matrix.specialUnitaryGroup (Fin d) ℂ) :
    (U : Matrix (Fin d) (Fin d) ℂ) * star (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2.1

/-- A special unitary matrix satisfies `U† U = 1` (with `star`). -/
theorem su_star_mul_self (U : Matrix.specialUnitaryGroup (Fin d) ℂ) :
    star (U : Matrix (Fin d) (Fin d) ℂ) * U = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2.1

/-- On the special unitary group the inverse is the adjugate: `adj U = U⁻¹ = U†`. -/
private theorem su_adjugate (U : Matrix.specialUnitaryGroup (Fin d) ℂ) :
    (U : Matrix (Fin d) (Fin d) ℂ).adjugate = ((U⁻¹ : Matrix.specialUnitaryGroup (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ) := by
  have hdet : (U : Matrix (Fin d) (Fin d) ℂ).det = 1 := U.2.2
  have h1 : (U : Matrix (Fin d) (Fin d) ℂ).adjugate * U = 1 := by
    rw [Matrix.adjugate_mul, hdet, one_smul]
  calc (U : Matrix (Fin d) (Fin d) ℂ).adjugate
      = (U : Matrix (Fin d) (Fin d) ℂ).adjugate * (U * star (U : Matrix (Fin d) (Fin d) ℂ)) := by
        rw [su_mul_star_self, Matrix.mul_one]
    _ = star (U : Matrix (Fin d) (Fin d) ℂ) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    _ = _ := rfl

/-- The frame built from a loop with product `1`: `g_ℓ = (V₀⋯V_{ℓ−1})⁻¹` has link elements
`g_ℓ g_{ℓ+1}⁻¹ = V_ℓ`. -/
private theorem link_of_prefix {G : Type*} [Group G] (m : ℕ) (V : Fin m → G)
    (hV : (List.ofFn V).prod = 1) (l : Fin m) :
    (((List.ofFn V).take l).prod)⁻¹ * ((((List.ofFn V).take (finRotate m l)).prod)⁻¹)⁻¹ = V l := by
  cases m with
  | zero => exact l.elim0
  | succ n =>
    rw [inv_inv]
    rcases Fin.eq_castSucc_or_eq_last l with ⟨i, rfl⟩ | rfl
    · rw [Tools.PolarFamily.finRotate_castSucc', Fin.val_succ, Fin.val_castSucc, List.prod_take_succ _ _ (by simp),
        List.getElem_ofFn, ← mul_assoc, inv_mul_cancel, one_mul]
      rfl
    · rw [finRotate_last, Fin.val_zero, List.take_zero, List.prod_nil, mul_one]
      have h := List.prod_take_mul_prod_drop (List.ofFn V) n
      rw [hV] at h
      have hd : (List.ofFn V).drop n = [V (Fin.last n)] := by
        rw [List.ofFn_succ', List.concat_eq_append, List.drop_left' (by simp)]
      rw [hd, List.prod_singleton] at h
      rw [Fin.val_last, inv_eq_iff_mul_eq_one, h]

/-! ## The frame action -/

/-- The action of a frame `g = (U_ℓ)` on `H`: `(g·x)_ℓ = U_ℓ x_ℓ U_{ℓ+1}†`. It is a
unitary operator of `H`. -/
def frameAction (g : Frames m d) : Space m d ≃ₗᵢ[ℂ] Space m d where
  toFun x := ofBlocks fun l =>
    (g l : Matrix (Fin d) (Fin d) ℂ) * block x l * star (g (finRotate m l) : Matrix (Fin d) (Fin d) ℂ)
  invFun x := ofBlocks fun l =>
    star (g l : Matrix (Fin d) (Fin d) ℂ) * block x l * (g (finRotate m l) : Matrix (Fin d) (Fin d) ℂ)
  map_add' x y := by
    apply Core.ext_block; intro l
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by
    apply Core.ext_block; intro l
    simp
  left_inv x := by
    apply Core.ext_block; intro l
    simp only [Core.block_ofBlocks]
    rw [show star (g l : Matrix (Fin d) (Fin d) ℂ) *
          ((g l : Matrix (Fin d) (Fin d) ℂ) * block x l *
            star (g (finRotate m l) : Matrix (Fin d) (Fin d) ℂ)) *
          (g (finRotate m l) : Matrix (Fin d) (Fin d) ℂ) =
        (star (g l : Matrix (Fin d) (Fin d) ℂ) * g l) * block x l *
          (star (g (finRotate m l) : Matrix (Fin d) (Fin d) ℂ) * g (finRotate m l)) by
        simp only [Matrix.mul_assoc]]
    rw [su_star_mul_self, su_star_mul_self, Matrix.one_mul, Matrix.mul_one]
  right_inv x := by
    apply Core.ext_block; intro l
    simp only [Core.block_ofBlocks]
    rw [show (g l : Matrix (Fin d) (Fin d) ℂ) *
          (star (g l : Matrix (Fin d) (Fin d) ℂ) * block x l *
            (g (finRotate m l) : Matrix (Fin d) (Fin d) ℂ)) *
          star (g (finRotate m l) : Matrix (Fin d) (Fin d) ℂ) =
        ((g l : Matrix (Fin d) (Fin d) ℂ) * star (g l : Matrix (Fin d) (Fin d) ℂ)) * block x l *
          ((g (finRotate m l) : Matrix (Fin d) (Fin d) ℂ) *
            star (g (finRotate m l) : Matrix (Fin d) (Fin d) ℂ)) by
        simp only [Matrix.mul_assoc]]
    rw [su_mul_star_self, su_mul_star_self, Matrix.one_mul, Matrix.mul_one]
  norm_map' x := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, Core.inner_eq_sum_trace,
      Core.inner_eq_sum_trace x x]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Core.block_ofBlocks]
    set U := (g l : Matrix (Fin d) (Fin d) ℂ)
    set W := (g (finRotate m l) : Matrix (Fin d) (Fin d) ℂ)
    have hU : Uᴴ * U = 1 := su_conjTranspose_mul_self _
    have hW : Wᴴ * W = 1 := su_conjTranspose_mul_self _
    rw [Matrix.star_eq_conjTranspose W, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    rw [show W * ((block x l)ᴴ * Uᴴ) * (U * block x l * Wᴴ) =
        W * ((block x l)ᴴ * (Uᴴ * U) * block x l) * Wᴴ by simp only [Matrix.mul_assoc], hU,
      Matrix.mul_one, Matrix.trace_mul_cycle, hW, Matrix.one_mul]

/-- The blocks of `g·x`: `(g·x)_ℓ = U_ℓ x_ℓ U_{ℓ+1}†`. -/
theorem block_frameAction (g : Frames m d) (x : Space m d) (l : Fin m) :
    block (frameAction g x) l =
      (g l : Matrix (Fin d) (Fin d) ℂ) * block x l * star (g (finRotate m l) : Matrix (Fin d) (Fin d) ℂ) :=
  rfl

/-- The identity frame acts trivially. -/
theorem frameAction_one (x : Space m d) : frameAction (1 : Frames m d) x = x := by
  apply Core.ext_block; intro l
  simp [block_frameAction]

/-- The action is a group action: `(gh)·x = g·(h·x)`. -/
theorem frameAction_mul (g h : Frames m d) (x : Space m d) :
    frameAction (g * h) x = frameAction g (frameAction h x) := by
  apply Core.ext_block; intro l
  simp [block_frameAction, Matrix.mul_assoc, star_mul]

/-- `g·ψ₀(h) = ψ₀(gh)`. -/
theorem frameAction_refState (g h : Frames m d) : frameAction g (refState h) = refState (g * h) := by
  unfold refState
  rw [LinearIsometryEquiv.map_smul]
  congr 1
  apply Core.ext_block; intro l
  simp [block_frameAction, link, Matrix.mul_assoc, star_mul]

/-- `g·(revState i h) = revState i (gh)`. -/
theorem frameAction_revState (g h : Frames m d) (i : Fin m) :
    frameAction g (revState i h) = revState i (g * h) := by
  unfold revState
  rw [LinearIsometryEquiv.map_smul]
  congr 1
  apply Core.ext_block; intro l
  simp only [block_frameAction, Core.block_ofBlocks]
  split_ifs <;> simp [link, Matrix.mul_assoc, star_mul]

/-- `ψ₀(g) = g·ψ₀(1)`. -/
theorem refState_eq_frameAction (g : Frames m d) : refState g = frameAction g (refState 1) := by
  rw [frameAction_refState, mul_one]

/-- `revState i g = g·(revState i 1)`. -/
theorem revState_eq_frameAction (i : Fin m) (g : Frames m d) :
    revState i g = frameAction g (revState i 1) := by
  rw [frameAction_revState, mul_one]

/-- The `k`-th tensor power of a unitary operator of `H` is unitary. -/
theorem tmap_mem_unitary (k : ℕ) (e : Space m d ≃ₗᵢ[ℂ] Space m d) :
    tmap k e.toLinearMap ∈ unitary (Op m d k) := by
  have hl : LinearMap.adjoint e.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by
    rw [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
    ext x; simp
  have hr : e.toLinearMap ∘ₗ LinearMap.adjoint e.toLinearMap = LinearMap.id := by
    rw [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
    ext x; simp
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_tmap,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← tmap_comp,
    ← tmap_comp, hl, hr, tmap_id]
  exact ⟨rfl, rfl⟩

/-- The frame action on `k` copies, `(g·)^{⊗k}`. -/
def copiesAction (k : ℕ) (g : Frames m d) : Op m d k := tmap k (frameAction g).toLinearMap

/-- `(g·)^{⊗k} x^{⊗k} = (g·x)^{⊗k}`. -/
theorem copiesAction_tpow (k : ℕ) (g : Frames m d) (x : Space m d) :
    copiesAction k g (tpow k x) = tpow k (frameAction g x) :=
  tmap_tpow k _ x

/-- The action on `k` copies is unitary. -/
theorem copiesAction_mem_unitary (k : ℕ) (g : Frames m d) : copiesAction k g ∈ unitary (Op m d k) :=
  tmap_mem_unitary k (frameAction g)

/-- The action on `k` copies is a group action. -/
theorem copiesAction_mul (k : ℕ) (g h : Frames m d) :
    copiesAction k (g * h) = copiesAction k g ∘L copiesAction k h := by
  unfold copiesAction
  rw [← tmap_comp]
  congr 1
  ext x
  simp [frameAction_mul]

/-! ## The cyclic shift of the links -/

/-- The cyclic shift `(σx)_ℓ = x_{ℓ+1}`, a unitary operator of `H`. -/
def shiftMap : Space m d ≃ₗᵢ[ℂ] Space m d where
  toFun x := ofBlocks fun l => block x (finRotate m l)
  invFun x := ofBlocks fun l => block x ((finRotate m).symm l)
  map_add' x y := by
    apply Core.ext_block; intro l
    simp
  map_smul' c x := by
    apply Core.ext_block; intro l
    simp
  left_inv x := by
    apply Core.ext_block; intro l
    simp only [Core.block_ofBlocks, Equiv.apply_symm_apply]
  right_inv x := by
    apply Core.ext_block; intro l
    simp only [Core.block_ofBlocks, Equiv.symm_apply_apply]
  norm_map' x := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, Core.inner_eq_sum_trace,
      Core.inner_eq_sum_trace x x]
    simp only [Core.block_ofBlocks]
    rw [Equiv.sum_comp (finRotate m) (fun l => ((block x l)ᴴ * block x l).trace)]

/-- The blocks of `σx`. -/
theorem block_shiftMap (x : Space m d) (l : Fin m) :
    block (shiftMap x) l = block x (finRotate m l) := rfl

/-- The shift sends `ψ₀(g)` to the reference state `ψ₀(g ∘ rot)`. -/
theorem shiftMap_refState (g : Frames m d) : shiftMap (refState g) = refState (g ∘ finRotate m) := by
  unfold refState
  rw [LinearIsometryEquiv.map_smul]
  congr 1

/-- The shift sends `revState i g` to `revState (i−1) (g ∘ rot)` (cyclically). -/
theorem shiftMap_revState (i : Fin m) (g : Frames m d) :
    shiftMap (revState i g) = revState ((finRotate m).symm i) (g ∘ finRotate m) := by
  unfold revState
  rw [LinearIsometryEquiv.map_smul]
  congr 1
  apply Core.ext_block; intro l
  simp only [block_shiftMap, Core.block_ofBlocks, Equiv.eq_symm_apply]
  rfl

/-- The shift on `k` copies. -/
def copiesShift (k : ℕ) : Op m d k := tmap k (shiftMap : Space m d ≃ₗᵢ[ℂ] Space m d).toLinearMap

/-- `σ^{⊗k} x^{⊗k} = (σx)^{⊗k}`. -/
theorem copiesShift_tpow (k : ℕ) (x : Space m d) :
    copiesShift k (tpow k x) = tpow k (shiftMap x) :=
  tmap_tpow k _ x

/-- The shift on `k` copies is unitary. -/
theorem copiesShift_mem_unitary (k : ℕ) : copiesShift (m := m) (d := d) k ∈ unitary (Op m d k) :=
  tmap_mem_unitary k shiftMap

/-! ## Reference states (`lem:closed`) -/

/-- Link blocks are special unitary. -/
theorem link_mem_specialUnitaryGroup (g : Frames m d) (l : Fin m) :
    link g l ∈ Matrix.specialUnitaryGroup (Fin d) ℂ :=
  (g l * star (g (finRotate m l))).2

/-- The link blocks of a frame have product `I`: `(U₁U₂†)(U₂U₃†)⋯(U_mU₁†) = I`. -/
theorem prod_link (g : Frames m d) : (List.ofFn (link g)).prod = 1 := by
  have h := Tools.PolarFamily.prod_ofFn_mul_inv_finRotate g
  calc (List.ofFn (link g)).prod
      = ((List.ofFn fun l => g l * (g (finRotate m l))⁻¹).map Subtype.val).prod := by
        rw [List.map_ofFn]; rfl
    _ = ((List.ofFn fun l => g l * (g (finRotate m l))⁻¹).prod :
          Matrix.specialUnitaryGroup (Fin d) ℂ) := by rw [Submonoid.coe_list_prod]
    _ = 1 := by rw [h]; rfl

/-- `lem:closed`: the reference states are exactly the vectors `(V₁, …, V_m)/√(md)` with
`V_ℓ ∈ SU(d)` and `V₁V₂⋯V_m = I` (`loopState V`). -/
theorem refState_iff_links (x : Space m d) :
    (∃ g : Frames m d, x = refState g) ↔
      ∃ V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ,
        (List.ofFn fun l => (V l : Matrix (Fin d) (Fin d) ℂ)).prod = 1 ∧ x = loopState V := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨fun l => ⟨link g l, link_mem_specialUnitaryGroup g l⟩, prod_link g, rfl⟩
  · rintro ⟨V, hV, rfl⟩
    -- the frame `g_ℓ = (V₀⋯V_{ℓ−1})⁻¹` has link blocks `V_ℓ`
    have hV' : (List.ofFn V).prod = 1 :=
      Subtype.ext (by rw [Submonoid.coe_list_prod, List.map_ofFn]; exact hV)
    refine ⟨fun l => (((List.ofFn V).take l).prod)⁻¹, ?_⟩
    unfold refState loopState
    congr 1
    apply Core.ext_block; intro l
    simp only [Core.block_ofBlocks, link]
    exact (congrArg Subtype.val (link_of_prefix m V hV' l)).symm

/-- Frames in `U(d)^m`. -/
abbrev UFrames (m d : ℕ) := Fin m → Matrix.unitaryGroup (Fin d) ℂ

/-- Link block `U_ℓ U_{ℓ+1}†` of unitary frames. -/
def linkU (g : UFrames m d) (l : Fin m) : Matrix (Fin d) (Fin d) ℂ :=
  (g l : Matrix (Fin d) (Fin d) ℂ) * star (g (finRotate m l) : Matrix (Fin d) (Fin d) ℂ)

/-- The state `(U₁U₂†, …, U_mU₁†)/√(md)` for frames in `U(d)^m`. -/
def refStateU (g : UFrames m d) : Space m d :=
  ((Real.sqrt (m * d) : ℂ)⁻¹) • ofBlocks (linkU g)

/-- `lem:closed`, unitary form: the states `refStateU g` are exactly the vectors
`(V₁, …, V_m)/√(md)` with `V_ℓ ∈ U(d)` and `V₁V₂⋯V_m = I`. -/
theorem refStateU_iff_links (x : Space m d) :
    (∃ g : UFrames m d, x = refStateU g) ↔
      ∃ V : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
        (List.ofFn fun l => (V l : Matrix (Fin d) (Fin d) ℂ)).prod = 1 ∧
          x = ((Real.sqrt (m * d) : ℂ)⁻¹) • ofBlocks (fun l => (V l : Matrix (Fin d) (Fin d) ℂ)) := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun l => g l * (g (finRotate m l))⁻¹, ?_, rfl⟩
    have h := Tools.PolarFamily.prod_ofFn_mul_inv_finRotate g
    calc (List.ofFn fun l => ((g l * (g (finRotate m l))⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ)).prod
        = ((List.ofFn fun l => g l * (g (finRotate m l))⁻¹).map Subtype.val).prod := by
          rw [List.map_ofFn]; rfl
      _ = ((List.ofFn fun l => g l * (g (finRotate m l))⁻¹).prod :
            Matrix.unitaryGroup (Fin d) ℂ) := by rw [Submonoid.coe_list_prod]
      _ = 1 := by rw [h]; rfl
  · rintro ⟨V, hV, rfl⟩
    have hV' : (List.ofFn V).prod = 1 :=
      Subtype.ext (by rw [Submonoid.coe_list_prod, List.map_ofFn]; exact hV)
    refine ⟨fun l => (((List.ofFn V).take l).prod)⁻¹, ?_⟩
    unfold refStateU
    congr 1
    apply Core.ext_block; intro l
    simp only [Core.block_ofBlocks, linkU]
    exact (congrArg Subtype.val (link_of_prefix m V hV' l)).symm

/-- A degree-`k` form `x ↦ ⟪v, x^{⊗k}⟫` vanishes on every reference state if and only if it vanishes
at every tuple `(V₁, …, V_m)` of special unitary matrices with `V₁⋯V_m = I` (`refState_iff_links`
and homogeneity; no normalization). -/
theorem inner_tpow_refState_eq_zero_iff (k : ℕ) (v : Copies m d k) :
    (∀ g : Frames m d, ⟪v, tpow k (refState g)⟫_ℂ = 0) ↔
      ∀ V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ,
        (List.ofFn fun l => (V l : Matrix (Fin d) (Fin d) ℂ)).prod = 1 →
          ⟪v, tpow k (ofBlocks fun l => (V l : Matrix (Fin d) (Fin d) ℂ))⟫_ℂ = 0 := by
  constructor
  · intro h V hV
    obtain ⟨g, hg⟩ := (refState_iff_links (loopState V)).mpr ⟨V, hV, rfl⟩
    have h1 := h g
    rw [← hg, loopState, tpow_smul, inner_smul_right] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · -- the normalization vanishes, so `md = 0` and `H = 0`
      have hc := (pow_eq_zero_iff'.mp h2).1
      have hsq : Real.sqrt (m * d) = 0 := Complex.ofReal_eq_zero.mp (inv_eq_zero.mp hc)
      have hmd : (m : ℝ) * d ≤ 0 := Real.sqrt_eq_zero'.mp hsq
      have hmd' : m * d = 0 := by
        have : ((m * d : ℕ) : ℝ) ≤ 0 := by push_cast; exact hmd
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      have hsub : ∀ y z : Space m d, y = z := by
        intro y z
        ext ⟨l, i, j⟩
        rcases Nat.mul_eq_zero.mp hmd' with hm | hd
        · subst hm; exact l.elim0
        · subst hd; exact i.elim0
      rw [hsub (ofBlocks _) (refState g)]
      exact h g
    · exact h2
  · intro h g
    unfold refState
    rw [tpow_smul, inner_smul_right]
    have h0 : ⟪v, tpow k (ofBlocks (link g))⟫_ℂ = 0 :=
      h (fun l => ⟨link g l, link_mem_specialUnitaryGroup g l⟩) (prod_link g)
    rw [h0, mul_zero]

/-! ## The two terms of a product difference on a reference tuple (`lem:return`) -/

/-- `lem:return`, for a split into two runs: for special unitary link blocks with product `I`, after
any cyclic rotation of the loop, the product along the first `j` links is the adjugate of the
product along the remaining links. -/
theorem path_prod_eq_adjugate (V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ)
    (hV : (List.ofFn fun l => (V l : Matrix (Fin d) (Fin d) ℂ)).prod = 1) (s j : ℕ) :
    (((List.ofFn fun l => (V l : Matrix (Fin d) (Fin d) ℂ)).rotate s).take j).prod =
      (((List.ofFn fun l => (V l : Matrix (Fin d) (Fin d) ℂ)).rotate s).drop j).prod.adjugate := by
  -- work in the group `SU(d)`, where the adjugate is the inverse
  have hmap : (List.ofFn fun l => (V l : Matrix (Fin d) (Fin d) ℂ)) = (List.ofFn V).map Subtype.val :=
    (List.map_ofFn ..).symm
  have hL : (List.ofFn V).prod = 1 :=
    Subtype.ext (by rw [Submonoid.coe_list_prod, ← hmap]; exact hV)
  rw [hmap, ← List.map_rotate, ← List.map_take, ← List.map_drop, ← Submonoid.coe_list_prod,
    ← Submonoid.coe_list_prod, su_adjugate]
  congr 1
  have hR := List.prod_rotate_eq_one_of_prod_eq_one hL s
  rw [← List.prod_take_mul_prod_drop _ j] at hR
  exact eq_inv_of_mul_eq_one_left hR

/-- `lem:return`: `V₁V₂ = adj(V₃V₄⋯V_m)` for special unitary link blocks with product `I`. -/
theorem prod_two_eq_adjugate (hm : 2 ≤ m) (V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ)
    (hV : (List.ofFn fun l => (V l : Matrix (Fin d) (Fin d) ℂ)).prod = 1) :
    (V ⟨0, by omega⟩ : Matrix (Fin d) (Fin d) ℂ) * (V ⟨1, by omega⟩ : Matrix (Fin d) (Fin d) ℂ) =
      ((List.ofFn fun l => (V l : Matrix (Fin d) (Fin d) ℂ)).drop 2).prod.adjugate := by
  have h := path_prod_eq_adjugate V hV 0 2
  simp only [List.rotate_zero] at h
  rw [← h]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  simp [List.ofFn_succ]

/-! ## Norms of the states -/

/-- The reference state is a unit vector. -/
theorem norm_refState (hm : 0 < m) (hd : 0 < d) (g : Frames m d) : ‖refState g‖ = 1 := by
  rw [refState, norm_smul_ofBlocks_of_unitary (link g)
    (fun l => su_conjTranspose_mul_self (g l * star (g (finRotate m l)))),
    sqrt_inv_mul_self_eq_one hm hd]

/-- The blocks `±U_ℓU_{ℓ+1}†` of a reversed state are unitary. -/
private theorem revState_blocks_unitary (i : Fin m) (g : Frames m d) (l : Fin m) :
    (if l = i then -link g l else link g l)ᴴ * (if l = i then -link g l else link g l) = 1 := by
  have h : (link g l)ᴴ * link g l = 1 := su_conjTranspose_mul_self (g l * star (g (finRotate m l)))
  split_ifs
  · rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, h]
  · exact h

/-- The reversed states are unit vectors. -/
theorem norm_revState (hm : 0 < m) (hd : 0 < d) (i : Fin m) (g : Frames m d) :
    ‖revState i g‖ = 1 := by
  rw [revState, norm_smul_ofBlocks_of_unitary _ (revState_blocks_unitary i g),
    sqrt_inv_mul_self_eq_one hm hd]

/-- A state with special unitary links is a unit vector. -/
theorem norm_loopState (hm : 0 < m) (hd : 0 < d) (V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ) :
    ‖loopState V‖ = 1 := by
  rw [loopState, norm_smul_ofBlocks_of_unitary _ (fun l => su_conjTranspose_mul_self (V l)),
    sqrt_inv_mul_self_eq_one hm hd]

/-- Without hypotheses on `m, d`, reversed states have norm at most one (they are `0` when
`md = 0`). -/
theorem norm_revState_le_one (i : Fin m) (g : Frames m d) : ‖revState i g‖ ≤ 1 := by
  rw [revState, norm_smul_ofBlocks_of_unitary _ (revState_blocks_unitary i g)]
  exact sqrt_inv_mul_self_le_one

/-- Reference states have norm at most one. -/
theorem norm_refState_le_one (g : Frames m d) : ‖refState g‖ ≤ 1 := by
  rw [refState, norm_smul_ofBlocks_of_unitary (link g)
    (fun l => su_conjTranspose_mul_self (g l * star (g (finRotate m l))))]
  exact sqrt_inv_mul_self_le_one

end QuantumLoops.Core
