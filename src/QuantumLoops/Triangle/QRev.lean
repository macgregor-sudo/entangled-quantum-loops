/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Core.Copies

/-!
# The map `q` on the reference states and reversed states of the triangle

On the triangle `(m, d) = (3, 3)`, with frames `g = (U₀, U₁, U₂) ∈ SU(3)³` (links indexed from `0`),
the reference state `ψ₀(g)` has blocks `Uₗ Uₗ₊₁†/3`. By `adjugate_link`, `adj(Uₗ Uₗ₊₁†) = Uₗ₊₁ Uₗ†`,
every block of `q(ψ₀(g))` vanishes, while reversing link `i` leaves block `i` of `q` at zero and
replaces every other block `l` by `(2/9) Uₗ₊₁ Uₗ†` (`thm:power`). Each such block has squared
norm `(4/81)·3`, so `‖q(revState i g)‖² = 8/27`. The block law `q(g·x)ₗ = Uₗ₊₁ q(x)ₗ Uₗ†` of the
frame action and the commutation of `q` with the cyclic shift are proved at the level of blocks.

## Main results

* `block_qMap`: block `l` of `q(x)` is `adj xₗ − xₗ₊₁ xₗ₊₂`.
* `qMap_refState`: `q(ψ₀(g)) = 0`.
* `block_qMap_revState` (`thm:power`): block `l` of `q(revState i g)` is `0` for `l = i` and
  `(2/9) Uₗ₊₁ Uₗ†` otherwise; `norm_sq_qMap_revState`: `‖q(revState i g)‖² = 8/27`.
* `block_qMap_frame`: `q` of the vector with blocks `Uₗ xₗ Uₗ₊₁†` has blocks `Uₗ₊₁ q(x)ₗ Uₗ†`.
* `qMap_shift`: `q` commutes with the cyclic shift of blocks.

## Conventions

Links and blocks are indexed by `Fin 3` and read cyclically (`l + 1`, `l + 2`). The
state `revState 0 g` reverses the first link.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Triangle

/-! ## Blocks -/

/-- Block `l` of `q(x)` is `adj xₗ − xₗ₊₁ xₗ₊₂`. -/
theorem block_qMap (x : Space 3 3) (l : Fin 3) :
    block (qMap x) l = (block x l).adjugate - block x (l + 1) * block x (l + 2) := by
  fin_cases l <;> rfl

/-- The squared norm of a vector of `ℂ²⁷` is the sum of the squared moduli of its entries,
block by block. -/
theorem norm_sq_eq_sum_blocks (x : Space 3 3) :
    ‖x‖ ^ 2 = ∑ l, ∑ i, ∑ j, ‖block x l i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-! ## Special unitary matrices -/

section SU

variable (U V : Matrix.specialUnitaryGroup (Fin 3) ℂ)

theorem su_star_mul : star (U : Matrix (Fin 3) (Fin 3) ℂ) * U = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 U.2).1

theorem su_mul_star : (U : Matrix (Fin 3) (Fin 3) ℂ) * star (U : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 U.2).1

theorem su_det : (U : Matrix (Fin 3) (Fin 3) ℂ).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.1 U.2).2

/-- For `U ∈ SU(3)`, `adj U = U†`. -/
theorem su_adjugate : (U : Matrix (Fin 3) (Fin 3) ℂ).adjugate = star (U : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h := Matrix.mul_adjugate (U : Matrix (Fin 3) (Fin 3) ℂ)
  rw [su_det, one_smul] at h
  calc (U : Matrix (Fin 3) (Fin 3) ℂ).adjugate
      = (star (U : Matrix (Fin 3) (Fin 3) ℂ) * U) * (U : Matrix (Fin 3) (Fin 3) ℂ).adjugate := by
        rw [su_star_mul, one_mul]
    _ = star (U : Matrix (Fin 3) (Fin 3) ℂ) := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

/-- For `U ∈ SU(3)`, `adj U† = U`. -/
theorem su_adjugate_star :
    (star (U : Matrix (Fin 3) (Fin 3) ℂ)).adjugate = (U : Matrix (Fin 3) (Fin 3) ℂ) := by
  have := su_adjugate (star U)
  simpa using this

/-- `adj(U V†) = V U†` for `U, V ∈ SU(3)` (`lem:return` for one link). -/
theorem su_adjugate_mul_star :
    ((U : Matrix (Fin 3) (Fin 3) ℂ) * star (V : Matrix (Fin 3) (Fin 3) ℂ)).adjugate =
      (V : Matrix (Fin 3) (Fin 3) ℂ) * star (U : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [Matrix.adjugate_mul_distrib, su_adjugate_star, su_adjugate]

/-- A unitary `3 × 3` matrix has squared Frobenius norm `3`. -/
theorem sum_norm_sq_of_mem_unitaryGroup {W : Matrix (Fin 3) (Fin 3) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) : ∑ i, ∑ j, ‖W i j‖ ^ 2 = (3 : ℝ) := by
  have h := congrArg Matrix.trace (Matrix.mem_unitaryGroup_iff'.1 hW)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  have h3 : ∑ i, ∑ j, star (W j i) * W j i = 3 := by rw [h]; norm_num
  have h' : ((∑ i, ∑ j, ‖W i j‖ ^ 2 : ℝ) : ℂ) = 3 := by
    rw [← h3]
    conv_rhs => rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Complex.conj_mul']
    rfl
  exact_mod_cast h'

end SU

/-! ## Links of the triangle -/

section Links

variable (g : Frames 3 3)

/-- The link block `Uₗ Uₗ₊₁†`. -/
theorem link_eq (l : Fin 3) :
    link g l = (g l : Matrix (Fin 3) (Fin 3) ℂ) * star (g (l + 1) : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [link, finRotate_apply]

/-- `adj(Uₗ Uₗ₊₁†) = Uₗ₊₁ Uₗ†`. -/
theorem adjugate_link (l : Fin 3) :
    (link g l).adjugate =
      (g (l + 1) : Matrix (Fin 3) (Fin 3) ℂ) * star (g l : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [link_eq, su_adjugate_mul_star]

/-- `(Uₗ₊₁ Uₗ₊₂†)(Uₗ₊₂ Uₗ†) = Uₗ₊₁ Uₗ†`: the other two links multiply to the adjugate. -/
theorem link_mul_link (l : Fin 3) :
    link g (l + 1) * link g (l + 2) =
      (g (l + 1) : Matrix (Fin 3) (Fin 3) ℂ) * star (g l : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h3 : l + 2 + 1 = l := by fin_cases l <;> rfl
  have h2 : l + 1 + 1 = l + 2 := by fin_cases l <;> rfl
  rw [link_eq, link_eq, h2, h3, Matrix.mul_assoc, ← Matrix.mul_assoc (star _), su_star_mul,
    Matrix.one_mul]

/-- `Uₗ₊₁ Uₗ†` is unitary. -/
theorem mem_unitaryGroup_link_star (l : Fin 3) :
    (g (l + 1) : Matrix (Fin 3) (Fin 3) ℂ) * star (g l : Matrix (Fin 3) (Fin 3) ℂ) ∈
      Matrix.unitaryGroup (Fin 3) ℂ :=
  Submonoid.mul_mem _ (Matrix.mem_specialUnitaryGroup_iff.1 (g (l + 1)).2).1
    (Unitary.star_mem (Matrix.mem_specialUnitaryGroup_iff.1 (g l).2).1)

end Links

/-! ## `q` on reference states and reversed states -/

/-- The normalization `1/√(md)` of the triangle is `1/3`. -/
theorem triangle_norm_const : ((Real.sqrt ((3 : ℕ) * (3 : ℕ)) : ℂ)⁻¹) = (1 / 3 : ℂ) := by
  have : Real.sqrt ((3 : ℕ) * (3 : ℕ)) = 3 := by
    push_cast; exact Real.sqrt_mul_self (by norm_num)
  rw [this]; push_cast; ring

/-- `q` of a vector with blocks `(c sₗ) Vₗ`, where the link blocks `Vₗ` come from frames:
block `l` is `c² (sₗ² − sₗ₊₁ sₗ₊₂) Uₗ₊₁ Uₗ†`. -/
theorem block_qMap_signed (g : Frames 3 3) (c : ℂ) (s : Fin 3 → ℂ) (l : Fin 3) :
    block (qMap (ofBlocks fun l => (c * s l) • link g l)) l =
      (c ^ 2 * (s l ^ 2 - s (l + 1) * s (l + 2))) •
        ((g (l + 1) : Matrix (Fin 3) (Fin 3) ℂ) * star (g l : Matrix (Fin 3) (Fin 3) ℂ)) := by
  rw [block_qMap]
  simp only [Core.block_ofBlocks, Matrix.adjugate_smul, Fintype.card_fin, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, adjugate_link, link_mul_link]
  rw [← sub_smul]
  congr 1
  ring

/-- The reference state as a vector with signed link blocks. -/
theorem refState_eq_signed (g : Frames 3 3) :
    refState g = ofBlocks fun l => ((1 / 3 : ℂ) * 1) • link g l := by
  rw [refState, triangle_norm_const]
  apply Core.ext_block; intro l
  simp

/-- A reversed state as a vector with signed link blocks. -/
theorem revState_eq_signed (i : Fin 3) (g : Frames 3 3) :
    revState i g = ofBlocks fun l => ((1 / 3 : ℂ) * if l = i then -1 else 1) • link g l := by
  rw [revState, triangle_norm_const]
  apply Core.ext_block; intro l
  by_cases h : l = i <;> simp [h]

/-- The reference states lie in the zero set of `q`: `q(ψ₀(g)) = 0`. -/
theorem qMap_refState (g : Frames 3 3) : qMap (refState g) = 0 := by
  apply Core.ext_block; intro l
  rw [refState_eq_signed, block_qMap_signed]
  simp

/-- `thm:power`: block `l` of `q(revState i g)` is `0` for `l = i` and `(2/9) Uₗ₊₁ Uₗ†` otherwise.
For `i = 0` this is `q(revState 0 g) = (2/9)(0, U₂U₁†, U₀U₂†)` with indices starting at zero. -/
theorem block_qMap_revState (i : Fin 3) (g : Frames 3 3) (l : Fin 3) :
    block (qMap (revState i g)) l =
      if l = i then 0 else
        (2 / 9 : ℂ) • ((g (l + 1) : Matrix (Fin 3) (Fin 3) ℂ) *
          star (g l : Matrix (Fin 3) (Fin 3) ℂ)) := by
  rw [revState_eq_signed, block_qMap_signed]
  have key : ∀ l i : Fin 3, ((1 / 3 : ℂ) ^ 2 * ((if l = i then (-1 : ℂ) else 1) ^ 2 -
      (if l + 1 = i then (-1 : ℂ) else 1) * (if l + 2 = i then (-1 : ℂ) else 1))) =
      if l = i then 0 else 2 / 9 := by
    intro l i
    fin_cases l <;> fin_cases i <;> norm_num
  rw [key]
  split_ifs <;> simp

/-- `thm:power` for the reversal of the first link, as a vector:
`q(revState 0 g) = (2/9)(0, U₂U₁†, U₀U₂†)` with frames indexed from `0`. -/
theorem qMap_revState_zero (g : Frames 3 3) :
    qMap (revState 0 g) = (2 / 9 : ℂ) • ofBlocks ![0,
      (g 2 : Matrix (Fin 3) (Fin 3) ℂ) * star (g 1 : Matrix (Fin 3) (Fin 3) ℂ),
      (g 0 : Matrix (Fin 3) (Fin 3) ℂ) * star (g 2 : Matrix (Fin 3) (Fin 3) ℂ)] := by
  apply Core.ext_block; intro l
  rw [block_qMap_revState]
  fin_cases l <;> simp

/-- `‖q(revState i g)‖² = 2 · (2/9)² · 3 = 8/27`. -/
theorem norm_sq_qMap_revState (i : Fin 3) (g : Frames 3 3) :
    ‖qMap (revState i g)‖ ^ 2 = 8 / 27 := by
  rw [norm_sq_eq_sum_blocks]
  have hb : ∀ l : Fin 3, ∑ a, ∑ b, ‖block (qMap (revState i g)) l a b‖ ^ 2 =
      if l = i then 0 else 4 / 27 := by
    intro l
    rw [block_qMap_revState]
    split_ifs
    · simp
    · simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
      rw [sum_norm_sq_of_mem_unitaryGroup (mem_unitaryGroup_link_star g l)]
      norm_num
  rw [Finset.sum_congr rfl fun l _ => hb l]
  fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

/-! ## Covariance of `q` -/

/-- The frame law of `q`: if `y` has blocks `Uₗ xₗ Uₗ₊₁†` for frames `(Uₗ) ∈ SU(3)³`, then `q(y)` has
blocks `Uₗ₊₁ q(x)ₗ Uₗ†`. So `q(g·x)` is the contragredient frame change of `q(x)`. -/
theorem block_qMap_frame (g : Frames 3 3) (x : Space 3 3) (l : Fin 3) :
    block (qMap (ofBlocks fun l => (g l : Matrix (Fin 3) (Fin 3) ℂ) * block x l *
        star (g (l + 1) : Matrix (Fin 3) (Fin 3) ℂ))) l =
      (g (l + 1) : Matrix (Fin 3) (Fin 3) ℂ) * block (qMap x) l *
        star (g l : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h3 : l + 2 + 1 = l := by fin_cases l <;> rfl
  have h2 : l + 1 + 1 = l + 2 := by fin_cases l <;> rfl
  rw [block_qMap, block_qMap]
  simp only [Core.block_ofBlocks, Matrix.adjugate_mul_distrib, su_adjugate, su_adjugate_star, h2, h3]
  simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
  congr 2
  rw [← Matrix.mul_assoc (star _) (g (l + 2) : Matrix (Fin 3) (Fin 3) ℂ), su_star_mul,
    Matrix.one_mul]

/-- `q` commutes with the cyclic shift of blocks `(σx)ₗ = xₗ₊₁`. -/
theorem qMap_shift (x : Space 3 3) :
    qMap (ofBlocks fun l => block x (l + 1)) = ofBlocks fun l => block (qMap x) (l + 1) := by
  apply Core.ext_block; intro l
  fin_cases l <;> rfl

end QuantumLoops.Triangle
