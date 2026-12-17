/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Triangle.QRev
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The cubic `N` and its gradient `q`

In the notation of `prop:cubic`, with `N(x) = det X + det Y + det Z − tr(XYZ)` and the
bilinear form `B(a, b) = ∑ₗ tr(aₗ bₗ)` on `ℂ²⁷ = M₃(ℂ)³`, the map `q` is the gradient of `N` for `B`:
along a line, `N(x + t y) = N(x) + t B(q(x), y) + t² B(q(y), x) + t³ N(y)`, so the derivative of
`t ↦ N(x + t y)` at `0` is `B(q(x), y)`. Since `B` is nondegenerate, an invertible linear map `g`
with `N ∘ g = N` satisfies `B(q(gx), ga) = B(q(x), a)` for every `a`, hence maps the zero set of `q`
onto itself; so does every nonzero scalar, since `q(cx) = c² q(x)`.

## Main results

* `Ncubic_add_smul`, `Ncubic_add`: the cubic along a line and the expansion of `N(x + y)`.
* `hasDerivAt_Ncubic`: `d/dt N(x + t y)|_{t=0} = B(q(x), y)`.
* `bPair_qMap_map`: `B(q(gx), ga) = B(q(x), a)` for `g` preserving `N`.
* `qMap_map_eq_zero_iff`, `image_zeroSet_of_N` (the cubic and its symmetries), and `qMap_smul`,
  `image_zeroSet_smul` for nonzero scalars.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Triangle

/-- The bilinear form `B(a, b) = ∑ₗ tr(aₗ bₗ)` on `ℂ²⁷ = M₃(ℂ)³`. -/
def bPair (a b : Space 3 3) : ℂ := ∑ l, (block a l * block b l).trace

/-- The zero set `{x : q(x) = 0}` of `q`. -/
def zeroSet : Set (Space 3 3) := {x | qMap x = 0}

theorem bPair_zero_left (b : Space 3 3) : bPair 0 b = 0 := by
  simp [bPair]

/-- `B(w, e_{(l, j, i)}) = w_{(l, i, j)}`: `B` is nondegenerate. -/
theorem bPair_single (w : Space 3 3) (l i j : Fin 3) :
    bPair w (EuclideanSpace.single (l, j, i) 1) = w (l, i, j) := by
  simp only [bPair, Matrix.trace, Matrix.diag, Matrix.mul_apply, block, PiLp.single_apply,
    Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  simp [ite_and, Finset.sum_ite_eq']

/-- A vector `B`-orthogonal to everything is zero. -/
theorem eq_zero_of_bPair (w : Space 3 3) (h : ∀ a, bPair w a = 0) : w = 0 := by
  ext ⟨l, i, j⟩
  rw [← bPair_single]
  exact h _

/-- The determinant of a `3 × 3` matrix along a line. -/
theorem det_add_smul_three (A B : Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ) :
    (A + t • B).det = A.det + t * (A.adjugate * B).trace + t ^ 2 * (B.adjugate * A).trace +
      t ^ 3 * B.det := by
  simp [Matrix.det_fin_three, Matrix.adjugate_fin_three, Matrix.trace_fin_three,
    Fin.sum_univ_three, Matrix.vecMul, dotProduct]
  ring

/-- The trace of a triple product along a line. -/
theorem trace_mul_mul_add_smul_three (A B C A' B' C' : Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ) :
    ((A + t • A') * (B + t • B') * (C + t • C')).trace = (A * B * C).trace +
      t * ((A' * B * C).trace + (A * B' * C).trace + (A * B * C').trace) +
      t ^ 2 * ((A' * B' * C).trace + (A' * B * C').trace + (A * B' * C').trace) +
      t ^ 3 * (A' * B' * C').trace := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- The cubic and its symmetries, the cubic along a line:
`N(x + t y) = N(x) + t B(q(x), y) + t² B(q(y), x) + t³ N(y)`. -/
theorem Ncubic_add_smul (x y : Space 3 3) (t : ℂ) :
    Ncubic (x + t • y) = Ncubic x + t * bPair (qMap x) y + t ^ 2 * bPair (qMap y) x +
      t ^ 3 * Ncubic y := by
  simp only [Ncubic, bPair, Fin.sum_univ_three, block_qMap]
  simp only [Core.block_add, Core.block_smul, det_add_smul_three, trace_mul_mul_add_smul_three,
    Matrix.sub_mul, Matrix.trace_sub]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  -- bring the cyclically permuted traces to a common form
  rw [Matrix.trace_mul_cycle (block x 1) (block x 2) (block y 0),
    Matrix.trace_mul_cycle (block x 0) (block y 1) (block x 2),
    Matrix.trace_mul_cycle (block y 1) (block y 2) (block x 0),
    Matrix.trace_mul_cycle (block y 0) (block x 1) (block y 2)]
  ring

/-- The cubic `N(x + y) = N(x) + B(q(x), y) + B(q(y), x) + N(y)`. -/
theorem Ncubic_add (x y : Space 3 3) :
    Ncubic (x + y) = Ncubic x + bPair (qMap x) y + bPair (qMap y) x + Ncubic y := by
  have := Ncubic_add_smul x y 1
  simpa using this

/-- The cubic and its symmetries: `q` is the gradient of `N` for `B`,
`d/dt N(x + t y)|_{t=0} = B(q(x), y)`. -/
theorem hasDerivAt_Ncubic (x y : Space 3 3) :
    HasDerivAt (fun t : ℂ => Ncubic (x + t • y)) (bPair (qMap x) y) 0 := by
  have h := ((((hasDerivAt_const (0 : ℂ) (Ncubic x)).add
    ((hasDerivAt_id (0 : ℂ)).mul_const (bPair (qMap x) y))).add
    ((hasDerivAt_pow 2 (0 : ℂ)).mul_const (bPair (qMap y) x))).add
    ((hasDerivAt_pow 3 (0 : ℂ)).mul_const (Ncubic y)))
  convert h using 1
  · funext t; rw [Ncubic_add_smul]; simp
  · simp

/-- `q(c x) = c² q(x)`. -/
theorem qMap_smul (c : ℂ) (x : Space 3 3) : qMap (c • x) = c ^ 2 • qMap x := by
  apply Core.ext_block; intro l
  simp only [block_qMap, Core.block_smul, Matrix.adjugate_smul, Fintype.card_fin, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_sub]
  ring_nf

/-- For an invertible linear map `g` preserving `N`, `B(q(gx), ga) = B(q(x), a)`. -/
theorem bPair_qMap_map (g : Space 3 3 ≃ₗ[ℂ] Space 3 3) (hg : ∀ x, Ncubic (g x) = Ncubic x)
    (x a : Space 3 3) : bPair (qMap (g x)) (g a) = bPair (qMap x) a := by
  have h1 := hasDerivAt_Ncubic (g x) (g a)
  have h2 := hasDerivAt_Ncubic x a
  have hf : (fun t : ℂ => Ncubic (g x + t • g a)) = fun t : ℂ => Ncubic (x + t • a) := by
    funext t
    rw [← map_smul, ← map_add, hg]
  rw [hf] at h1
  exact h1.unique h2

/-- The cubic and its symmetries: an invertible linear map preserving `N` preserves the zero set of `q`. -/
theorem qMap_map_eq_zero_iff (g : Space 3 3 ≃ₗ[ℂ] Space 3 3) (hg : ∀ x, Ncubic (g x) = Ncubic x)
    (x : Space 3 3) : qMap (g x) = 0 ↔ qMap x = 0 := by
  constructor
  · intro h
    apply eq_zero_of_bPair
    intro a
    rw [← bPair_qMap_map g hg, h, bPair_zero_left]
  · intro h
    apply eq_zero_of_bPair
    intro b
    have := bPair_qMap_map g hg x (g.symm b)
    rw [LinearEquiv.apply_symm_apply, h, bPair_zero_left] at this
    exact this

/-- The cubic and its symmetries: an invertible linear map preserving `N` maps the zero set of `q` onto
itself. -/
theorem image_zeroSet_of_N (g : Space 3 3 ≃ₗ[ℂ] Space 3 3) (hg : ∀ x, Ncubic (g x) = Ncubic x) :
    g '' zeroSet = zeroSet := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (qMap_map_eq_zero_iff g hg x).2 hx
  · intro hy
    refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
    have := qMap_map_eq_zero_iff g hg (g.symm y)
    rw [g.apply_symm_apply] at this
    exact this.1 hy

/-- The cubic and its symmetries, scalars: a nonzero scalar preserves the zero set of `q`. -/
theorem qMap_smul_eq_zero_iff {c : ℂ} (hc : c ≠ 0) (x : Space 3 3) :
    qMap (c • x) = 0 ↔ qMap x = 0 := by
  rw [qMap_smul, smul_eq_zero]
  simp [hc]

/-- The cubic and its symmetries, scalars: a nonzero scalar maps the zero set of `q` onto itself. -/
theorem image_zeroSet_smul {c : ℂ} (hc : c ≠ 0) : (fun x => c • x) '' zeroSet = zeroSet := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (qMap_smul_eq_zero_iff hc x).2 hx
  · intro hy
    refine ⟨c⁻¹ • y, ?_, by simp [smul_smul, hc]⟩
    have := qMap_smul_eq_zero_iff (inv_ne_zero hc) y
    exact this.2 hy

end QuantumLoops.Triangle
