/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EntangledLoops.Definitions

/-!
# The square inside the triangle at the coherent state `(E₁₁, 0, 0)`

The base-point calculation for `cor:compression-everywhere` uses a diagonal unit zero. At this
coherent state `x₀ = (E₁₁, 0, 0)` of the triangle's test, the vectors `h` of `H_{3,3} = M₃(ℂ)³` with
`dq(x₀) h = 0` and `⟪x₀, h⟫ = 0` form a 16-dimensional space `T_{x₀}`, the image of an explicit
isometry `ι : H_{4,2} → H_{3,3}` that sends each coordinate to plus or minus one coordinate, and
`q(ι x)` has the ten forms of the square as its only nonzero entries (the tangent block coordinates).

## Main results

* `adjugate_oneTwo`: the adjugate of a `3 × 3` matrix in blocks of sizes `1` and `2`
  (the cubic adjugate calculation).
* `iotaE11`: the linear isometry `ι` from the square to the tangent space at the diagonal unit zero.
* `Measure.qMap_E11`: `q(x₀) = 0`.
* `inner_E11_iotaE11`, `qMap_polar_E11_iotaE11`: every `ι y` lies in `T_{x₀}`; here
  `dq(x₀) h = q(x₀ + h) − q(x₀) − q(h)`, as `q` is quadratic.
* `mem_range_iotaE11_iff`: conversely, `T_{x₀}` is exactly the range of `ι`.
* `qMap_iotaE11`: the tangent block coordinates, the 27 entries of `q(ι y)` in terms of `P`, `R`, `ρ₁`, `ρ₂`.
* `jPlace`, `qMap_iotaE11_eq_jPlace`: the same as `q(ι y) = j (P, R, ρ₁, ρ₂)` for an explicit
  linear isometry `j : ℂ¹⁰ → H_{3,3}` placing the ten values, the form used for the compression
  `(ι ⊗ ι)† Π₂₇ (ι ⊗ ι) = (4/5) Π₁₀`.
* `norm_sq_qMap_iotaE11`: `‖q(ι y)‖² = |P|² + |R|² + |ρ₁|² + |ρ₂|²`.

Indices are `0, 1, 2` where the paper writes `1, 2, 3`: `E11` is the matrix unit at `(0, 0)`, and
the lower right `2 × 2` block of a `3 × 3` matrix has indices `1, 2`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops

namespace QuantumLoops.Square

/-- The cubic adjugate calculation: for `α` a scalar, `b, c` vectors and `M` a `2 × 2` matrix,
`adj [[α, bᵀ], [c, M]] = [[det M, −bᵀ adj M], [−adj M c, α adj M − adj(c bᵀ)]]`. -/
theorem adjugate_oneTwo {R : Type*} [CommRing R] (α : R) (b c : Fin 2 → R)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (!![α, b 0, b 1; c 0, M 0 0, M 0 1; c 1, M 1 0, M 1 1] : Matrix (Fin 3) (Fin 3) R).adjugate =
      !![M.det, -(b ᵥ* M.adjugate) 0, -(b ᵥ* M.adjugate) 1;
        -(M.adjugate *ᵥ c) 0, (α • M.adjugate - (Matrix.vecMulVec c b).adjugate) 0 0,
          (α • M.adjugate - (Matrix.vecMulVec c b).adjugate) 0 1;
        -(M.adjugate *ᵥ c) 1, (α • M.adjugate - (Matrix.vecMulVec c b).adjugate) 1 0,
          (α • M.adjugate - (Matrix.vecMulVec c b).adjugate) 1 1] := by
  rw [Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.vecMul, Matrix.mulVec,
      dotProduct, Matrix.vecMulVec, Fin.sum_univ_two] <;> ring

/-- The square-to-tangent map `ι` at the diagonal unit zero, inverse to the map that keeps `A`, `B` and
sets `C = −(c  εᵀz)`, `D = (aᵀ; yᵀε)` for
`X = [[0, aᵀ], [c, 0]]`, `Y = [[0, 0], [y, A]]`, `Z = [[0, zᵀ], [0, B]]`. Explicitly
`a = D₀•`, `c = −C•₀`, `y = (D₁₁, −D₁₀)`, `z = (−C₁₁, C₀₁)`. -/
def iotaFun (x : Space 4 2) : Space 3 3 := ofBlocks ![
  !![0, block x 3 0 0, block x 3 0 1;
    -block x 2 0 0, 0, 0;
    -block x 2 1 0, 0, 0],
  !![0, 0, 0;
    block x 3 1 1, block x 0 0 0, block x 0 0 1;
    -block x 3 1 0, block x 0 1 0, block x 0 1 1],
  !![0, -block x 2 1 1, block x 2 0 1;
    0, block x 1 0 0, block x 1 0 1;
    0, block x 1 1 0, block x 1 1 1]]

/-- `ι` as a complex-linear map. -/
def iotaLinear : Space 4 2 →ₗ[ℂ] Space 3 3 where
  toFun := iotaFun
  map_add' x y := by
    ext ⟨l, i, j⟩
    fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [iotaFun, ofBlocks, block] <;> ring
  map_smul' c x := by
    ext ⟨l, i, j⟩
    fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [iotaFun, ofBlocks, block]

/-- The isometry `ι : H_{4,2} → H_{3,3}` onto the tangent directions `T_{x₀}` at
`x₀ = (E₁₁, 0, 0)`; it sends each coordinate to plus or minus one coordinate. -/
def iotaE11 : Space 4 2 →ₗᵢ[ℂ] Space 3 3 where
  toLinearMap := iotaLinear
  norm_map' x := by
    change ‖iotaFun x‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [iotaFun, ofBlocks, block, Fintype.sum_prod_type, Fin.sum_univ_succ]
    ring

/-- The placement `j : ℂ¹⁰ → H_{3,3}` of the values `(P, R, ρ₁, ρ₂)` in the positions of
the tangent block coordinates: `−P` in the lower right block of the first matrix, `ρ₁` and the first column of `R`
in the first column of the second, `ρ₂` and `ε R_{•1} = (R₁₁, −R₀₁)` in the first row of the
third. -/
def jFun (w : EuclideanSpace ℂ Var10) : Space 3 3 := ofBlocks ![
  !![0, 0, 0;
    0, -w (Sum.inl (Sum.inl (0, 0))), -w (Sum.inl (Sum.inl (0, 1)));
    0, -w (Sum.inl (Sum.inl (1, 0))), -w (Sum.inl (Sum.inl (1, 1)))],
  !![w (Sum.inr 0), 0, 0;
    w (Sum.inl (Sum.inr (0, 0))), 0, 0;
    w (Sum.inl (Sum.inr (1, 0))), 0, 0],
  !![w (Sum.inr 1), w (Sum.inl (Sum.inr (1, 1))), -w (Sum.inl (Sum.inr (0, 1)));
    0, 0, 0;
    0, 0, 0]]

/-- `j` as a complex-linear map. -/
def jLinear : EuclideanSpace ℂ Var10 →ₗ[ℂ] Space 3 3 where
  toFun := jFun
  map_add' x y := by
    ext ⟨l, i, j⟩
    fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [jFun, ofBlocks] <;> ring
  map_smul' c x := by
    ext ⟨l, i, j⟩
    fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [jFun, ofBlocks]

/-- `j` is a linear isometry: it places the ten values, up to sign, in ten distinct positions. -/
def jPlace : EuclideanSpace ℂ Var10 →ₗᵢ[ℂ] Space 3 3 where
  toLinearMap := jLinear
  norm_map' w := by
    change ‖jFun w‖ = ‖w‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [jFun, ofBlocks, Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_succ]
    ring

/-- The vector `(P, R, ρ₁, ρ₂) ∈ ℂ¹⁰` of the ten forms at `x`. -/
def formsVec10 (x : Space 4 2) : EuclideanSpace ℂ Var10 := WithLp.toLp 2 fun v => forms10 v x

theorem iotaE11_apply (x : Space 4 2) : iotaE11 x = iotaFun x := rfl

theorem jPlace_apply (w : EuclideanSpace ℂ Var10) : jPlace w = jFun w := rfl

/-- `ι y` is orthogonal to `x₀ = (E₁₁, 0, 0)`. -/
theorem inner_E11_iotaE11 (y : Space 4 2) : ⟪E11, iotaE11 y⟫_ℂ = 0 := by
  simp [iotaE11_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, E11,
    iotaFun, ofBlocks, block]

/-- `ι y` satisfies the linearized condition `dq(x₀)(ι y) = 0`, written as
`q(x₀ + ι y) − q(x₀) − q(ι y) = 0`. -/
theorem qMap_polar_E11_iotaE11 (y : Space 4 2) :
    qMap (E11 + iotaE11 y) - qMap E11 - qMap (iotaE11 y) = 0 := by
  ext ⟨l, i, j⟩
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [iotaE11_apply, qMap, E11, iotaFun, ofBlocks, block, Matrix.adjugate_fin_three,
      Matrix.single_apply, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The tangent directions at `x₀ = (E₁₁, 0, 0)`: a vector `h` of `H_{3,3}` satisfies
`dq(x₀) h = 0` and `⟪x₀, h⟫ = 0` if and only if it lies in the range of `ι`. -/
theorem mem_range_iotaE11_iff (h : Space 3 3) :
    h ∈ LinearMap.range iotaE11.toLinearMap ↔
      qMap (E11 + h) - qMap E11 - qMap h = 0 ∧ ⟪E11, h⟫_ℂ = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨qMap_polar_E11_iotaE11 y, inner_E11_iotaE11 y⟩
  rintro ⟨hq, hi⟩
  -- the linearized condition kills the lower right block of `X`, the first column of `Z` and the
  -- first row of `Y`; orthogonality to `x₀` kills `X₀₀`
  have key : ∀ p, (qMap (E11 + h) - qMap E11 - qMap h) p = 0 := fun p => by rw [hq]; rfl
  have e : ∀ l i j : Fin 3, (qMap (E11 + h) - qMap E11 - qMap h) (l, i, j) = 0 :=
    fun l i j => key (l, i, j)
  have h0 : h (0, 0, 0) = 0 := by
    simpa [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, E11, ofBlocks,
      Matrix.single_apply] using hi
  have x11 : h (0, 1, 1) = 0 := by
    have := e 0 2 2
    simp [qMap, E11, ofBlocks, block, Matrix.adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ] at this
    linear_combination this
  have x12 : h (0, 1, 2) = 0 := by
    have := e 0 1 2
    simp [qMap, E11, ofBlocks, block, Matrix.adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ] at this
    first | linear_combination this | linear_combination -this
  have x21 : h (0, 2, 1) = 0 := by
    have := e 0 2 1
    simp [qMap, E11, ofBlocks, block, Matrix.adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ] at this
    first | linear_combination this | linear_combination -this
  have x22 : h (0, 2, 2) = 0 := by
    have := e 0 1 1
    simp [qMap, E11, ofBlocks, block, Matrix.adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ] at this
    linear_combination this
  have z0 : h (2, 0, 0) = 0 := by
    have := e 1 0 0
    simp [qMap, E11, ofBlocks, block, Matrix.adjugate_fin_three, Matrix.single_apply,
      Matrix.mul_apply, Fin.sum_univ_succ] at this
    first | linear_combination this | linear_combination -this
  have z1 : h (2, 1, 0) = 0 := by
    have := e 1 1 0
    simp [qMap, E11, ofBlocks, block, Matrix.adjugate_fin_three, Matrix.single_apply,
      Matrix.mul_apply, Fin.sum_univ_succ] at this
    first | linear_combination this | linear_combination -this
  have z2 : h (2, 2, 0) = 0 := by
    have := e 1 2 0
    simp [qMap, E11, ofBlocks, block, Matrix.adjugate_fin_three, Matrix.single_apply,
      Matrix.mul_apply, Fin.sum_univ_succ] at this
    first | linear_combination this | linear_combination -this
  have y0 : h (1, 0, 0) = 0 := by
    have := e 2 0 0
    simp [qMap, E11, ofBlocks, block, Matrix.adjugate_fin_three, Matrix.single_apply,
      Matrix.mul_apply, Fin.sum_univ_succ] at this
    first | linear_combination this | linear_combination -this
  have y1 : h (1, 0, 1) = 0 := by
    have := e 2 0 1
    simp [qMap, E11, ofBlocks, block, Matrix.adjugate_fin_three, Matrix.single_apply,
      Matrix.mul_apply, Fin.sum_univ_succ] at this
    first | linear_combination this | linear_combination -this
  have y2 : h (1, 0, 2) = 0 := by
    have := e 2 0 2
    simp [qMap, E11, ofBlocks, block, Matrix.adjugate_fin_three, Matrix.single_apply,
      Matrix.mul_apply, Fin.sum_univ_succ] at this
    first | linear_combination this | linear_combination -this
  refine ⟨ofBlocks ![!![h (1, 1, 1), h (1, 1, 2); h (1, 2, 1), h (1, 2, 2)],
    !![h (2, 1, 1), h (2, 1, 2); h (2, 2, 1), h (2, 2, 2)],
    !![-h (0, 1, 0), h (2, 0, 2); -h (0, 2, 0), -h (2, 0, 1)],
    !![h (0, 0, 1), h (0, 0, 2); -h (1, 2, 0), h (1, 1, 0)]], ?_⟩
  change iotaFun _ = h
  ext ⟨l, i, j⟩
  fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [iotaFun, ofBlocks, block, *]

/-- The tangent block coordinates: the 27 entries of `q(ι y)`. The first matrix is `0 ⊕ (−P)`, the second has
first column `(ρ₁, R₀₀, R₁₀)`, the third has first row `(ρ₂, R₁₁, −R₀₁)`, and all other entries
vanish. -/
theorem qMap_iotaE11 (y : Space 4 2) :
    qMap (iotaE11 y) = ofBlocks ![
      !![0, 0, 0;
        0, -pForm y 0 0, -pForm y 0 1;
        0, -pForm y 1 0, -pForm y 1 1],
      !![rho1 y, 0, 0;
        rForm y 0 0, 0, 0;
        rForm y 1 0, 0, 0],
      !![rho2 y, rForm y 1 1, -rForm y 0 1;
        0, 0, 0;
        0, 0, 0]] := by
  ext ⟨l, i, j⟩
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [iotaE11_apply, qMap, iotaFun, ofBlocks, block, Matrix.adjugate_fin_three,
      Matrix.adjugate_fin_two, Matrix.det_fin_two, pForm, rForm, rho1, rho2, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> ring

/-- The tangent block coordinates as `q(ι y) = j (P, R, ρ₁, ρ₂)` with the linear isometry `j`. -/
theorem qMap_iotaE11_eq_jPlace (y : Space 4 2) : qMap (iotaE11 y) = jPlace (formsVec10 y) := by
  rw [qMap_iotaE11, jPlace_apply]
  ext ⟨l, i, j⟩
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [jFun, formsVec10, forms10, forms8, ofBlocks]

/-- `‖q(ι y)‖² = |P|² + |R|² + |ρ₁|² + |ρ₂|²`, Frobenius norms. -/
theorem norm_sq_qMap_iotaE11 (y : Space 4 2) :
    ‖qMap (iotaE11 y)‖ ^ 2 = frob (pForm y) + frob (rForm y) + ‖rho1 y‖ ^ 2 + ‖rho2 y‖ ^ 2 := by
  rw [qMap_iotaE11_eq_jPlace, LinearIsometry.norm_map, EuclideanSpace.norm_sq_eq]
  simp [formsVec10, forms10, forms8, frob, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  ring

end QuantumLoops.Square
