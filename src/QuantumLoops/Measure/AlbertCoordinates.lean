/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EntangledLoops.Definitions

/-!
# Octonionic coordinates on the real form `J`

This file writes down an explicit real linear map
`albertCoord : Hermitian3 →ₗ[ℝ] Space 3 3`
from the Hermitian octonionic `3 × 3` matrices (in the coordinates of `Definitions.lean`: real
diagonal and the upper entries in positions `01`, `02`, `12`) to `ℂ²⁷ = M₃(ℂ)³`, together with its
left inverse `albertCoordInv`, and proves the laws that need no Jordan product: the image is
exactly the real form `J = {x : τ x = x}`, the identity goes to `𝟏 = (I, 0, 0)`, the trace
`Tr z = ⟪𝟏, z⟫` restricts to the Jordan trace, and the cubic `N` restricts to the Albert
determinant `albertDet`. The product law and the trace-form isometry are in
`QuantumLoops.Measure.Albert`.

## Conventions

An octonion `q = (a, b)` (a pair of real quaternions, Cayley–Dickson product of `Definitions.lean`)
is split into one complex number and a complex 3-vector,
`titsHead q = a₀ + a₁ i` and `titsTail q = (−a₂ + a₃ i, −b₀ + b₁ i, −b₂ − b₃ i)`.
For `y` with diagonal `d` and upper entries `o₀₁ = y.2 0`, `o₀₂ = y.2 1`, `o₁₂ = y.2 2`,
`albertCoord y = (A, B, B†)` where `A` is the complex Hermitian matrix with diagonal `d` and
upper entries `titsHead o₀₁`, `titsHead o₀₂`, `titsHead o₁₂`, and `B` has rows
`titsTail o₁₂`, `−titsTail o₀₂`, `titsTail o₀₁`.

These are the compact first Tits coordinates used for the Albert algebra `Glennie.Albert` in the
package cartan-cubic-planes (`ThirteenPlanes.nativeToCompactTits`), which follow Yokota's
identification of the first Tits construction on `M₃(ℂ)` with the complexified Albert algebra
(Yokota, *Exceptional Lie groups*, 2009, §2.12; McCrimmon 1969, Sect. 5). The mode-coordinate
map Θ uses the isotope of the real mode space from `thm:compression`. The first Tits
coordinates here are fixed by the Lean octonion model.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Measure

open Challenge.EntangledLoops

/-- The octonion with the given head and tail (inverse of `titsHead`, `titsTail`). -/
def octOfCoords (h : ℂ) (t : Fin 3 → ℂ) : Octonion :=
  (⟨h.re, h.im, -(t 0).re, (t 0).im⟩, ⟨-(t 1).re, (t 1).im, -(t 2).re, -(t 2).im⟩)

/-- **The octonionic coordinate map** `Hermitian3 → ℂ²⁷`, `y ↦ (A, B, B†)` (conventions in the
module docstring). This first Tits map is an abbreviation of `albertC` of the statement file. -/
abbrev albertCoord : Hermitian3 →ₗ[ℝ] Space 3 3 := albertC

lemma albertCoord_apply (y : Hermitian3) (l i j : Fin 3) :
    albertCoord y (l, i, j) = ![titsBlockA y, titsBlockB y, (titsBlockB y)ᴴ] l i j :=
  rfl

/-- The left inverse of `albertCoord`: reads the diagonal from the real parts of the diagonal of
the first block, and each octonion from one entry of the first block and one row of the second. -/
def albertCoordInvFun (x : Space 3 3) : Hermitian3 :=
  (fun i => (x (0, i, i)).re,
   ![octOfCoords (x (0, 0, 1)) (fun k => x (1, 2, k)),
     octOfCoords (x (0, 0, 2)) (fun k => -x (1, 1, k)),
     octOfCoords (x (0, 1, 2)) (fun k => x (1, 0, k))])

/-- The real linear left inverse of `albertCoord`, a bijection of `J` onto `Hermitian3`. -/
def albertCoordInv : Space 3 3 →ₗ[ℝ] Hermitian3 where
  toFun := albertCoordInvFun
  map_add' x y := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [albertCoordInvFun]
    · fin_cases i <;>
        simp [albertCoordInvFun, octOfCoords] <;> and_intros <;> ring
  map_smul' r x := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [albertCoordInvFun]
    · fin_cases i <;>
        simp [albertCoordInvFun, octOfCoords]

/-- The octonion norm `ν(q) = |a|² + |b|²` of `q = (a, b)`. -/
def octNormSq (q : Octonion) : ℝ := Quaternion.normSq q.1 + Quaternion.normSq q.2

/-- The Albert determinant (Freudenthal's cubic norm) of the Hermitian octonionic matrix with
diagonal `d` and upper entries `x = o₀₁`, `y = o₀₂`, `z = o₁₂`:
`d₀d₁d₂ + 2 Re((x z) ȳ) − d₀ ν(z) − d₁ ν(y) − d₂ ν(x)` (Springer–Veldkamp 2000, §5.1;
Freudenthal 1951). -/
def albertDet (y : Hermitian3) : ℝ :=
  y.1 0 * y.1 1 * y.1 2 + 2 * (octMul (octMul (y.2 0) (y.2 2)) (octConj (y.2 1))).1.re
    - y.1 0 * octNormSq (y.2 2) - y.1 1 * octNormSq (y.2 1) - y.1 2 * octNormSq (y.2 0)

/-! ## Image, inverse, identity, trace and determinant -/

/-- `albertCoord y` lies in the real form `J = {x : τ x = x}`. -/
theorem albertCoord_mem_Jset (y : Hermitian3) : albertCoord y ∈ Jset := by
  change tauMap (albertCoord y) = albertCoord y
  ext ⟨l, i, j⟩
  simp only [tauMap, ofBlocks]
  fin_cases l <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [block, albertCoord_apply, titsBlockA, titsBlockB, titsHead, titsTail,
      Matrix.conjTranspose_apply]

/-- `albertCoordInv` is a left inverse of `albertCoord`. -/
theorem albertCoordInv_albertCoord (y : Hermitian3) : albertCoordInv (albertCoord y) = y := by
  obtain ⟨d, o⟩ := y
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp [albertCoordInv, albertCoordInvFun, albertCoord_apply, titsBlockA]
  · fin_cases i <;>
      simp [albertCoordInv, albertCoordInvFun, albertCoord_apply, titsBlockA, titsBlockB,
        titsHead, titsTail, octOfCoords]

/-- Membership in `J` in block coordinates: `X` Hermitian and the third block `Y†`. -/
lemma mem_Jset_iff_apply {x : Space 3 3} (hx : x ∈ Jset) (l i j : Fin 3) :
    x (l, i, j) = ![fun i j => star (x (0, j, i)), fun i j => star (x (2, j, i)),
      fun i j => star (x (1, j, i))] l i j := by
  have h := congrArg (fun z : Space 3 3 => z (l, i, j)) hx
  simp only [tauMap, ofBlocks] at h
  rw [← h]
  fin_cases l <;> rfl

/-- On `J` the diagonal of the first block is real. -/
lemma im_diag_eq_zero_of_mem_Jset {x : Space 3 3} (hx : x ∈ Jset) (i : Fin 3) :
    (x (0, i, i)).im = 0 := by
  have h := congrArg Complex.im (mem_Jset_iff_apply hx 0 i i)
  simp at h
  linarith

/-- On `J`, `albertCoord` is a left inverse of `albertCoordInv`. -/
theorem albertCoord_albertCoordInv {x : Space 3 3} (hx : x ∈ Jset) :
    albertCoord (albertCoordInv x) = x := by
  have h := mem_Jset_iff_apply hx
  ext ⟨l, i, j⟩
  rw [albertCoord_apply]
  fin_cases l <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [albertCoordInv, albertCoordInvFun, titsBlockA, titsBlockB, titsHead, titsTail,
      octOfCoords, Matrix.conjTranspose_apply] <;>
    first
    | exact (im_diag_eq_zero_of_mem_Jset hx _).symm
    | (rw [h]; simp)

/-- `albertCoord` is injective. -/
theorem albertCoord_injective : Function.Injective albertCoord :=
  Function.LeftInverse.injective albertCoordInv_albertCoord

/-- The image of `albertCoord` is exactly `J`. -/
theorem range_albertCoord : Set.range albertCoord = Jset := by
  ext x
  refine ⟨?_, fun hx => ⟨albertCoordInv x, albertCoord_albertCoordInv hx⟩⟩
  rintro ⟨y, rfl⟩
  exact albertCoord_mem_Jset y

/-- The identity matrix goes to the identity element `𝟏 = (I, 0, 0)`. -/
theorem albertCoord_one : albertCoord hermitianOne = one := by
  ext ⟨l, i, j⟩
  rw [albertCoord_apply]
  fin_cases l <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [one, ofBlocks, hermitianOne, titsBlockA, titsBlockB, titsHead, titsTail,
      Matrix.conjTranspose_apply]

/-- The trace `Tr z = ⟪𝟏, z⟫` is the trace of the first block. -/
lemma inner_one_eq (z : Space 3 3) : ⟪one, z⟫_ℂ = z (0, 0, 0) + z (0, 1, 1) + z (0, 2, 2) := by
  simp [one, ofBlocks, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_three]

/-- The trace `Tr z = ⟪𝟏, z⟫` restricts to the Jordan trace. -/
theorem inner_one_albertCoord (y : Hermitian3) :
    ⟪one, albertCoord y⟫_ℂ = (jordanTrace y : ℂ) := by
  rw [inner_one_eq]
  simp [albertCoord_apply, titsBlockA, jordanTrace, Fin.sum_univ_three]

/-- The determinant clause of `albert_real_form`: `N(albertCoord y) = det y`. -/
theorem Ncubic_albertCoord (y : Hermitian3) : Ncubic (albertCoord y) = (albertDet y : ℂ) := by
  -- Both sides are explicit cubics in the 27 real coordinates of `y`; compare real and
  -- imaginary parts.
  simp only [Ncubic, block, albertCoord_apply, Matrix.det_fin_three, Matrix.trace_fin_three,
    Matrix.mul_apply, Fin.sum_univ_three]
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im] <;>
    simp [titsBlockA, titsBlockB, titsHead, titsTail, albertDet, octMul, octConj, octNormSq,
      Quaternion.normSq_def', Matrix.conjTranspose_apply, Complex.mul_re, Complex.mul_im] <;>
    ring

end QuantumLoops.Measure
