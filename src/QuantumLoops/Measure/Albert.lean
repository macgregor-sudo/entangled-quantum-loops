/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.AlbertCoordinates
public import QuantumLoops.Measure.Structure
public import ThirteenPlanes.NativeTits

/-!
# The real form `J` is the Albert algebra (`albert_real_form`)

The real form `J = {x : τ x = x}` of `ℂ²⁷ = M₃(ℂ)³`, with the Jordan product `jmul` obtained by
polarizing `x ∘ x = x^# + Tr(x) x − Tr(x^#) 𝟏`, is isometrically isomorphic to the Albert algebra
of Hermitian octonionic `3 × 3` matrices. The isomorphism is the explicit coordinate map
`albertCoord` of `QuantumLoops.Measure.AlbertCoordinates`.

## Main results

* `jmul_albertCoord`: `jmul (albertCoord a) (albertCoord b) = albertCoord (jordanMul a b)`.
* `inner_albertCoord`: `⟪albertCoord a, albertCoord b⟫ = Tr(a ∘ b)`, so `albertCoord` is an
  isometry for the trace form.
* `albert_real_form`: the e = e₀ case of the Albert clause of `theorem_B_real`: a real linear map
  `Φ` that is a bijection of `J` onto `Hermitian3`, sends `𝟏` to the identity, carries `jmul` to
  `jordanMul`, and has left inverse `albertCoord`; it is an isometry and carries `N` to the Albert
  determinant.
* `exists_unique_re_im`, `tauMap_re_im`: every `x` is `a + i b` with `a, b ∈ J` uniquely, and
  `τ (a + i b) = a − i b`.

## Proof

The product law is proved by comparison with the package cartan-cubic-planes: the blocks of
`jsq` are Jacques Tits's first construction `firstTitsSquare` on `M₃(ℂ)` (Cayley–Hamilton), and
the Albert algebra `Glennie.Albert` of albert-sequential-measurements is carried onto those
coordinates by `ThirteenPlanes.nativeToCompactTits`, whose product law `nativeToCompactTits_product`
is proved there (after Yokota, *Exceptional Lie groups*, 2009, §2.12). The resulting first Tits
coordinates differ from the mode coordinates Θ of `thm:determinant`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Measure

open Challenge.EntangledLoops AlbertLean.Generic.C1Coordinates

/-! ## Blocks of `ℂ²⁷` as a first Tits triple -/

/-- The three blocks `(X, Y, Z)` of `x ∈ ℂ²⁷` as a first Tits triple. -/
def toFT (x : Space 3 3) : FirstTits ℂ := (block x 0, block x 1, block x 2)

lemma toFT_injective : Function.Injective toFT := by
  intro x y h
  ext ⟨l, i, j⟩
  have h0 := congrArg (fun t : FirstTits ℂ => t.1 i j) h
  have h1 := congrArg (fun t : FirstTits ℂ => t.2.1 i j) h
  have h2 := congrArg (fun t : FirstTits ℂ => t.2.2 i j) h
  fin_cases l
  · exact h0
  · exact h1
  · exact h2

lemma toFT_add (x y : Space 3 3) : toFT (x + y) = toFT x + toFT y := rfl

lemma toFT_sub (x y : Space 3 3) : toFT (x - y) = toFT x - toFT y := rfl

lemma toFT_smul (c : ℂ) (x : Space 3 3) : toFT (c • x) = c • toFT x := rfl

/-- The Jordan square of `ℂ²⁷` in blocks is Tits's first-construction square:
`x ∘ x = (X² − YZ + tr(YZ) I, adj Z − XY + tr(X) Y, adj Y − ZX + tr(X) Z)`. The proof is the
Cayley–Hamilton theorem `adj X = X² − tr(X) X + σ₂(X) I`, entry by entry. -/
theorem toFT_jsq (x : Space 3 3) : toFT (jsq x) = firstTitsSquare (toFT x) := by
  have e1 : ∀ A B C : Mat3 ℂ, ∀ i j, (firstTitsSquare (A, B, C)).1 i j =
      (∑ k, A i k * A k j) - (∑ k, B i k * C k j) + trace3 (B * C) * (1 : Mat3 ℂ) i j := by
    intro A B C i j
    change (A * A - B * C + trace3 (B * C) • (1 : Mat3 ℂ)) i j = _
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul]
  have e2 : ∀ A B C : Mat3 ℂ, ∀ i j, (firstTitsSquare (A, B, C)).2.1 i j =
      adjugate3 C i j - (∑ k, A i k * B k j) + trace3 A * B i j := by
    intro A B C i j
    change (adjugate3 C - A * B + trace3 A • B) i j = _
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul]
  have e3 : ∀ A B C : Mat3 ℂ, ∀ i j, (firstTitsSquare (A, B, C)).2.2 i j =
      adjugate3 B i j - (∑ k, C i k * A k j) + trace3 A * C i j := by
    intro A B C i j
    change (adjugate3 B - C * A + trace3 A • C) i j = _
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul]
  simp only [jsq, inner_one_eq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i j
  · rw [toFT, e1]
    fin_cases i <;> fin_cases j <;>
      simp [toFT, block, sharpMap, ofBlocks, one, trace3, Matrix.adjugate_fin_three, Matrix.mul_apply,
        Fin.sum_univ_three] <;> ring
  · rw [toFT, e2]
    fin_cases i <;> fin_cases j <;>
      simp [toFT, block, sharpMap, ofBlocks, one, adjugate3, trace3, Matrix.adjugate_fin_three,
        Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · rw [toFT, e3]
    fin_cases i <;> fin_cases j <;>
      simp [toFT, block, sharpMap, ofBlocks, one, adjugate3, trace3, Matrix.adjugate_fin_three,
        Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The Jordan product of `ℂ²⁷` in blocks is the polarized first Tits square. -/
theorem toFT_jmul (x y : Space 3 3) :
    toFT (jmul x y) = polarProduct firstTitsSquare (toFT x) (toFT y) := by
  rw [jmul, toFT_smul, toFT_sub, toFT_sub, toFT_jsq, toFT_jsq, toFT_jsq, toFT_add, polarProduct,
    invOf_eq_inv, one_div]

/-! ## Comparison with the Albert algebra `Glennie.Albert` -/

/- The coordinate equivalence and product comparison follow `glennieAlbertEquiv` and
`glennieAlbertEquiv_jordan` in `src/AlbertCarrierBridge.lean`, lines 15–48, of
https://github.com/macgregor-sudo/cartan-cubic-planes at
`1757cc7c89275ab7add4f8bbde4ca7171422bbc4` (Apache-2.0, PALOMAR-2026-11-27-000073),
earlier AI-generated work of Robert R. MacGregor. The forward map `toGlennie` is
separate from `toGlennieEquiv`, and the comparison lemmas use local names.
Thanks to the contributors to cartan-cubic-planes.
"If I have seen further it is by standing on the sholders of Giants." — Isaac Newton, letter to Robert Hooke, 1676. -/

/-- The same coordinates in the Albert algebra `Glennie.Albert` of
albert-sequential-measurements. -/
def toGlennie (y : Hermitian3) : Glennie.Albert := ⟨y.1 0, y.1 1, y.1 2, y.2 0, y.2 1, y.2 2⟩

lemma toMatrix_toGlennie (a : Hermitian3) :
    Glennie.toMatrix (toGlennie a) = hermitianMatrix a := rfl

lemma glennie_matrixMul_eq (A B : Matrix (Fin 3) (Fin 3) Octonion) :
    Glennie.matrixMul A B = octMatrixMul A B := rfl

lemma toGlennie_fromMatrix (A : Matrix (Fin 3) (Fin 3) Octonion) :
    toGlennie ((fun i => (A i i).1.re), ![A 0 1, A 0 2, A 1 2]) = Glennie.fromMatrix A := rfl

lemma toGlennie_jordanMul (a b : Hermitian3) :
    toGlennie (jordanMul a b) = Glennie.jordan (toGlennie a) (toGlennie b) := by
  unfold jordanMul Glennie.jordan
  rw [toMatrix_toGlennie, toMatrix_toGlennie, glennie_matrixMul_eq, glennie_matrixMul_eq]
  exact toGlennie_fromMatrix _

lemma toFT_albertCoord (y : Hermitian3) :
    toFT (albertCoord y) =
      ThirteenPlanes.Tits.CompactTits.coordinates
        (ThirteenPlanes.nativeToCompactTits (toGlennie y)) := by
  rw [ThirteenPlanes.nativeToCompactTits_coordinates]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

/-! ## The product law and the trace form -/

/-- The product clause of `albert_real_form`: `albertCoord` carries the octonionic Jordan product
`½(AB + BA)` to the Jordan product of `J`. -/
theorem jmul_albertCoord (a b : Hermitian3) :
    jmul (albertCoord a) (albertCoord b) = albertCoord (jordanMul a b) := by
  apply toFT_injective
  rw [toFT_jmul, toFT_albertCoord, toFT_albertCoord, toFT_albertCoord, toGlennie_jordanMul,
    ThirteenPlanes.nativeToCompactTits_product,
    ThirteenPlanes.Tits.CompactTits.coordinates_product_eq_polar]

/-- `Tr(x ∘ y) = ⟪τ x, y⟫`: the trace of the Jordan product is the complex bilinear trace form
`tr(X X') + tr(Y Z') + tr(Z Y')`. -/
theorem inner_one_jmul (x y : Space 3 3) : ⟪one, jmul x y⟫_ℂ = ⟪tauMap x, y⟫_ℂ := by
  have h : ∀ i, jmul x y (0, i, i) = (toFT (jmul x y)).1 i i := fun _ => rfl
  rw [inner_one_eq, h, h, h, toFT_jmul]
  simp [polarProduct, firstTitsSquare, toFT, block, trace3, PiLp.inner_apply, tauMap, ofBlocks,
    Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.mul_apply, Matrix.conjTranspose_apply]
  ring

/-- The isometry clause of `albert_real_form`: the Hermitian product of `ℂ²⁷` restricts on `J` to
the trace form `Tr(a ∘ b)` of the Albert algebra. -/
theorem inner_albertCoord (a b : Hermitian3) :
    ⟪albertCoord a, albertCoord b⟫_ℂ = (jordanTrace (jordanMul a b) : ℂ) := by
  rw [← inner_one_albertCoord, ← jmul_albertCoord, inner_one_jmul, albertCoord_mem_Jset a]

/-- **The real form `J` is the Albert algebra** (the e = e₀ case of the Albert clause of
`theorem_B_real`). The real form `J` with `jmul`, `𝟏`, `N` and the Hermitian product is
isometrically isomorphic to the Albert algebra: `Φ = albertCoordInv` maps `J` bijectively onto
`Hermitian3`, sends `𝟏` to the identity, carries `jmul` to `jordanMul`, the Hermitian product to the
trace form and `N` to the Albert determinant, and has left inverse `albertCoord`. -/
theorem albert_real_form :
    ∃ Φ : Space 3 3 →ₗ[ℝ] Hermitian3, Set.BijOn Φ Jset Set.univ ∧ Φ one = hermitianOne ∧
      (∀ x y, x ∈ Jset → y ∈ Jset → Φ (jmul x y) = jordanMul (Φ x) (Φ y)) ∧
      (∀ x y, x ∈ Jset → y ∈ Jset → ⟪x, y⟫_ℂ = (jordanTrace (jordanMul (Φ x) (Φ y)) : ℂ)) ∧
      (∀ x, x ∈ Jset → Ncubic x = (albertDet (Φ x) : ℂ)) ∧
      ∀ y, Φ (albertCoord y) = y := by
  refine ⟨albertCoordInv, ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    albertCoordInv_albertCoord⟩
  · intro x hx y hy hxy
    rw [← albertCoord_albertCoordInv hx, ← albertCoord_albertCoordInv hy, hxy]
  · intro y _
    exact ⟨albertCoord y, albertCoord_mem_Jset y, albertCoordInv_albertCoord y⟩
  · rw [← albertCoord_one, albertCoordInv_albertCoord]
  · intro x y hx hy
    conv_lhs => rw [← albertCoord_albertCoordInv hx, ← albertCoord_albertCoordInv hy]
    rw [jmul_albertCoord, albertCoordInv_albertCoord]
  · intro x y hx hy
    conv_lhs => rw [← albertCoord_albertCoordInv hx, ← albertCoord_albertCoordInv hy]
    exact inner_albertCoord _ _
  · intro x hx
    conv_lhs => rw [← albertCoord_albertCoordInv hx]
    exact Ncubic_albertCoord _

/-! ## The complex structure: `x = a + i b` with `a, b ∈ J` -/

/-- `τ` is conjugate linear. -/
lemma tau_smul (c : ℂ) (x : Space 3 3) : tauMap (c • x) = star c • tauMap x := by
  ext ⟨l, i, j⟩
  fin_cases l <;> simp [tauMap, ofBlocks, block, Matrix.conjTranspose_apply]

/-- `τ (a + i b) = a − i b` for `a, b ∈ J`: `τ` is the conjugation of the decomposition. -/
theorem tauMap_re_im {a b : Space 3 3} (ha : a ∈ Jset) (hb : b ∈ Jset) :
    tauMap (a + Complex.I • b) = a - Complex.I • b := by
  rw [tauMap_add, tau_smul, ha, hb, Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg]

/-- The real part `(x + τ x)/2 ∈ J`. -/
def jRe (x : Space 3 3) : Space 3 3 := (1 / 2 : ℂ) • (x + tauMap x)

/-- The imaginary part `(x − τ x)/(2i) ∈ J`. -/
def jIm (x : Space 3 3) : Space 3 3 := (-Complex.I / 2) • (x - tauMap x)

lemma jRe_mem (x : Space 3 3) : jRe x ∈ Jset := by
  change tauMap (jRe x) = jRe x
  rw [jRe, tau_smul, tauMap_add, tauMap_tauMap, add_comm (tauMap x)]
  congr 1
  simp

lemma jIm_mem (x : Space 3 3) : jIm x ∈ Jset := by
  change tauMap (jIm x) = jIm x
  rw [jIm, tau_smul, tauMap_sub, tauMap_tauMap, ← neg_sub x (tauMap x), smul_neg, ← neg_smul]
  congr 1
  simp
  ring

lemma jRe_add_I_jIm (x : Space 3 3) : jRe x + Complex.I • jIm x = x := by
  rw [jRe, jIm, smul_smul]
  have h : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    rw [mul_div_assoc', mul_neg, Complex.I_mul_I]; norm_num
  rw [h, ← smul_add]
  rw [show x + tauMap x + (x - tauMap x) = (2 : ℂ) • x by rw [two_smul]; abel, smul_smul]
  norm_num

/-- Every `x ∈ ℂ²⁷` is `a + i b` with `a, b ∈ J`, uniquely. -/
theorem exists_unique_re_im (x : Space 3 3) :
    ∃! p : Space 3 3 × Space 3 3, p.1 ∈ Jset ∧ p.2 ∈ Jset ∧ x = p.1 + Complex.I • p.2 := by
  refine ⟨(jRe x, jIm x), ⟨jRe_mem x, jIm_mem x, (jRe_add_I_jIm x).symm⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb, rfl⟩
  have hτ := tauMap_re_im ha hb
  have h2a : (2 : ℂ) • a = (a + Complex.I • b) + tauMap (a + Complex.I • b) := by
    rw [hτ, two_smul]; abel
  have h2b : (2 * Complex.I) • b = (a + Complex.I • b) - tauMap (a + Complex.I • b) := by
    rw [hτ, mul_smul, two_smul]; abel
  have ea : a = jRe (a + Complex.I • b) := by
    rw [jRe, ← h2a, smul_smul]; norm_num
  have eb : b = jIm (a + Complex.I • b) := by
    rw [jIm, ← h2b, smul_smul]
    have : -Complex.I / 2 * (2 * Complex.I) = 1 := by
      field_simp; rw [Complex.I_sq]; ring
    rw [this, one_smul]
  exact Prod.ext ea eb

end QuantumLoops.Measure
