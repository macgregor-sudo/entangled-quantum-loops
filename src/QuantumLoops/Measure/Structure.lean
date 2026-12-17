/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Core.Copies
public import QuantumLoops.Core.Forms
public import QuantumLoops.Triangle.Q
public import QuantumLoops.Triangle.QCubic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The conjugation, the sharp map and the trace form on `ℂ²⁷`

The triangle algebra and overlap identities. On `ℂ²⁷ = M₃(ℂ)³` the
definitions give the conjugation `τ(X, Y, Z) = (X†, Z†, Y†)` (`tauMap`), the sharp map
`x^# = (adj X − YZ, adj Z − XY, adj Y − ZX)` (`sharpMap`), the unit `𝟏 = (I, 0, 0)` (`one`) and the
cubic `N = det X + det Y + det Z − tr(XYZ)` (`Ncubic`). The mixed term of the sharp map determines the trace pairing.

## Main results

* `tauMap` is an antiunitary involution fixing `one`, `e0`, `E11`; the pairing `⟪τ w, z⟫` is
  complex bilinear and symmetric, equal to `tr(W₀Z₀) + tr(W₂Z₁) + tr(W₁Z₂)`
  (`inner_tauMap_eq_trace`, `tau_pairing_symm`); `J = {x : τx = x}` is described by blocks (`J_eq`)
  (the recovered Jordan product).
* `sharpMap` is `qMap` followed by the exchange of blocks 1 and 2 (`sharpMap_eq_swap_qMap`).
* `jmul x x = jsq x`, and `J` is closed under `jmul` (the Jordan square formula).
* The sharp map formulas (a)–(e): `sharp_a` … `sharp_e`.
* `eq:prep:overlap`: a coherent state `c` has `|⟨e₀, c⟩|² = |Tr c|²/3 ≤ 1/3` (`overlap_e0`).

## The projector and the overlap

The identity `sharp_c` and `eq:prep:overlap` involve the test `Π₂₇`, defined in
`EntangledLoops.Definitions` as the projector onto the span of the vectors representing the 27
entries of `q`. This file builds those vectors itself: the symmetric bilinear form `qPolar` of `q`,
the map `Qmap : Sym² ℂ²⁷ → ℂ²⁷` with `Qmap (x ⊗ x) = q x`, and `Qadj v`, the vector representing
`x ↦ ⟪v, q x⟫`. It proves `Π₂₇ (x ⊗ x) = 0 ↔ q x = 0` and `Π₂₇ (𝟏 ⊗ 𝟏) = (2/5) Qadj 𝟏`, which suffices
for the overlap formula. To prove `sharp_e`, the identity
`𝟏 ♯ w = Tr(w) 𝟏 − w` of (b) gives `gτ = τg` from `g 𝟏 = 𝟏` directly.

## References

* K. McCrimmon, *The Freudenthal–Springer–Tits constructions of exceptional Jordan algebras*,
  Trans. Amer. Math. Soc. 139 (1969), Sect. 5, Thm. 6 (the first Tits construction on `M₃(ℂ)`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Measure

open Challenge.EntangledLoops

/-! ## Notation of the section -/

/-- The trace `Tr z = ⟪𝟏, z⟫` (the trace of the first block). -/
def trUnit (z : Space 3 3) : ℂ := ⟪one, z⟫_ℂ

/-- The exchange `S(X, Y, Z) = (X, Z, Y)` of blocks 1 and 2. -/
def swapBlocks (x : Space 3 3) : Space 3 3 := ofBlocks ![block x 0, block x 2, block x 1]

/-- The polarized sharp map `w ♯ z = (w + z)^# − w^# − z^#`. -/
def sharpPol (w z : Space 3 3) : Space 3 3 := sharpMap (w + z) - sharpMap w - sharpMap z

/-- The inner product on `ℂ²⁷` by its three blocks. -/
theorem inner_eq_trace3 (x y : Space 3 3) :
    ⟪x, y⟫_ℂ = ((block x 0)ᴴ * block y 0).trace + ((block x 1)ᴴ * block y 1).trace +
      ((block x 2)ᴴ * block y 2).trace := by
  rw [Core.inner_eq_sum_trace, Fin.sum_univ_three]

/-! ## The conjugation `τ` (the recovered Jordan product) -/

/-- Block 0 of `τx` is `X†`. -/
@[simp] theorem block_tauMap_zero (x : Space 3 3) : block (tauMap x) 0 = (block x 0)ᴴ := rfl
/-- Block 1 of `τx` is `Z†`. -/
@[simp] theorem block_tauMap_one (x : Space 3 3) : block (tauMap x) 1 = (block x 2)ᴴ := rfl
/-- Block 2 of `τx` is `Y†`. -/
@[simp] theorem block_tauMap_two (x : Space 3 3) : block (tauMap x) 2 = (block x 1)ᴴ := rfl

/-- `τ` is additive. -/
theorem tauMap_add (x y : Space 3 3) : tauMap (x + y) = tauMap x + tauMap y := by
  apply Core.ext_block; intro l; fin_cases l <;> simp [Matrix.conjTranspose_add]

/-- `τ` is conjugate-homogeneous. -/
theorem tauMap_smul (c : ℂ) (x : Space 3 3) : tauMap (c • x) = conj c • tauMap x := by
  apply Core.ext_block; intro l; fin_cases l <;> simp [Matrix.conjTranspose_smul]

/-- `τ` commutes with negation. -/
theorem tauMap_neg (x : Space 3 3) : tauMap (-x) = -tauMap x := by
  apply Core.ext_block; intro l; fin_cases l <;> simp [Matrix.conjTranspose_neg]

/-- `τ` commutes with subtraction. -/
theorem tauMap_sub (x y : Space 3 3) : tauMap (x - y) = tauMap x - tauMap y := by
  apply Core.ext_block; intro l; fin_cases l <;> simp [Matrix.conjTranspose_sub]

/-- `τ 0 = 0`. -/
theorem tauMap_zero : tauMap 0 = 0 := by
  apply Core.ext_block; intro l; fin_cases l <;> simp

/-- `τ` is an involution. -/
theorem tauMap_tauMap (x : Space 3 3) : tauMap (tauMap x) = x := by
  apply Core.ext_block; intro l; fin_cases l <;> simp

/-- `τ` is antiunitary: `⟪τx, τy⟫ = ⟪y, x⟫ = conj ⟪x, y⟫`. -/
theorem inner_tauMap_tauMap (x y : Space 3 3) : ⟪tauMap x, tauMap y⟫_ℂ = ⟪y, x⟫_ℂ := by
  rw [inner_eq_trace3, inner_eq_trace3]
  simp only [block_tauMap_zero, block_tauMap_one, block_tauMap_two, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.trace_mul_comm (block x 0), Matrix.trace_mul_comm (block x 2),
    Matrix.trace_mul_comm (block x 1)]
  ring

/-- `τ` preserves the norm. -/
theorem norm_tauMap (x : Space 3 3) : ‖tauMap x‖ = ‖x‖ := by
  have h := inner_tauMap_tauMap x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖tauMap x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- `τ` fixes the unit `𝟏`. -/
theorem tauMap_one : tauMap one = one := by
  apply Core.ext_block; intro l; fin_cases l <;> simp [one]

/-- `τ` fixes `e₀ = 𝟏/√3`. -/
theorem tauMap_e0 : tauMap e0 = e0 := by
  rw [e0, tauMap_smul, tauMap_one]
  congr 1
  simp [Complex.conj_ofReal]

/-- `τ` fixes `(E₁₁, 0, 0)`. -/
theorem tauMap_E11 : tauMap E11 = E11 := by
  apply Core.ext_block; intro l; fin_cases l <;> simp [E11]

/-- The recovered Jordan product: the pairing `⟪τ w, z⟫ = tr(W₀Z₀) + tr(W₂Z₁) + tr(W₁Z₂)` (blocks indexed from `0`). -/
theorem inner_tauMap_eq_trace (w z : Space 3 3) :
    ⟪tauMap w, z⟫_ℂ = (block w 0 * block z 0).trace + (block w 2 * block z 1).trace +
      (block w 1 * block z 2).trace := by
  rw [inner_eq_trace3]
  simp only [block_tauMap_zero, block_tauMap_one, block_tauMap_two,
    Matrix.conjTranspose_conjTranspose]

/-- The recovered Jordan product: the pairing `⟪τ w, z⟫` is symmetric. -/
theorem tau_pairing_symm (w z : Space 3 3) : ⟪tauMap w, z⟫_ℂ = ⟪tauMap z, w⟫_ℂ := by
  rw [inner_tauMap_eq_trace, inner_tauMap_eq_trace, Matrix.trace_mul_comm (block w 0),
    Matrix.trace_mul_comm (block w 2), Matrix.trace_mul_comm (block w 1)]
  ring

/-- The pairing `⟪τ w, z⟫` is complex linear in `w`. -/
theorem tau_pairing_smul_left (c : ℂ) (w z : Space 3 3) :
    ⟪tauMap (c • w), z⟫_ℂ = c * ⟪tauMap w, z⟫_ℂ := by
  rw [tauMap_smul, inner_smul_left, Complex.conj_conj]

/-- The pairing `⟪τ w, z⟫` is additive in `w`. -/
theorem tau_pairing_add_left (w w' z : Space 3 3) :
    ⟪tauMap (w + w'), z⟫_ℂ = ⟪tauMap w, z⟫_ℂ + ⟪tauMap w', z⟫_ℂ := by
  rw [tauMap_add, inner_add_left]

/-- The recovered Jordan product: the fixed space `J = {(X, Y, Y†) : X = X†}`. -/
theorem J_eq : Jset = {x | (block x 0)ᴴ = block x 0 ∧ block x 2 = (block x 1)ᴴ} := by
  ext x
  simp only [Jset, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨by simpa using congrArg (fun y => block y 0) h, ?_⟩
    have h2 := congrArg (fun y => block y 2) h
    simp only [block_tauMap_two] at h2
    rw [← h2]
  · rintro ⟨h0, h2⟩
    apply Core.ext_block; intro l
    fin_cases l
    · simpa using h0
    · simp [h2]
    · simp [h2]

/-- On `J`, `⟪τx, x⟫ = ‖x‖²`. -/
theorem tau_pairing_self_of_mem_J {x : Space 3 3} (hx : x ∈ Jset) :
    ⟪tauMap x, x⟫_ℂ = (‖x‖ ^ 2 : ℝ) := by
  have hx' : tauMap x = x := hx
  rw [hx', inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-! ## The sharp map and the cubic -/

/-- Two vectors with the same inner square have the same norm. -/
theorem norm_eq_of_inner_self_eq {x y : Space 3 3} (h : ⟪x, x⟫_ℂ = ⟪y, y⟫_ℂ) : ‖x‖ = ‖y‖ := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- Block 0 of `S x`. -/
@[simp] theorem block_swapBlocks_zero (x : Space 3 3) : block (swapBlocks x) 0 = block x 0 := rfl
/-- Block 1 of `S x` is block 2 of `x`. -/
@[simp] theorem block_swapBlocks_one (x : Space 3 3) : block (swapBlocks x) 1 = block x 2 := rfl
/-- Block 2 of `S x` is block 1 of `x`. -/
@[simp] theorem block_swapBlocks_two (x : Space 3 3) : block (swapBlocks x) 2 = block x 1 := rfl

/-- `S` is an involution. -/
theorem swapBlocks_swapBlocks (x : Space 3 3) : swapBlocks (swapBlocks x) = x := by
  apply Core.ext_block; intro l; fin_cases l <;> rfl

/-- `x^# = S q(x)`: the sharp map is `qMap` followed by the exchange of blocks 1 and 2. -/
theorem sharpMap_eq_swap_qMap (x : Space 3 3) : sharpMap x = swapBlocks (qMap x) := by
  apply Core.ext_block; intro l; fin_cases l <;> rfl

/-- `S` preserves the norm. -/
theorem norm_swapBlocks (x : Space 3 3) : ‖swapBlocks x‖ = ‖x‖ := by
  apply norm_eq_of_inner_self_eq
  rw [inner_eq_trace3, inner_eq_trace3]
  simp only [block_swapBlocks_zero, block_swapBlocks_one, block_swapBlocks_two]
  ring

/-- `x^# = 0` iff `q(x) = 0`. -/
theorem sharpMap_eq_zero_iff (x : Space 3 3) : sharpMap x = 0 ↔ qMap x = 0 := by
  rw [sharpMap_eq_swap_qMap]
  constructor
  · intro h
    rw [← swapBlocks_swapBlocks (qMap x), h]
    apply Core.ext_block; intro l; fin_cases l <;> rfl
  · intro h; rw [h]
    apply Core.ext_block; intro l; fin_cases l <;> rfl

/-- `|x^#| = |q(x)|`. -/
theorem norm_sharpMap (x : Space 3 3) : ‖sharpMap x‖ = ‖qMap x‖ := by
  rw [sharpMap_eq_swap_qMap, norm_swapBlocks]

/-- The sharp map is quadratic: `(c x)^# = c² x^#`. -/
theorem sharpMap_smul (c : ℂ) (x : Space 3 3) : sharpMap (c • x) = c ^ 2 • sharpMap x := by
  apply Core.ext_block; intro l
  ext i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [sharpMap, Matrix.adjugate_fin_three, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The cubic is homogeneous: `N(c x) = c³ N(x)`. -/
theorem Ncubic_smul (c : ℂ) (x : Space 3 3) : Ncubic (c • x) = c ^ 3 * Ncubic x := by
  simp only [Ncubic, Core.block_smul, Matrix.det_smul, Fintype.card_fin, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul]
  ring

/-- `N(𝟏) = 1`. -/
theorem Ncubic_one : Ncubic one = 1 := by
  simp [Ncubic, one]

/-- `𝟏^# = 𝟏`. -/
theorem sharpMap_one : sharpMap one = one := by
  apply Core.ext_block; intro l; fin_cases l <;> simp [sharpMap, one]

/-- `(E₁₁, 0, 0)` is a zero of `q`. -/
theorem qMap_E11 : qMap E11 = 0 := by
  apply Core.ext_block; intro l
  ext i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [qMap, E11, Matrix.adjugate_fin_three, Matrix.single]

/-- `Tr z` is the trace of the first block. -/
theorem trUnit_eq_trace (z : Space 3 3) : trUnit z = (block z 0).trace := by
  simp [trUnit, inner_eq_trace3, one]

/-- `Tr 𝟏 = 3`. -/
theorem trUnit_one : trUnit one = 3 := by
  simp [trUnit_eq_trace, one]

/-- `|𝟏| = √3`. -/
theorem norm_one : ‖one‖ = Real.sqrt 3 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  have : ⟪one, one⟫_ℂ = 3 := trUnit_one
  rw [this]; simp

/-- `e₀` is a unit vector. -/
theorem norm_e0 : ‖e0‖ = 1 := by
  rw [e0, norm_smul, norm_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact inv_mul_cancel₀ (by positivity)

/-- `(E₁₁, 0, 0)` is a unit vector. -/
theorem norm_E11 : ‖E11‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  have : ⟪E11, E11⟫_ℂ = 1 := by
    rw [inner_eq_trace3]
    simp [E11, Matrix.trace_fin_three, Matrix.mul_apply, Matrix.single]
  rw [this]; simp

/-- `r(c x) = ‖c‖⁴ r(x)`. -/
theorem rDet_smul (c : ℂ) (x : Space 3 3) : rDet (c • x) = ‖c‖ ^ 4 * rDet x := by
  rw [Triangle.rDet_eq, Triangle.rDet_eq, Triangle.qMap_smul, norm_smul, norm_pow]
  ring

/-- `⟪E₁₁, E₁₁⟫ = 1`. -/
theorem inner_E11_self : ⟪E11, E11⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_E11]
  simp

/-- `(E₁₁, 0, 0)` is a coherent state of `Π₂₇`. -/
theorem isCoherent_E11 : IsCoherent E11 :=
  (Triangle.isCoherent_iff E11).2 ⟨norm_E11, Measure.qMap_E11⟩

/-- The exchange `S` of blocks 1 and 2 preserves the inner product. -/
theorem inner_swapBlocks (a b : Space 3 3) : ⟪swapBlocks a, swapBlocks b⟫_ℂ = ⟪a, b⟫_ℂ := by
  rw [inner_eq_trace3, inner_eq_trace3]
  simp only [block_swapBlocks_zero, block_swapBlocks_one, block_swapBlocks_two]
  ring

/-- The cubic along a line: `N(x + s z) = N(x) + s ⟪τ x^#, z⟫ + s² ⟪τ z^#, x⟫ + s³ N(z)`. -/
theorem Ncubic_add_smul (x z : Space 3 3) (s : ℂ) :
    Ncubic (x + s • z) = Ncubic x + s * ⟪tauMap (sharpMap x), z⟫_ℂ +
      s ^ 2 * ⟪tauMap (sharpMap z), x⟫_ℂ + s ^ 3 * Ncubic z := by
  rw [inner_tauMap_eq_trace, inner_tauMap_eq_trace]
  simp only [Ncubic, sharpMap, Core.block_ofBlocks, Core.block_add, Core.block_smul, Triangle.det_add_smul_three,
    Triangle.trace_mul_mul_add_smul_three, Matrix.sub_mul, Matrix.trace_sub, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  -- bring the cyclically permuted traces to a common form
  rw [Matrix.trace_mul_cycle (block x 1) (block x 2) (block z 0),
    Matrix.trace_mul_cycle (block x 0) (block z 1) (block x 2),
    Matrix.trace_mul_cycle (block z 1) (block z 2) (block x 0),
    Matrix.trace_mul_cycle (block z 0) (block x 1) (block z 2)]
  ring

/-! ## Trace and sharp map: linear facts -/

/-- `Tr` is additive. -/
theorem trUnit_add (x y : Space 3 3) : trUnit (x + y) = trUnit x + trUnit y := inner_add_right _ _ _

/-- `Tr` commutes with subtraction. -/
theorem trUnit_sub (x y : Space 3 3) : trUnit (x - y) = trUnit x - trUnit y := inner_sub_right _ _ _

/-- `Tr` is complex linear. -/
theorem trUnit_smul (c : ℂ) (x : Space 3 3) : trUnit (c • x) = c * trUnit x := inner_smul_right _ _ _

/-- `Tr(τ z) = conj (Tr z)`. -/
theorem trUnit_tauMap (z : Space 3 3) : trUnit (tauMap z) = conj (trUnit z) := by
  rw [trUnit, ← tauMap_one, inner_tauMap_tauMap, ← inner_conj_symm]; rfl

/-- `(τx)^# = τ(x^#)`. -/
theorem sharpMap_tauMap (x : Space 3 3) : sharpMap (tauMap x) = tauMap (sharpMap x) := by
  apply Core.ext_block; intro l
  fin_cases l <;>
    simp [sharpMap, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.adjugate_conjTranspose]

/-- `Tr(x^#) = (Tr(x)² − ⟪τx, x⟫)/2`. -/
theorem trUnit_sharpMap (x : Space 3 3) :
    trUnit (sharpMap x) = (trUnit x ^ 2 - ⟪tauMap x, x⟫_ℂ) / 2 := by
  rw [trUnit_eq_trace, trUnit_eq_trace, inner_tauMap_eq_trace]
  simp [sharpMap, Matrix.adjugate_fin_three, Matrix.trace_fin_three, Matrix.mul_apply,
    Fin.sum_univ_three]
  ring

/-- `𝟏 ♯ w = Tr(w) 𝟏 − w`. -/
theorem sharpPol_one_left (w : Space 3 3) : sharpPol one w = trUnit w • one - w := by
  rw [trUnit_eq_trace]
  apply Core.ext_block; intro l
  ext i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [sharpPol, sharpMap, one, Matrix.adjugate_fin_three, Matrix.trace_fin_three,
      Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- `⟪τw, z⟫ = Tr(w) Tr(z) − Tr(w ♯ z)`. -/
theorem tau_pairing_eq_tr_sharpPol (w z : Space 3 3) :
    ⟪tauMap w, z⟫_ℂ = trUnit w * trUnit z - trUnit (sharpPol w z) := by
  rw [trUnit_eq_trace, trUnit_eq_trace, trUnit_eq_trace, inner_tauMap_eq_trace]
  simp [sharpPol, sharpMap, Matrix.adjugate_fin_three, Matrix.trace_fin_three, Matrix.mul_apply,
    Fin.sum_univ_three]
  ring

/-! ## The Jordan square (the Jordan square formula) -/

/-- The Jordan square is quadratic. -/
theorem jsq_smul (c : ℂ) (x : Space 3 3) : jsq (c • x) = c ^ 2 • jsq x := by
  have h1 : ⟪one, c • x⟫_ℂ = c * trUnit x := trUnit_smul c x
  have h2 : ⟪one, sharpMap (c • x)⟫_ℂ = c ^ 2 * trUnit (sharpMap x) := by
    rw [sharpMap_smul]; exact trUnit_smul _ _
  simp only [jsq, h1, sharpMap_smul, inner_smul_right, trUnit, smul_sub, smul_add, smul_smul]
  congr 2; ring_nf

/-- The polarized product on the diagonal is the square: `x ∘ x = x^# + Tr(x) x − Tr(x^#) 𝟏`. -/
theorem jmul_self (x : Space 3 3) : jmul x x = jsq x := by
  rw [jmul, ← two_smul ℂ x, jsq_smul]
  module

/-- The polarized Jordan product is commutative. -/
theorem jmul_comm (x y : Space 3 3) : jmul x y = jmul y x := by
  rw [jmul, jmul, add_comm x y, sub_right_comm]

/-- `τ` commutes with the Jordan square. -/
theorem tauMap_jsq (x : Space 3 3) : tauMap (jsq x) = jsq (tauMap x) := by
  have h1 := trUnit_tauMap x
  have h2 := trUnit_tauMap (sharpMap x)
  simp only [trUnit] at h1 h2
  rw [jsq, jsq, tauMap_sub, tauMap_add, tauMap_smul, tauMap_smul, tauMap_one, sharpMap_tauMap,
    h1, h2]

/-- `τ` commutes with the Jordan product. -/
theorem tauMap_jmul (x y : Space 3 3) : tauMap (jmul x y) = jmul (tauMap x) (tauMap y) := by
  rw [jmul, jmul, tauMap_smul, tauMap_sub, tauMap_sub, tauMap_jsq, tauMap_jsq, tauMap_jsq,
    tauMap_add]
  congr 1
  simp [map_ofNat]

/-- `J` is closed under the Jordan product. -/
theorem jmul_mem_Jset {x y : Space 3 3} (hx : x ∈ Jset) (hy : y ∈ Jset) : jmul x y ∈ Jset := by
  have hx' : tauMap x = x := hx
  have hy' : tauMap y = y := hy
  show tauMap (jmul x y) = jmul x y
  rw [tauMap_jmul, hx', hy']

/-! ## The test `Π₂₇` through the polar form of `q` -/

/-- The symmetric bilinear form of `q`: `qPolar w z = ((q(w + z) − q w − q z))/2`, by blocks. -/
def qPolar (w z : Space 3 3) : Space 3 3 := ofBlocks ![
  (1 / 2 : ℂ) • ((block w 0 + block z 0).adjugate - (block w 0).adjugate - (block z 0).adjugate -
    (block w 1 * block z 2 + block z 1 * block w 2)),
  (1 / 2 : ℂ) • ((block w 1 + block z 1).adjugate - (block w 1).adjugate - (block z 1).adjugate -
    (block w 2 * block z 0 + block z 2 * block w 0)),
  (1 / 2 : ℂ) • ((block w 2 + block z 2).adjugate - (block w 2).adjugate - (block z 2).adjugate -
    (block w 0 * block z 1 + block z 0 * block w 1))]

/-- `Q : (ℂ²⁷)^{⊗2} → ℂ²⁷`, `Q T = ∑_{a,b} T_{ab} qPolar(e_a, e_b)`; on `Sym²` it is the linear map
with `Q(x ⊗ x) = q(x)`. -/
def Qmap (T : Copies 3 3 2) : Space 3 3 :=
  ∑ a, ∑ b, T ![a, b] • qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)

/-- `Q† v`, the vector of `Sym² ℂ²⁷` representing `x ↦ ⟪v, q x⟫`. -/
def Qadj (v : Space 3 3) : Copies 3 3 2 :=
  ∑ a, ∑ b, ⟪qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1), v⟫_ℂ •
    symTensor (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)

/-- Every vector is the sum of its coordinates times the basis vectors. -/
theorem sum_single {ι : Type} [Fintype ι] [DecidableEq ι] (x : EuclideanSpace ℂ ι) :
    ∑ a, x a • EuclideanSpace.single a (1 : ℂ) = x := by
  ext p
  simp [Pi.single_apply]

/-- A sum over pairs `ι : Fin 2 → α` is a double sum over `![a, b]`. -/
theorem sum_fin_two_fun {α : Type} [Fintype α] (f : (Fin 2 → α) → ℂ) :
    ∑ ι, f ι = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv α).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- The polarized adjugate `adj(A + B) − adj A − adj B`, bilinear in `A` and `B`. -/
def adjPol (A B : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (A + B).adjugate - A.adjugate - B.adjugate

/-- `adjPol` is additive in its first argument. -/
theorem adjPol_add_left (A A' B : Matrix (Fin 3) (Fin 3) ℂ) :
    adjPol (A + A') B = adjPol A B + adjPol A' B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjPol, Matrix.adjugate_fin_three] <;> ring

/-- `adjPol` is complex linear in its first argument. -/
theorem adjPol_smul_left (c : ℂ) (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    adjPol (c • A) B = c • adjPol A B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjPol, Matrix.adjugate_fin_three] <;> ring

/-- `adjPol` is symmetric. -/
theorem adjPol_comm (A B : Matrix (Fin 3) (Fin 3) ℂ) : adjPol A B = adjPol B A := by
  rw [adjPol, adjPol, add_comm A B, sub_right_comm]

/-- `adjPol A A = 2 adj A`. -/
theorem adjPol_self (A : Matrix (Fin 3) (Fin 3) ℂ) : adjPol A A = (2 : ℂ) • A.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjPol, Matrix.adjugate_fin_three] <;> ring

/-- Block 0 of `qPolar w z`. -/
theorem block_qPolar_zero (w z : Space 3 3) : block (qPolar w z) 0 =
    (1 / 2 : ℂ) • (adjPol (block w 0) (block z 0) - (block w 1 * block z 2 + block z 1 * block w 2)) :=
  rfl

/-- Block 1 of `qPolar w z`. -/
theorem block_qPolar_one (w z : Space 3 3) : block (qPolar w z) 1 =
    (1 / 2 : ℂ) • (adjPol (block w 1) (block z 1) - (block w 2 * block z 0 + block z 2 * block w 0)) :=
  rfl

/-- Block 2 of `qPolar w z`. -/
theorem block_qPolar_two (w z : Space 3 3) : block (qPolar w z) 2 =
    (1 / 2 : ℂ) • (adjPol (block w 2) (block z 2) - (block w 0 * block z 1 + block z 0 * block w 1)) :=
  rfl

/-- `qPolar` is additive in its first argument. -/
theorem qPolar_add_left (w w' z : Space 3 3) :
    qPolar (w + w') z = qPolar w z + qPolar w' z := by
  apply Core.ext_block; intro l
  fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, block_qPolar_zero, block_qPolar_one,
      block_qPolar_two, Core.block_add, adjPol_add_left, add_mul, mul_add] <;> module

/-- `qPolar` is complex linear in its first argument. -/
theorem qPolar_smul_left (c : ℂ) (w z : Space 3 3) : qPolar (c • w) z = c • qPolar w z := by
  apply Core.ext_block; intro l
  fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, block_qPolar_zero, block_qPolar_one,
      block_qPolar_two, Core.block_smul, adjPol_smul_left, Matrix.smul_mul, Matrix.mul_smul] <;> module

/-- `qPolar` is symmetric. -/
theorem qPolar_comm (w z : Space 3 3) : qPolar w z = qPolar z w := by
  apply Core.ext_block; intro l
  fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, block_qPolar_zero, block_qPolar_one,
      block_qPolar_two] <;> rw [adjPol_comm, add_comm (block w _ * _)]

/-- `qPolar x x = q(x)`. -/
theorem qPolar_self (x : Space 3 3) : qPolar x x = qMap x := by
  apply Core.ext_block; intro l
  fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, block_qPolar_zero, block_qPolar_one,
      block_qPolar_two, adjPol_self, qMap, Core.block_ofBlocks] <;> simp <;> module

/-- `qPolar` as a bilinear map. -/
def qPolarBil : Space 3 3 →ₗ[ℂ] Space 3 3 →ₗ[ℂ] Space 3 3 :=
  LinearMap.mk₂ ℂ qPolar qPolar_add_left qPolar_smul_left
    (fun w z z' => by rw [qPolar_comm, qPolar_add_left, qPolar_comm z, qPolar_comm z'])
    (fun c w z => by rw [qPolar_comm, qPolar_smul_left, qPolar_comm])

/-- `qPolarBil` evaluates to `qPolar`. -/
theorem qPolarBil_apply (w z : Space 3 3) : qPolarBil w z = qPolar w z := rfl

/-- `qPolar` in coordinates. -/
theorem qPolar_eq_sum (w z : Space 3 3) :
    qPolar w z = ∑ a, ∑ b, (w a * z b) •
      qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
  conv_lhs => rw [← sum_single w, ← sum_single z]
  rw [← qPolarBil_apply]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul, qPolarBil_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

/-- `Q(x ⊗ x) = q(x)`. -/
theorem Qmap_tpow (x : Space 3 3) : Qmap (tpow 2 x) = qMap x := by
  rw [← qPolar_self, qPolar_eq_sum, Qmap]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [tpow, Fin.prod_univ_two]

/-- `Q(w ⊙ z) = qPolar(w, z)`. -/
theorem Qmap_symTensor (w z : Space 3 3) : Qmap (symTensor w z) = qPolar w z := by
  have h : qPolar w z = (1 / 2 : ℂ) • (qPolar w z + qPolar z w) := by
    rw [qPolar_comm z w]; module
  rw [h, qPolar_eq_sum, qPolar_eq_sum, ← Finset.sum_add_distrib, Finset.smul_sum, Qmap]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← add_smul, smul_smul]
  congr 1
  simp [symTensor]
  ring

/-- `w ⊙ z` lies in `Sym²`: it is `((w + z)^{⊗2} − w^{⊗2} − z^{⊗2})/2`. -/
theorem symTensor_mem_symSub (w z : Space 3 3) : symTensor w z ∈ symSub 3 3 2 := by
  have h : symTensor w z = (1 / 2 : ℂ) • (tpow 2 (w + z) - tpow 2 w - tpow 2 z) := by
    ext ι
    simp [symTensor, tpow, Fin.prod_univ_two]
    ring
  rw [h]
  have hm : ∀ y : Space 3 3, tpow 2 y ∈ symSub 3 3 2 := fun y =>
    Submodule.subset_span ⟨y, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ (hm _) (hm _)) (hm _))

/-- `Q† v` lies in `Sym²`. -/
theorem Qadj_mem_symSub (v : Space 3 3) : Qadj v ∈ symSub 3 3 2 :=
  Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (symTensor_mem_symSub _ _)

/-- A symmetrized pair of basis vectors. -/
theorem symTensor_single (a b : Idx 3 3) :
    symTensor (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      (1 / 2 : ℂ) • (EuclideanSpace.single ![a, b] 1 + EuclideanSpace.single ![b, a] 1) := by
  ext ι
  obtain ⟨u, v, rfl⟩ : ∃ u v, ι = ![u, v] :=
    ⟨ι 0, ι 1, by funext i; fin_cases i <;> rfl⟩
  have key : ∀ c d : Idx 3 3, (![u, v] = ![c, d]) ↔ (u = c ∧ v = d) := by
    intro c d
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [symTensor, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, key]
  by_cases hab : a = b <;> by_cases h1 : u = a <;> by_cases h2 : v = b <;> by_cases h3 : u = b <;>
    by_cases h4 : v = a <;> simp [hab, h1, h2, h3, h4] <;> ring

/-- The pairing of a symmetrized pair of basis vectors with a two-copy vector. -/
theorem inner_symTensor_single (a b : Idx 3 3) (T : Copies 3 3 2) :
    ⟪symTensor (EuclideanSpace.single a 1) (EuclideanSpace.single b 1), T⟫_ℂ =
      (T ![a, b] + T ![b, a]) / 2 := by
  rw [symTensor_single, inner_smul_left, inner_add_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left]
  simp [map_ofNat]
  ring

/-- `Q†` is the adjoint of `Q` on `Sym²`. -/
theorem inner_Qadj (v : Space 3 3) (T : Copies 3 3 2) : ⟪Qadj v, T⟫_ℂ = ⟪v, Qmap T⟫_ℂ := by
  rw [Qadj, Qmap, sum_inner, inner_sum]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_symTensor_single,
    inner_conj_symm]
  -- symmetrize the right side using `qPolar_comm`
  have hsym : ∀ a b, ⟪v, qPolar (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)⟫_ℂ =
      ⟪v, qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)⟫_ℂ := fun a b => by
    rw [qPolar_comm]
  have hswap : ∑ a, ∑ b, ⟪v, qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)⟫_ℂ *
      T ![b, a] = ∑ a, ∑ b, T ![a, b] *
        ⟪v, qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)⟫_ℂ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsym, mul_comm]
  have : ∑ a, ∑ b, ⟪v, qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)⟫_ℂ *
      ((T ![a, b] + T ![b, a]) / 2) = ∑ a, ∑ b, T ![a, b] *
        ⟪v, qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)⟫_ℂ := by
    simp only [mul_div_assoc', mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hswap]
    have h2 : ∑ a, ∑ b, ⟪v, qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)⟫_ℂ *
        T ![a, b] = ∑ a, ∑ b, T ![a, b] *
          ⟪v, qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)⟫_ℂ := by
      simp only [mul_comm]
    rw [h2]; ring
  exact this

/-- `Q† e_p` represents the entry `p` of `q`. -/
theorem represents_Qadj_single (p : Idx 3 3) :
    Represents (Qadj (EuclideanSpace.single p 1)) (qEntries p) := by
  refine ⟨Qadj_mem_symSub _, fun x => ?_⟩
  rw [inner_Qadj, Qmap_tpow, EuclideanSpace.inner_single_left]
  simp [qEntries]

/-- `Tr(qPolar w z) = (Tr w Tr z − ⟪τw, z⟫)/2`. -/
theorem trUnit_qPolar (w z : Space 3 3) :
    trUnit (qPolar w z) = (trUnit w * trUnit z - ⟪tauMap w, z⟫_ℂ) / 2 := by
  rw [trUnit_eq_trace, trUnit_eq_trace, trUnit_eq_trace, inner_tauMap_eq_trace]
  simp [qPolar, Matrix.adjugate_fin_three, Matrix.trace_fin_three, Matrix.mul_apply,
    Fin.sum_univ_three]
  ring

/-- `Q` of a basis vector of `(ℂ²⁷)^{⊗2}`. -/
theorem Qmap_single (a b : Idx 3 3) :
    Qmap (EuclideanSpace.single ![a, b] 1) =
      qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
  have key : ∀ c d : Idx 3 3, (![c, d] = ![a, b]) ↔ (c = a ∧ d = b) := by
    intro c d
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [Qmap, PiLp.single_apply, key, ite_and, ite_smul, one_smul, zero_smul]
  simp

/-- The coordinates of `Q† v`. -/
theorem Qadj_apply (v : Space 3 3) (a b : Idx 3 3) :
    Qadj v ![a, b] = ⟪qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1), v⟫_ℂ := by
  have h := inner_Qadj v (EuclideanSpace.single ![a, b] 1)
  rw [Qmap_single, ← inner_conj_symm, EuclideanSpace.inner_single_left] at h
  rw [← inner_conj_symm, ← h]
  simp

/-- Linearity of `qPolar` in its second argument, in coordinates. -/
theorem sum_smul_qPolar_right (w y : Space 3 3) :
    ∑ b, y b • qPolar w (EuclideanSpace.single b 1) = qPolar w y := by
  conv_rhs => rw [← sum_single y]
  rw [← qPolarBil_apply, map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul, qPolarBil_apply]

/-- Taking a block is additive. -/
def blockHom (l : Fin 3) : Space 3 3 →+ Matrix (Fin 3) (Fin 3) ℂ :=
  AddMonoidHom.mk' (fun x => block x l) fun x y => Core.block_add x y l

/-- The block of a finite sum is the sum of the blocks. -/
theorem block_sum {ι : Type} (s : Finset ι) (f : ι → Space 3 3) (l : Fin 3) :
    block (∑ a ∈ s, f a) l = ∑ a ∈ s, block (f a) l :=
  map_sum (blockHom l) f s

/-- The blocks of a basis vector. -/
theorem block_single (m i j l : Fin 3) :
    block (EuclideanSpace.single (m, i, j) (1 : ℂ)) l = if l = m then Matrix.single i j 1 else 0 := by
  ext a b
  by_cases hl : l = m <;> by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [block, PiLp.single_apply, Matrix.single, hl, ha, hb] <;> grind

/-- `E_{ij}† = E_{ji}`. -/
theorem conjTranspose_single_one (i j : Fin 3) :
    (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i 1 := by
  ext a b
  by_cases ha : a = j <;> by_cases hb : b = i <;>
    simp [Matrix.single, Matrix.conjTranspose_apply, ha, hb, and_comm]

/-- `adjPol A 0 = 0`. -/
theorem adjPol_zero_right (A : Matrix (Fin 3) (Fin 3) ℂ) : adjPol A 0 = 0 := by
  simp [adjPol, Matrix.adjugate_zero]

/-- `adjPol 0 B = 0`. -/
theorem adjPol_zero_left (B : Matrix (Fin 3) (Fin 3) ℂ) : adjPol 0 B = 0 := by
  simp [adjPol, Matrix.adjugate_zero]

/-- `∑_{i,j} adjPol(E_{ij}, E_{ji}) = −2 I`. -/
theorem sum_adjPol_single : ∑ i : Fin 3, ∑ j : Fin 3,
    adjPol (Matrix.single i j (1 : ℂ)) (Matrix.single j i 1) = (-2 : ℂ) • 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, adjPol, Matrix.adjugate_fin_three, Matrix.single] <;> norm_num

/-- `∑_{i,j} E_{ij} E_{ji} = 3 I`. -/
theorem sum_single_mul_single_left : ∑ i : Fin 3, ∑ j : Fin 3,
    Matrix.single i j (1 : ℂ) * Matrix.single j i 1 = (3 : ℂ) • 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, Matrix.single, Matrix.mul_apply] <;> norm_num

/-- `∑_{i,j} E_{ji} E_{ij} = 3 I`. -/
theorem sum_single_mul_single_right : ∑ i : Fin 3, ∑ j : Fin 3,
    Matrix.single j i (1 : ℂ) * Matrix.single i j 1 = (3 : ℂ) • 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, Matrix.single, Matrix.mul_apply]

/-- The contraction `∑_a qPolar(e_a, τ e_a) = −4 𝟏`. -/
theorem sum_qPolar_single_tau :
    ∑ a, qPolar (EuclideanSpace.single a 1) (tauMap (EuclideanSpace.single a 1)) =
      (-4 : ℂ) • one := by
  apply Core.ext_block; intro l
  rw [block_sum, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fintype.sum_prod_type]
  fin_cases l
  · simp only [Fin.zero_eta, block_qPolar_zero, block_tauMap_zero, block_tauMap_one,
      block_tauMap_two, block_single]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.conjTranspose_zero,
      conjTranspose_single_one, adjPol_zero_right, mul_zero, add_zero, zero_add, zero_sub, sub_zero, smul_neg,
      ← Finset.smul_sum, Finset.sum_neg_distrib, sum_adjPol_single, sum_single_mul_single_left,
      sum_single_mul_single_right, Core.block_smul, one, Core.block_ofBlocks]
    simp only [Fin.isValue, Matrix.cons_val_zero, smul_smul]
    module
  · simp only [Fin.mk_one, block_qPolar_one, block_tauMap_zero, block_tauMap_one,
      block_tauMap_two, block_single]
    simp [adjPol_zero_left, adjPol_zero_right, one]
  · simp only [Fin.reduceFinMk, block_qPolar_two, block_tauMap_zero, block_tauMap_one,
      block_tauMap_two, block_single]
    simp [adjPol_zero_left, adjPol_zero_right, one]

/-- `q(𝟏) = 𝟏`. -/
theorem qMap_one : qMap one = one := by
  apply Core.ext_block; intro l; fin_cases l <;> simp [qMap, one]

/-- The coefficients of `Q† 𝟏`. -/
theorem inner_qPolar_single_one (a b : Idx 3 3) :
    ⟪qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1), one⟫_ℂ =
      (one a * one b - tauMap (EuclideanSpace.single a 1) b) / 2 := by
  rw [← inner_conj_symm]
  have h := trUnit_qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
  simp only [trUnit] at h
  rw [h, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  simp [map_div₀, map_ofNat]

/-- `Q Q† 𝟏 = (5/2) 𝟏`. -/
theorem Qmap_Qadj_one : Qmap (Qadj one) = (5 / 2 : ℂ) • one := by
  have h1 : ∑ a, ∑ b, (one a * one b) •
      qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) = one := by
    rw [← qPolar_eq_sum, qPolar_self, qMap_one]
  have h2 : ∑ a, ∑ b, tauMap (EuclideanSpace.single a 1) b •
      qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) = (-4 : ℂ) • one := by
    rw [← sum_qPolar_single_tau]
    exact Finset.sum_congr rfl fun a _ => sum_smul_qPolar_right _ _
  have hpt : ∀ a b, Qadj one ![a, b] •
      qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      (1 / 2 : ℂ) • ((one a * one b) •
        qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
        tauMap (EuclideanSpace.single a 1) b •
          qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) := by
    intro a b
    rw [Qadj_apply, inner_qPolar_single_one]
    module
  calc Qmap (Qadj one)
      = ∑ a, ∑ b, (1 / 2 : ℂ) • ((one a * one b) •
          qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
          tauMap (EuclideanSpace.single a 1) b •
            qPolar (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) := by
        simp only [Qmap, hpt]
    _ = (1 / 2 : ℂ) • (one - (-4 : ℂ) • one) := by
        simp only [← Finset.smul_sum, Finset.sum_sub_distrib, h1, h2]
    _ = (5 / 2 : ℂ) • one := by module

/-- `Q†` is linear: `Q† v = ∑_p v_p Q† e_p`. -/
theorem Qadj_eq_sum (v : Space 3 3) :
    Qadj v = ∑ p, v p • Qadj (EuclideanSpace.single p 1) := by
  simp only [Qadj, Finset.smul_sum, smul_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  conv_rhs => rw [← sum_single v]
  rw [inner_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [inner_smul_right, mul_comm]

/-- `Π₂₇ (𝟏 ⊗ 𝟏) = (2/5) Q† 𝟏`. -/
theorem pi27_tpow_one : Pi27 (tpow 2 one) = (2 / 5 : ℂ) • Qadj one := by
  rw [Pi27, formProj]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · refine Submodule.smul_mem _ _ ?_
    rw [Qadj_eq_sum]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, represents_Qadj_single p⟩)
  · intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨p, hp⟩ := hw
      obtain rfl := Core.represents_unique (represents_Qadj_single p) hp
      have e1 : ⟪tpow 2 one, Qadj (EuclideanSpace.single p 1)⟫_ℂ = conj (one p) := by
        rw [← inner_conj_symm, (represents_Qadj_single p).2, qEntries, qMap_one]
      have e2 : ⟪Qadj one, Qadj (EuclideanSpace.single p 1)⟫_ℂ = conj ((5 / 2 : ℂ) * one p) := by
        rw [← inner_conj_symm, inner_Qadj, Qmap_Qadj_one, EuclideanSpace.inner_single_left]
        simp
      rw [inner_sub_left, inner_smul_left, e1, e2]
      simp only [map_mul, map_div₀, map_ofNat]
      ring
    | zero => exact inner_zero_right _
    | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul c v _ hv => rw [inner_smul_right, hv, mul_zero]

/-! ## The sharp map formulas -/

/-- The sharp map formulas: the derivative of `N` along `z` is `⟪τ x^#, z⟫`, and `3 N(x) = ⟪τ x^#, x⟫`
(Euler's identity). -/
theorem sharp_a (x z : Space 3 3) :
    HasDerivAt (fun s : ℂ => Ncubic (x + s • z)) ⟪tauMap (sharpMap x), z⟫_ℂ 0 ∧
      3 * Ncubic x = ⟪tauMap (sharpMap x), x⟫_ℂ := by
  constructor
  · -- the cubic polynomial in `s` of `Ncubic_add_smul`
    have hf : (fun s : ℂ => Ncubic (x + s • z)) = fun s => Ncubic x +
        s * ⟪tauMap (sharpMap x), z⟫_ℂ + s ^ 2 * ⟪tauMap (sharpMap z), x⟫_ℂ +
        s ^ 3 * Ncubic z := funext fun s => Ncubic_add_smul x z s
    rw [hf]
    have h : HasDerivAt (fun s : ℂ => Ncubic x + s * ⟪tauMap (sharpMap x), z⟫_ℂ +
        s ^ 2 * ⟪tauMap (sharpMap z), x⟫_ℂ + s ^ 3 * Ncubic z)
        (0 + 1 * ⟪tauMap (sharpMap x), z⟫_ℂ + ((2 : ℕ) * (0 : ℂ) ^ (2 - 1)) *
          ⟪tauMap (sharpMap z), x⟫_ℂ + ((3 : ℕ) * (0 : ℂ) ^ (3 - 1)) * Ncubic z) 0 :=
      HasDerivAt.add (HasDerivAt.add (HasDerivAt.add (hasDerivAt_const (0 : ℂ) (Ncubic x))
        (HasDerivAt.mul_const (hasDerivAt_id' (0 : ℂ)) _))
        (HasDerivAt.mul_const (hasDerivAt_pow 2 (0 : ℂ)) _))
        (HasDerivAt.mul_const (hasDerivAt_pow 3 (0 : ℂ)) _)
    convert h using 1
    simp
  · -- Euler's identity, from the expansion at `s = 1` and `z = x`
    have h := Ncubic_add_smul x x 1
    rw [one_smul, ← two_smul ℂ x, Ncubic_smul] at h
    linear_combination h / 2

/-- The sharp map formulas: `𝟏 ♯ w = Tr(w) 𝟏 − w`, `Tr(x^#) = (Tr(x)² − ⟪τx, x⟫)/2` and
`(τx)^# = τ(x^#)`. -/
theorem sharp_b (w x : Space 3 3) :
    sharpPol one w = trUnit w • one - w ∧
      trUnit (sharpMap x) = (trUnit x ^ 2 - ⟪tauMap x, x⟫_ℂ) / 2 ∧
      sharpMap (tauMap x) = tauMap (sharpMap x) :=
  ⟨sharpPol_one_left w, trUnit_sharpMap x, sharpMap_tauMap x⟩

/-- The sharp map formulas: `⟪τw, z⟫ = Tr(w) Tr(z) − Tr(w ♯ z) = Tr(w) Tr(z) − 5 ⟪𝟏 ⊗ 𝟏, Π₂₇(w ⊙ z)⟫`. -/
theorem sharp_c (w z : Space 3 3) :
    ⟪tauMap w, z⟫_ℂ = trUnit w * trUnit z - trUnit (sharpPol w z) ∧
      ⟪tauMap w, z⟫_ℂ = trUnit w * trUnit z - 5 * ⟪tpow 2 one, Pi27 (symTensor w z)⟫_ℂ := by
  refine ⟨tau_pairing_eq_tr_sharpPol w z, ?_⟩
  -- `⟪𝟏 ⊗ 𝟏, Π₂₇ (w ⊙ z)⟫ = (2/5) ⟪𝟏, Q(w ⊙ z)⟫ = (2/5) Tr(qPolar w z)`
  have h : ⟪tpow 2 one, Pi27 (symTensor w z)⟫_ℂ = (2 / 5 : ℂ) * trUnit (qPolar w z) := by
    rw [Pi27, formProj, ← Submodule.inner_starProjection_left_eq_right, ← formProj, ← Pi27,
      pi27_tpow_one, inner_smul_left, inner_Qadj, Qmap_symTensor]
    simp only [map_div₀, map_ofNat, trUnit]
  rw [h, trUnit_qPolar]
  ring

/-- The sharp map formulas: if `q(x) = 0` then `Tr(x)² = ⟪τx, x⟫`, so `|Tr x| ≤ |x|`. -/
theorem sharp_d {x : Space 3 3} (hx : qMap x = 0) :
    trUnit x ^ 2 = ⟪tauMap x, x⟫_ℂ ∧ ‖trUnit x‖ ≤ ‖x‖ := by
  have hs : sharpMap x = 0 := (sharpMap_eq_zero_iff x).2 hx
  have h2 := trUnit_sharpMap x
  rw [hs, trUnit, inner_zero_right] at h2
  have hsq : trUnit x ^ 2 = ⟪tauMap x, x⟫_ℂ := by linear_combination -2 * h2
  refine ⟨hsq, ?_⟩
  have hle : ‖trUnit x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    calc ‖trUnit x‖ ^ 2 = ‖⟪tauMap x, x⟫_ℂ‖ := by rw [← hsq, norm_pow]
      _ ≤ ‖tauMap x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ = ‖x‖ ^ 2 := by rw [norm_tauMap, sq]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hle

/-- The sharp map formulas(e), first part: for `g` in compact `E₆`, `(g x)^# = τ g τ (x^#)`. -/
theorem sharp_e_sharp {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6) (x : Space 3 3) :
    sharpMap (g x) = tauMap (g (tauMap (sharpMap x))) := by
  -- differentiate `N(g(x + s z)) = N(x + s z)` at `s = 0`
  have hz : ∀ z, ⟪tauMap (sharpMap (g x)), g z⟫_ℂ = ⟪tauMap (sharpMap x), z⟫_ℂ := by
    intro z
    have h1 := (sharp_a (g x) (g z)).1
    have h2 := (sharp_a x z).1
    have hfun : (fun s : ℂ => Ncubic (g x + s • g z)) = fun s => Ncubic (x + s • z) := by
      funext s
      rw [← map_smul, ← map_add]
      exact hg _
    rw [hfun] at h1
    exact h1.unique h2
  -- hence `τ (g x)^# = g τ x^#`
  have key : tauMap (sharpMap (g x)) = g (tauMap (sharpMap x)) := by
    set d := tauMap (sharpMap (g x)) - g (tauMap (sharpMap x))
    have hd : ∀ z, ⟪d, g z⟫_ℂ = 0 := by
      intro z
      rw [inner_sub_left, hz, LinearIsometryEquiv.inner_map_map, sub_self]
    have := hd (g.symm d)
    rw [LinearIsometryEquiv.apply_symm_apply, inner_self_eq_zero] at this
    exact sub_eq_zero.1 this
  rw [← key, tauMap_tauMap]

/-- The sharp map formulas(e), second part: if moreover `g 𝟏 = 𝟏`, then `gτ = τg`, `(g x)^# = g x^#`,
`g` maps `J` onto `J`, and `g` preserves the Jordan product (an automorphism of `(J, ∘)`). -/
theorem sharp_e_fix {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6) (h1 : g one = one) :
    (∀ x, g (tauMap x) = tauMap (g x)) ∧ (∀ x, sharpMap (g x) = g (sharpMap x)) ∧
      Set.BijOn g Jset Jset ∧ ∀ x y, g (jmul x y) = jmul (g x) (g y) := by
  -- `h = τ g τ` is complex linear and `(g y)^# = h (y^#)`
  set h : Space 3 3 → Space 3 3 := fun y => tauMap (g (tauMap y)) with hh
  have hsharp : ∀ y, sharpMap (g y) = h (sharpMap y) := sharp_e_sharp hg
  have h_add : ∀ a b, h (a + b) = h a + h b := by
    intro a b; simp only [hh, tauMap_add, map_add]
  have h_sub : ∀ a b, h (a - b) = h a - h b := by
    intro a b; simp only [hh, tauMap_sub, map_sub]
  have h_smul : ∀ (c : ℂ) a, h (c • a) = c • h a := by
    intro c a; simp only [hh, tauMap_smul, map_smul, Complex.conj_conj]
  have h_one : h one = one := by simp only [hh, tauMap_one, h1]
  have htr : ∀ z, trUnit (g z) = trUnit z := by
    intro z; rw [trUnit, ← h1, LinearIsometryEquiv.inner_map_map]; rfl
  -- polarize at `𝟏` and use `𝟏 ♯ w = Tr(w) 𝟏 − w`: `g = h`
  have hgh : ∀ z, g z = h z := by
    intro z
    have hp : sharpPol (g one) (g z) = h (sharpPol one z) := by
      simp only [sharpPol, ← map_add, hsharp, h_sub]
    rw [h1, sharpPol_one_left, sharpPol_one_left, h_sub, h_smul, h_one, htr] at hp
    exact sub_right_injective hp
  have hcomm : ∀ x, g (tauMap x) = tauMap (g x) := by
    intro x; rw [hgh, hh]; simp only [tauMap_tauMap]
  have hsh : ∀ x, sharpMap (g x) = g (sharpMap x) := fun x => by rw [hsharp, hgh]
  have hjsq : ∀ x, g (jsq x) = jsq (g x) := by
    intro x
    have e1 : trUnit (g x) = trUnit x := htr x
    have e2 : trUnit (sharpMap (g x)) = trUnit (sharpMap x) := by rw [hsh, htr]
    simp only [trUnit] at e1 e2
    rw [jsq, jsq, map_sub, map_add, map_smul, map_smul, h1, ← hsh, e1, e2]
  refine ⟨hcomm, hsh, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    show tauMap (g x) = g x
    rw [← hcomm, show tauMap x = x from hx]
  · exact g.injective.injOn
  · intro y hy
    refine ⟨g.symm y, ?_, by simp⟩
    show tauMap (g.symm y) = g.symm y
    apply g.injective
    rw [hcomm, LinearIsometryEquiv.apply_symm_apply]
    exact hy
  · intro x y
    simp only [jmul, map_smul, map_sub, hjsq, map_add]

/-- The sharp map formulas(e), both parts. -/
theorem sharp_e {g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3} (hg : g ∈ compactE6) :
    (∀ x, sharpMap (g x) = tauMap (g (tauMap (sharpMap x)))) ∧
      (g one = one → (∀ x, g (tauMap x) = tauMap (g x)) ∧ (∀ x, sharpMap (g x) = g (sharpMap x)) ∧
        Set.BijOn g Jset Jset ∧ ∀ x y, g (jmul x y) = jmul (g x) (g y)) :=
  ⟨sharp_e_sharp hg, sharp_e_fix hg⟩

/-! ## `eq:prep:overlap` -/

/-- `eq:prep:overlap`: every coherent state `c` has `|⟨e₀, c⟩|² = |Tr c|²/3 ≤ 1/3`. -/
theorem overlap_e0 {c : Space 3 3} (hc : IsCoherent c) :
    ‖⟪e0, c⟫_ℂ‖ ^ 2 = ‖trUnit c‖ ^ 2 / 3 ∧ ‖trUnit c‖ ^ 2 / 3 ≤ 1 / 3 := by
  have hq : qMap c = 0 := (Triangle.Pi27_tpow_eq_zero_iff c).1 hc.2
  have hle := (sharp_d hq).2
  rw [hc.1] at hle
  have he : ⟪e0, c⟫_ℂ = ((Real.sqrt 3 : ℂ)⁻¹) * trUnit c := by
    rw [e0, inner_smul_left, trUnit]; simp [Complex.conj_ofReal]
  refine ⟨?_, ?_⟩
  · rw [he, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt (by norm_num)]
    ring
  · have : ‖trUnit c‖ ^ 2 ≤ 1 := by
      calc ‖trUnit c‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = 1 := one_pow 2
    linarith

end QuantumLoops.Measure
