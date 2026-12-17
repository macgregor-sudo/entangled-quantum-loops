/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EntangledLoops.Definitions

/-!
# The ten forms of the square as complex octonions

The complex octonions are modelled, as in the paper, by the Cayley–Dickson doubling
`𝕆_ℂ = M₂(ℂ) ⊕ M₂(ℂ)` of `M₂(ℂ)`, with product `(a, b)(c, d) = (ac − adj d · b, da + b · adj c)`
and norm `ν(a, b) = det a + det b`. For `x = (A, B, C, D)` in `H_{4,2}` put
`u = (A, i adj C)` and `v = (B, −iD)`. Then `ν(u) = ρ₁`, `ν(v) = ρ₂` and `uv = (P, i adj R)`, so
the ten forms of the square are `ν(u)`, `ν(v)` and the eight components of `uv`, and the relation
`det P − det R = ρ₁ρ₂` is the multiplicativity `ν(uv) = ν(u)ν(v)` (`prop:octonions`).

## Main results

* `octCNorm_mul`: `ν` is multiplicative on all of `𝕆_ℂ`.
* `spinor_bijective`, `frob_spinor`: `x ↦ (u, v)` is a bijection `H_{4,2} → 𝕆_ℂ ⊕ 𝕆_ℂ` that
  preserves the sum of the squared Frobenius norms; being linear, it is a unitary.
* `octCNorm_spinorU`, `octCNorm_spinorV`, `octCMul_spinor`: `prop:octonions`.
* `det_pForm_sub_det_rForm_of_octonions`: `thm:relation` recovered from
  `ν(uv) = ν(u)ν(v)`.
* `four_detection_eq_bryant`: the identity of the square orbit and nearest zeros,
  `2(|P|² + |R|² + |ρ₁|² + |ρ₂|²) = |ν(u)+ν(v)|² + |ν(u)−ν(v)|² + ‖2uv‖²_B`, whose left side is
  `4 r₁₀` by `eq:square:r10`.

## References

* T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups* (2000),
  Ch. 1: the Cayley–Dickson doubling and the multiplicativity of its norm.
* R. L. Bryant, *Notes on spinors in low dimension* (2020), Sect. 4: the norm `‖·‖_B`, in which
  the unit `(I, 0)` has length one.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate

open Challenge.EntangledLoops

namespace QuantumLoops.Square

/-- The complex octonions in the paper's model: pairs of complex `2 × 2` matrices. -/
abbrev OctC := Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ

/-- The Cayley–Dickson product `(a, b)(c, d) = (ac − adj d · b, da + b · adj c)`. -/
def octCMul (s t : OctC) : OctC :=
  (s.1 * t.1 - t.2.adjugate * s.2, t.2 * s.1 + s.2 * t.1.adjugate)

/-- The norm `ν(a, b) = det a + det b`. -/
def octCNorm (s : OctC) : ℂ := s.1.det + s.2.det

/-- `u = (A, i adj C)` for `x = (A, B, C, D)`. -/
def spinorU (x : Space 4 2) : OctC := (block x 0, Complex.I • (block x 2).adjugate)

/-- `v = (B, −iD)` for `x = (A, B, C, D)`. -/
def spinorV (x : Space 4 2) : OctC := (block x 1, -Complex.I • block x 3)

/-- Bryant's squared norm `‖s‖²_B = ½ |s|²`, half the squared Frobenius norm. -/
def bryantNormSq (s : OctC) : ℝ := (frob s.1 + frob s.2) / 2

/-- The norm `ν` of the complex octonions is multiplicative. -/
theorem octCNorm_mul (s t : OctC) : octCNorm (octCMul s t) = octCNorm s * octCNorm t := by
  obtain ⟨a, b⟩ := s
  obtain ⟨c, d⟩ := t
  simp only [octCMul, octCNorm]
  simp only [Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- `prop:octonions`: `x ↦ (u, v)` is a bijection from `H_{4,2}` onto `𝕆_ℂ ⊕ 𝕆_ℂ`. -/
theorem spinor_bijective : Function.Bijective (fun x : Space 4 2 => (spinorU x, spinorV x)) := by
  -- the inverse: `A = u₁`, `B = v₁`, `C = adj(−i u₂)`, `D = i v₂`
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun st => ofBlocks ![st.1.1, st.2.1, (-Complex.I • st.1.2).adjugate, Complex.I • st.2.2],
      fun x => ?_, fun st => ?_⟩
  · ext ⟨l, i, j⟩
    fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp [spinorU, spinorV, ofBlocks, block, Matrix.adjugate_fin_two, ← mul_assoc]
  · obtain ⟨⟨a, b⟩, c, d⟩ := st
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ext i j <;> fin_cases i <;>
      fin_cases j <;>
      simp [spinorU, spinorV, ofBlocks, block, Matrix.adjugate_fin_two, ← mul_assoc]

/-- `prop:octonions`: `x ↦ (u, v)` preserves the norm, the Frobenius norm on each component. -/
theorem frob_spinor (x : Space 4 2) :
    frob (spinorU x).1 + frob (spinorU x).2 + frob (spinorV x).1 + frob (spinorV x).2 =
      ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [frob, spinorU, spinorV, block, Matrix.adjugate_fin_two, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_four, norm_mul, norm_neg, Complex.norm_I, one_mul]
  ring

/-- `prop:octonions`: `ν(u) = ρ₁`. -/
theorem octCNorm_spinorU (x : Space 4 2) : octCNorm (spinorU x) = rho1 x := by
  simp only [octCNorm, spinorU, rho1]
  simp only [Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, smul_eq_mul]
  linear_combination (block x 2 0 0 * block x 2 1 1 - block x 2 0 1 * block x 2 1 0) *
    Complex.I_sq

/-- `prop:octonions`: `ν(v) = ρ₂`. -/
theorem octCNorm_spinorV (x : Space 4 2) : octCNorm (spinorV x) = rho2 x := by
  simp only [octCNorm, spinorV, rho2]
  simp only [Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul]
  linear_combination (block x 3 0 0 * block x 3 1 1 - block x 3 0 1 * block x 3 1 0) *
    Complex.I_sq

/-- `prop:octonions`: `uv = (P, i adj R)`. -/
theorem octCMul_spinor (x : Space 4 2) :
    octCMul (spinorU x) (spinorV x) = (pForm x, Complex.I • (rForm x).adjugate) := by
  -- the product rule: `uv = (AB − adj(−iD) · i adj C, −iD A + i adj C · adj B)`
  simp only [octCMul, spinorU, spinorV, pForm, rForm, Prod.mk.injEq]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j
  all_goals simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring

/-- `ν(uv) = det P − det R`. -/
theorem octCNorm_octCMul_spinor (x : Space 4 2) :
    octCNorm (octCMul (spinorU x) (spinorV x)) = (pForm x).det - (rForm x).det := by
  rw [octCMul_spinor]
  simp only [octCNorm]
  simp only [Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, smul_eq_mul]
  linear_combination (rForm x 0 0 * rForm x 1 1 - rForm x 0 1 * rForm x 1 0) * Complex.I_sq

/-- `thm:relation` read as `ν(uv) = ν(u) ν(v)`. -/
theorem det_pForm_sub_det_rForm_of_octonions (x : Space 4 2) :
    (pForm x).det - (rForm x).det = rho1 x * rho2 x := by
  rw [← octCNorm_octCMul_spinor, octCNorm_mul, octCNorm_spinorU, octCNorm_spinorV]

/-- The octonion unit `(I, 0)` has length one in Bryant's norm. -/
theorem bryantNormSq_one : bryantNormSq ((1 : Matrix (Fin 2) (Fin 2) ℂ), 0) = 1 := by
  simp [bryantNormSq, frob, Fin.sum_univ_two, Matrix.one_apply]

/-- The square orbit and nearest zeros, the identity: `2(|P|² + |R|² + |ρ₁|² + |ρ₂|²)`, which is `4 r₁₀` by
`eq:square:r10`, equals `|ν(u)+ν(v)|² + |ν(u)−ν(v)|² + ‖2uv‖²_B`. -/
theorem four_detection_eq_bryant (x : Space 4 2) :
    2 * (frob (pForm x) + frob (rForm x) + ‖rho1 x‖ ^ 2 + ‖rho2 x‖ ^ 2) =
      ‖octCNorm (spinorU x) + octCNorm (spinorV x)‖ ^ 2 +
        ‖octCNorm (spinorU x) - octCNorm (spinorV x)‖ ^ 2 +
        bryantNormSq ((2 : ℂ) • octCMul (spinorU x) (spinorV x)) := by
  rw [octCMul_spinor, octCNorm_spinorU, octCNorm_spinorV, norm_add_sq_real, norm_sub_sq_real]
  simp only [bryantNormSq, frob, Prod.smul_mk, Matrix.smul_apply, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, Fin.sum_univ_two, norm_mul,
    norm_neg, Complex.norm_I, Complex.norm_two]
  ring

end QuantumLoops.Square
