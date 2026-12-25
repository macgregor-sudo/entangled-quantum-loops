/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# On entangled quantum loops and the Cayley plane

One maximally entangled pair is in coherent superposition over the links of a consistently oriented loop
of `m` sites with `d` levels each. Link `ℓ` runs from site `ℓ` to site `ℓ + 1` cyclically.
The Hilbert space is `H = M_d(ℂ)^m`, the
`m`-tuples of complex `d × d` matrices, in coordinates (`Space m d`). Frames `g ∈ SU(d)^m` give
the reference state `ψ₀(g)`, with blocks `U_ℓ U_{ℓ+1}†`, normalized; the reversed state
`revState i g` changes the sign of block `i`. A `k`-copy test is an operator `0 ≤ E ≤ 1` on
`Symᵏ H`; it is unambiguous if it annihilates every `ψ₀(g)^{⊗k}`, and its power is the infimum of
the detection probabilities on reversed states. `pStar m d k` is the optimal power.

Conventions. Links are indexed by `Fin m` (`0, …, m-1`), with numbering starting at zero. In
the comments of the library `ψ₁, …, ψ_m` are the reversals of links `1, …, m`; link number `i + 1`
has Lean index `i`.
In the comments a triangle is a loop with three links and a square a loop with four. Where `d` is not
given, `d = 3` for the triangle and `d = 2` for the square; the paper speaks of three qutrit blocks and
four qubit blocks.
Tests are operators on the full coordinate space of `k` copies with `0 ≤ E ≤ symProj` (the zero
extension of a test on `Symᵏ H`). `⟪·,·⟫` is conjugate-linear in the first slot. The projectors
`Π₂₇`, `Π₈`, `Π₁₀`, `Π₁₁` are the orthogonal projectors onto the spans of the vectors representing
their quadratic forms (`formProj`). The objects attached to a unit maximizer `e` (`τ_e`, `x^{#_e}`,
`F_e`) are defined by explicit formulas whose pairing laws are clauses of `theorem_B_real`.

The statement file is independent of the solution. The ten initial results cover
tests on loops, the extreme orbits, the copy threshold and symmetries. The remaining
eight state the classification of forms, the weighted measurements, the determinant
in mode coordinates, the full compression, the recovered multiplication, the
maximum on the square and the two bounds for the reversal of a link.

Source credits. The following Apache-2.0 packages are earlier AI-generated work of Robert R. MacGregor.
From https://github.com/macgregor-sudo/cartan-cubic-planes at
`1757cc7c89275ab7add4f8bbde4ca7171422bbc4` (v1.0.2, PALOMAR-2026-11-27-000073),
`src/CartanCubicPlanes/Challenge.lean`, lines 90–132 and 139–143, this file reproduces
`Octonion` through `TracelessHermitian3` and `AlbertCartanForm` in a different namespace.
The definitions `titsHead`, `titsTail`, `titsBlockA`, `titsBlockB` and `albertC` adapt
`octHead`, `octTail`, `nativeTitsA`, `nativeTitsB` and `nativeToCompactTits` in
`src/ThirteenPlanes/NativeTits.lean` to `Hermitian3` and `Space 3 3`.
The Cayley–Dickson product and upper entries follow `Octonion`, `octMul`, `octConj`,
`Albert` and `albertMatrix` in `src/Challenge.lean` of
https://github.com/macgregor-sudo/albert-sequential-measurements at
`10e5ca8ce341a1cb3a812569d3081005a40007c8` (v2.0.0, PALOMAR-2026-11-27-000005).
Thanks to the contributors to both packages.
"If I have seen further it is by standing on the sholders of Giants." — Isaac Newton, letter to Robert Hooke, 1676.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace Challenge.EntangledLoops

/-! ## Loops, copies and tests -/

/-- Coordinates of `H = M_d(ℂ)^m`: link, row, column. -/
abbrev Idx (m d : ℕ) := Fin m × Fin d × Fin d

/-- `H = M_d(ℂ)^m` with `⟪x, y⟫ = ∑_ℓ tr(x_ℓ† y_ℓ)`, conjugate-linear in the first slot. -/
abbrev Space (m d : ℕ) := EuclideanSpace ℂ (Idx m d)

/-- Block `l` of a vector of `H`, a `d × d` matrix. -/
def block {m d : ℕ} (x : Space m d) (l : Fin m) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => x (l, i, j)

/-- The vector of `H` with the given blocks. -/
def ofBlocks {m d : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ) : Space m d :=
  WithLp.toLp 2 fun p => B p.1 p.2.1 p.2.2

/-- `k` copies of `H` in coordinates, `H^{⊗k}`; `Symᵏ H` is the subspace `symSub`. -/
abbrev Copies (m d k : ℕ) := EuclideanSpace ℂ (Fin k → Idx m d)

/-- The tensor power `x^{⊗k}`. -/
def tpow {m d : ℕ} (k : ℕ) (x : Space m d) : Copies m d k :=
  WithLp.toLp 2 fun ι => ∏ j, x (ι j)

/-- The symmetric power `Symᵏ H`, spanned by the tensor powers. -/
def symSub (m d k : ℕ) : Submodule ℂ (Copies m d k) :=
  Submodule.span ℂ (Set.range (tpow (m := m) (d := d) k))

/-- The orthogonal projector onto `Symᵏ H`. -/
def symProj (m d k : ℕ) : Copies m d k →L[ℂ] Copies m d k := (symSub m d k).starProjection

/-- Operators on `k` copies. -/
abbrev Op (m d k : ℕ) := Copies m d k →L[ℂ] Copies m d k

/-- A `k`-copy test: `0 ≤ E ≤ 1` on `Symᵏ H`, extended by zero (Loewner order). -/
def IsTest {m d k : ℕ} (E : Op m d k) : Prop := 0 ≤ E ∧ E ≤ symProj m d k

/-- Frames: one special unitary matrix per site. -/
abbrev Frames (m d : ℕ) := Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ

/-- Link block `U_ℓ U_{ℓ+1}†`, read cyclically. -/
def link {m d : ℕ} (g : Frames m d) (l : Fin m) : Matrix (Fin d) (Fin d) ℂ :=
  (g l : Matrix (Fin d) (Fin d) ℂ) * star (g (finRotate m l) : Matrix (Fin d) (Fin d) ℂ)

/-- The reference state of the paper, `ψ₀(g) = (U₁U₂†, …, U_mU₁†)/√(md)`. -/
def refState {m d : ℕ} (g : Frames m d) : Space m d :=
  ((Real.sqrt (m * d) : ℂ)⁻¹) • ofBlocks (link g)

/-- The reversed state: the reference state `ψ₀(g)` with the sign of block `i` changed. -/
def revState {m d : ℕ} (i : Fin m) (g : Frames m d) : Space m d :=
  ((Real.sqrt (m * d) : ℂ)⁻¹) • ofBlocks (fun l => if l = i then -link g l else link g l)

/-- A test is unambiguous if it annihilates every `ψ₀(g)^{⊗k}`. -/
def IsUnambiguous {m d k : ℕ} (E : Op m d k) : Prop :=
  IsTest E ∧ ∀ g : Frames m d, E (tpow k (refState g)) = 0

/-- Detection probability `⟨x^{⊗k}, E x^{⊗k}⟩`. -/
def detectionProbability {m d k : ℕ} (E : Op m d k) (x : Space m d) : ℝ :=
  (⟪tpow k x, E (tpow k x)⟫_ℂ).re

/-- Power: the infimum of the detection probability over all reversed states. -/
def power {m d k : ℕ} (E : Op m d k) : ℝ :=
  ⨅ g : Frames m d, ⨅ i : Fin m, detectionProbability E (revState i g)

/-- `p*⁽ᵏ⁾(m,d)`: the supremum of the power over unambiguous `k`-copy tests. -/
def pStar (m d k : ℕ) : ℝ := ⨆ E : {E : Op m d k // IsUnambiguous E}, power E.1

/-- `W⁽ᵏ⁾`: the part of `Symᵏ H` orthogonal to all `ψ₀(g)^{⊗k}`. -/
def unambSpace (m d k : ℕ) : Submodule ℂ (Copies m d k) :=
  symSub m d k ⊓ (Submodule.span ℂ (Set.range fun g : Frames m d => tpow k (refState g)))ᗮ

/-- `w` represents the quadratic form `f`: `w ∈ Sym² H` and `⟪w, x ⊗ x⟫ = f x`. -/
def Represents {m d : ℕ} (w : Copies m d 2) (f : Space m d → ℂ) : Prop :=
  w ∈ symSub m d 2 ∧ ∀ x, ⟪w, tpow 2 x⟫_ℂ = f x

/-- The span of the vectors representing a family of quadratic forms. -/
def formSpan {m d : ℕ} {ι : Type} (F : ι → Space m d → ℂ) : Submodule ℂ (Copies m d 2) :=
  Submodule.span ℂ {w | ∃ i, Represents w (F i)}

/-- The orthogonal projector onto `formSpan F`. -/
def formProj {m d : ℕ} {ι : Type} (F : ι → Space m d → ℂ) : Op m d 2 :=
  (formSpan F).starProjection

/-! ## The triangle `(m, d) = (3, 3)` and the space `ℂ²⁷` -/

/-- `q(X, Y, Z) = (adj X − YZ, adj Y − ZX, adj Z − XY)`. -/
def qMap (x : Space 3 3) : Space 3 3 := ofBlocks ![
  (block x 0).adjugate - block x 1 * block x 2,
  (block x 1).adjugate - block x 2 * block x 0,
  (block x 2).adjugate - block x 0 * block x 1]

/-- The 27 entries of `q`. -/
def qEntries : Idx 3 3 → Space 3 3 → ℂ := fun p x => qMap x p

/-- The triangle's test `Π₂₇`, the projector onto the span of the entries of `q`. -/
def Pi27 : Op 3 3 2 := formProj qEntries

/-- The cubic `N(X, Y, Z) = det X + det Y + det Z − tr(XYZ)`. -/
def Ncubic (x : Space 3 3) : ℂ :=
  (block x 0).det + (block x 1).det + (block x 2).det - (block x 0 * block x 1 * block x 2).trace

/-- Compact `E₆`: the unitaries of `ℂ²⁷` preserving `N`. -/
def compactE6 : Set (Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) := {g | ∀ x, Ncubic (g x) = Ncubic x}

/-- A unit zero of the detection probability `r` of `Π₂₇`: a unit vector `Π₂₇` annihilates. -/
def IsCoherent (x : Space 3 3) : Prop := ‖x‖ = 1 ∧ Pi27 (tpow 2 x) = 0

/-- The detection probability `r(x)` of `Π₂₇`. -/
def rDet (x : Space 3 3) : ℝ := detectionProbability Pi27 x

/-- The antiunitary map `τ(X, Y, Z) = (X†, Z†, Y†)`. -/
def tauMap (x : Space 3 3) : Space 3 3 := ofBlocks ![(block x 0)ᴴ, (block x 2)ᴴ, (block x 1)ᴴ]

/-- The Jordan adjugate (sharp map) `x^# = Sq(x) = (adj X − YZ, adj Z − XY, adj Y − ZX)`. -/
def sharpMap (x : Space 3 3) : Space 3 3 := ofBlocks ![
  (block x 0).adjugate - block x 1 * block x 2,
  (block x 2).adjugate - block x 0 * block x 1,
  (block x 1).adjugate - block x 2 * block x 0]

/-- The identity element `𝟏 = (I, 0, 0)`. -/
def one : Space 3 3 := ofBlocks ![1, 0, 0]

/-- The unit maximizer `e₀ = 𝟏/√3`. -/
def e0 : Space 3 3 := ((Real.sqrt 3 : ℂ)⁻¹) • one

/-- The unit zero `(E₁₁, 0, 0)`. -/
def E11 : Space 3 3 := ofBlocks ![Matrix.single 0 0 1, 0, 0]

/-- The symmetrized product `w ⊙ z = (w ⊗ z + z ⊗ w)/2`. -/
def symTensor (w z : Space 3 3) : Copies 3 3 2 :=
  WithLp.toLp 2 fun ι => (w (ι 0) * z (ι 1) + z (ι 0) * w (ι 1)) / 2

/-- The real form `J = {x : τx = x}`. -/
def Jset : Set (Space 3 3) := {x | tauMap x = x}

/-- The Jordan square `x ∘ x = x^# + Tr(x) x − Tr(x^#) 𝟏`, with `Tr z = ⟪𝟏, z⟫`. -/
def jsq (x : Space 3 3) : Space 3 3 :=
  sharpMap x + ⟪one, x⟫_ℂ • x - ⟪one, sharpMap x⟫_ℂ • one

/-- The Jordan product, by polarization. -/
def jmul (x y : Space 3 3) : Space 3 3 := (1 / 2 : ℂ) • (jsq (x + y) - jsq x - jsq y)

/-! ### Objects attached to a unit maximizer `e`, defined concretely -/

/-- `𝟏_e = √3 e`. -/
def oneE (e : Space 3 3) : Space 3 3 := (Real.sqrt 3 : ℂ) • e

/-- `Tr_e z = ⟪𝟏_e, z⟫`. -/
def trE (e z : Space 3 3) : ℂ := ⟪oneE e, z⟫_ℂ

/-- The antiunitary map `τ_e`. Its pairing law is a clause of `theorem_B_real`. -/
def tauE (e w : Space 3 3) : Space 3 3 :=
  let S := Pi27 (tpow 2 (oneE e))
  star (trE e w) • oneE e -
    (5 : ℂ) • WithLp.toLp 2 fun p => ∑ q, (S ![q, p] + S ![p, q]) / 2 * star (w q)

/-- The sharp map `x^{#_e}`. Its pairing law is a clause of `theorem_B_real`. -/
def sharpE (e x : Space 3 3) : Space 3 3 :=
  let T := Pi27 (tpow 2 x)
  ((5 / 2 : ℂ) * ⟪tpow 2 (oneE e), T⟫_ℂ) • oneE e -
    (5 : ℂ) • WithLp.toLp 2 fun p => ∑ q, star (oneE e q) / 2 * (T ![q, p] + T ![p, q])

/-- The Jordan square at `e`: `x ∘_e x = x^{#_e} + Tr_e(x) x − Tr_e(x^{#_e}) 𝟏_e`. -/
def jsqE (e x : Space 3 3) : Space 3 3 := sharpE e x + trE e x • x - trE e (sharpE e x) • oneE e

/-- The Jordan product at `e`, by polarization. -/
def jmulE (e x y : Space 3 3) : Space 3 3 :=
  (1 / 2 : ℂ) • (jsqE e (x + y) - jsqE e x - jsqE e y)

/-- `F_e(y) = √6 ⟪τ_e y^{#_e}, y⟫`. -/
def FE (e y : Space 3 3) : ℂ := (Real.sqrt 6 : ℂ) * ⟪tauE e (sharpE e y), y⟫_ℂ

/-- `J ∩ e₀⊥` as a real subspace. -/
def J0 : Submodule ℝ (Space 3 3) where
  carrier := {x | tauMap x = x ∧ ⟪one, x⟫_ℂ = 0}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨?_, by rw [inner_add_right, hx', hy', add_zero]⟩
    conv_rhs => rw [← hx, ← hy]
    ext ⟨l, i, j⟩
    fin_cases l <;> simp [tauMap, ofBlocks, block, Matrix.conjTranspose_apply]
  zero_mem' := by
    refine ⟨?_, inner_zero_right _⟩
    ext ⟨l, i, j⟩
    fin_cases l <;> simp [tauMap, ofBlocks, block, Matrix.conjTranspose_apply]
  smul_mem' := by
    rintro r x ⟨hx, hx'⟩
    refine ⟨?_, ?_⟩
    · conv_rhs => rw [← hx]
      ext ⟨l, i, j⟩
      fin_cases l <;> simp [tauMap, ofBlocks, block, Matrix.conjTranspose_apply]
    · rw [← algebraMap_smul ℂ r x, inner_smul_right, hx', mul_zero]

/-! ## The square `(m, d) = (4, 2)` -/

/-- `P = AB − adj(CD)`. -/
def pForm (x : Space 4 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  block x 0 * block x 1 - (block x 2 * block x 3).adjugate

/-- `R = BC − adj(DA)`. -/
def rForm (x : Space 4 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  block x 1 * block x 2 - (block x 3 * block x 0).adjugate

/-- `ρ₁ = det A − det C`. -/
def rho1 (x : Space 4 2) : ℂ := (block x 0).det - (block x 2).det

/-- `ρ₂ = det B − det D`. -/
def rho2 (x : Space 4 2) : ℂ := (block x 1).det - (block x 3).det

/-- `ρ₀ = det A + det C − det B − det D`. -/
def rho0 (x : Space 4 2) : ℂ :=
  (block x 0).det + (block x 2).det - (block x 1).det - (block x 3).det

/-- Variables for the entries of `P` (left) and `R` (right). -/
abbrev Var8 := (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)
/-- Variables for `P`, `R`, `ρ₁`, `ρ₂`. -/
abbrev Var10 := Var8 ⊕ Fin 2
/-- Variables for `P`, `R`, `ρ₁`, `ρ₂`, `ρ₀`. -/
abbrev Var11 := Var10 ⊕ Unit

/-- The eight entries of `P` and `R`. -/
def forms8 : Var8 → Space 4 2 → ℂ :=
  Sum.elim (fun ij x => pForm x ij.1 ij.2) (fun ij x => rForm x ij.1 ij.2)

/-- The ten quadratic forms of the square: the entries of `P` and `R`, `ρ₁`, `ρ₂`. -/
def forms10 : Var10 → Space 4 2 → ℂ := Sum.elim forms8 ![rho1, rho2]

/-- The eleven forms: the ten and `ρ₀`. -/
def forms11 : Var11 → Space 4 2 → ℂ := Sum.elim forms10 (fun _ => rho0)

/-- `Π₈`, the projector onto the span of the entries of `P` and `R`. -/
def Pi8 : Op 4 2 2 := formProj forms8
/-- `Π₁₀`, adding `ρ₁` and `ρ₂`. -/
def Pi10 : Op 4 2 2 := formProj forms10
/-- `Π₁₁`, adding `ρ₀`. -/
def Pi11 : Op 4 2 2 := formProj forms11

/-- The squared Frobenius norm. -/
def frob {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

/-- `Γ₀ = det y − det z − η₁η₂`, with `y`, `z`, `η₁`, `η₂` the variables of `P`, `R`, `ρ₁`, `ρ₂`. -/
def Gamma0 : MvPolynomial Var11 ℂ :=
  let y : Fin 2 → Fin 2 → MvPolynomial Var11 ℂ :=
    fun i j => MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl (i, j))))
  let z : Fin 2 → Fin 2 → MvPolynomial Var11 ℂ :=
    fun i j => MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr (i, j))))
  let η : Fin 2 → MvPolynomial Var11 ℂ := fun a => MvPolynomial.X (Sum.inl (Sum.inr a))
  (y 0 0 * y 1 1 - y 0 1 * y 1 0) - (z 0 0 * z 1 1 - z 0 1 * z 1 0) - η 0 * η 1

/-! ## Holonomy -/

/-- The state with special unitary links `V`, normalized; its holonomy need not be `1`. -/
def loopState {m d : ℕ} (V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ) : Space m d :=
  ((Real.sqrt (m * d) : ℂ)⁻¹) • ofBlocks (fun l => (V l : Matrix (Fin d) (Fin d) ℂ))

/-- The normalized real trace `𝒲 = Re tr(V₁ ⋯ V_m)/d` of the holonomy; Wilson's plaquette term is
`1 − 𝒲`. -/
def wilson {m d : ℕ} (V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ) : ℝ :=
  ((List.ofFn fun l => (V l : Matrix (Fin d) (Fin d) ℂ)).prod.trace).re / d

/-! ## The real Albert algebra (reproduced from cartan-cubic-planes, see the module docstring) -/

/-- Octonions as pairs of real quaternions. The Cayley–Dickson convention and
Hermitian upper-entry coordinates follow the Apache-2.0 Challenge accompanying
“On sequential ideal measurements in the exceptional Jordan algebra”. -/
abbrev Octonion := Quaternion ℝ × Quaternion ℝ
/-- The Cayley–Dickson product \((a,b)(c,d)=(ac-\bar d b, da+b\bar c)\). -/
def octMul (x y : Octonion) : Octonion :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)
/-- Octonion conjugation, which conjugates the first quaternion and negates the second. -/
def octConj (x : Octonion) : Octonion := (star x.1, -x.2)
/-- The real scalar embedded in the first quaternion of an octonion. -/
def octScalar (r : ℝ) : Octonion := ((r : Quaternion ℝ), 0)

/-- Real diagonal and upper entries in positions 01, 02, and 12 of a Hermitian octonionic matrix. -/
abbrev Hermitian3 := (Fin 3 → ℝ) × (Fin 3 → Octonion)
/-- The Hermitian matrix reconstructed from its real diagonal and upper entries. -/
def hermitianMatrix (x : Hermitian3) : Matrix (Fin 3) (Fin 3) Octonion :=
  ![![octScalar (x.1 0), x.2 0, x.2 1],
    ![octConj (x.2 0), octScalar (x.1 1), x.2 2],
    ![octConj (x.2 1), octConj (x.2 2), octScalar (x.1 2)]]
/-- The binary row-by-column matrix product with the indicated order of octonion factors. -/
def octMatrixMul (x y : Matrix (Fin 3) (Fin 3) Octonion) : Matrix (Fin 3) (Fin 3) Octonion :=
  fun i j => ∑ k, octMul (x i k) (y k j)
/-- The Hermitian Jordan product, given by half the sum of the two matrix products in opposite orders. -/
def jordanMul (x y : Hermitian3) : Hermitian3 :=
  let A := hermitianMatrix x
  let B := hermitianMatrix y
  let M := (1 / 2 : ℝ) • (octMatrixMul A B + octMatrixMul B A)
  (fun i => (M i i).1.re, ![M 0 1, M 0 2, M 1 2])
/-- The identity matrix in Hermitian coordinates. -/
def hermitianOne : Hermitian3 := (fun _ => 1, fun _ => 0)
/-- The sum of the three real diagonal entries. -/
def jordanTrace (x : Hermitian3) : ℝ := ∑ i, x.1 i
/-- The Jordan trace as a real linear map. -/
def jordanTraceLinear : Hermitian3 →ₗ[ℝ] ℝ where
  toFun := jordanTrace
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' r x := by simp [jordanTrace, Finset.mul_sum]
/-- The real traceless subspace of the Hermitian octonionic Jordan algebra. -/
def TracelessHermitian3 : Submodule ℝ Hermitian3 := jordanTraceLinear.ker

section CartanForms
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A Hermitian octonionic trace cube, transported by an isometry for the trace metric. -/
def AlbertCartanForm (W : V → ℝ) (scale : ℝ) : Prop :=
  ∃ I : V ≃ₗ[ℝ] TracelessHermitian3,
    (∀ x y, ⟪x, y⟫_ℝ = jordanTrace (jordanMul (I x) (I y))) ∧
    ∀ x, W x = scale * jordanTrace (jordanMul (jordanMul (I x) (I x)) (I x))

end CartanForms

/-- The complex number `a₀ + a₁ i` read from an octonion `q = (a, b)`. -/
def titsHead (q : Octonion) : ℂ := ⟨q.1.re, q.1.imI⟩

/-- The complex 3-vector `(−a₂ + a₃ i, −b₀ + b₁ i, −b₂ − b₃ i)` read from an octonion `(a, b)`. -/
def titsTail (q : Octonion) : Fin 3 → ℂ :=
  ![⟨-q.1.imJ, q.1.imK⟩, ⟨-q.2.re, q.2.imI⟩, ⟨-q.2.imJ, -q.2.imK⟩]

/-- The first block of `albertC y`: Hermitian, diagonal `y.1`, upper entries the heads. -/
def titsBlockA (y : Hermitian3) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(y.1 0 : ℂ), titsHead (y.2 0), titsHead (y.2 1);
     star (titsHead (y.2 0)), (y.1 1 : ℂ), titsHead (y.2 2);
     star (titsHead (y.2 1)), star (titsHead (y.2 2)), (y.1 2 : ℂ)]

/-- The second block of `albertC y`, with rows `titsTail o₁₂`, `−titsTail o₀₂`, `titsTail o₀₁`. -/
def titsBlockB (y : Hermitian3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![titsTail (y.2 2), -titsTail (y.2 1), titsTail (y.2 0)]

/-- The octonionic coordinate map `Hermitian3 → ℂ²⁷`, `y ↦ (A, B, B†)`, real linear.
This is the first Tits identification. The Fourier identification in Section 7 of the paper is
a separate map.
For `y` with diagonal `d` and upper
entries `o₀₁ = y.2 0`, `o₀₂ = y.2 1`, `o₁₂ = y.2 2`, `A = titsBlockA y` is the complex Hermitian
matrix with diagonal `d` and upper entries `titsHead o₀₁`, `titsHead o₀₂`, `titsHead o₁₂`, and
`B = titsBlockB y` has rows `titsTail o₁₂`, `−titsTail o₀₂`, `titsTail o₀₁`; no scalar factor.
These are the compact first Tits coordinates of the Albert algebra of Hermitian octonionic
matrices in cartan-cubic-planes
(`ThirteenPlanes.nativeToCompactTits`), following Yokota's identification of the first Tits
construction on `M₃(ℂ)` with the complexified Albert algebra (Yokota, *Exceptional Lie groups*,
2009, §2.12; McCrimmon 1969, Sect. 5). -/
def albertC : Hermitian3 →ₗ[ℝ] Space 3 3 where
  toFun y := ofBlocks ![titsBlockA y, titsBlockB y, (titsBlockB y)ᴴ]
  map_add' a b := by
    ext ⟨l, i, j⟩
    fin_cases l <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [ofBlocks, titsBlockA, titsBlockB, titsHead, titsTail, Matrix.conjTranspose_apply] <;>
      ring
  map_smul' r a := by
    ext ⟨l, i, j⟩
    fin_cases l <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [ofBlocks, titsBlockA, titsBlockB, titsHead, titsTail, Matrix.conjTranspose_apply]

namespace Observation

/-! ### Measurements on the triangle and real directions at a maximizer

At a unit maximizer `a`, `directions a` is the space `L_a` of real directions of the paper and
`contrast a` is its cubic `F_a`. -/

def Rplus (a v : Space 3 3) : ℝ :=
  rDet ((Real.sqrt 3 : ℂ)⁻¹ • (a + (Real.sqrt 2 : ℂ) • v))

def Rminus (a v : Space 3 3) : ℝ :=
  rDet ((Real.sqrt 3 : ℂ)⁻¹ • (a - (Real.sqrt 2 : ℂ) • v))

def excess (a v : Space 3 3) : ℝ :=
  (Rplus a v + Rminus a v) / 2 - (rDet a + 4 * rDet v) / 9

def directions (a : Space 3 3) : Set (Space 3 3) :=
  {v | ⟪a, v⟫_ℂ = 0 ∧ (v = 0 ∨ excess a ((‖v‖ : ℂ)⁻¹ • v) = 0)}

def contrast (a v : Space 3 3) : ℝ := 135 / 16 * (Rminus a v - Rplus a v)

def measuredCubic (a x : Space 3 3) : ℝ :=
  ‖x‖ ^ 3 * contrast a ((‖x‖ : ℂ)⁻¹ • x)

/-- Polarize the cubic divided by `√6`, with no choice of coordinates. -/
def measuredTriple (a x y z : Space 3 3) : ℝ :=
  (measuredCubic a (x + y + z) - measuredCubic a (x + y) -
   measuredCubic a (x + z) - measuredCubic a (y + z) +
   measuredCubic a x + measuredCubic a y + measuredCubic a z) / (6 * Real.sqrt 6)

def realSpan (a : Space 3 3) : Set (Space 3 3) :=
  {w | ∃ t : ℝ, ∃ v ∈ directions a, (t : ℂ) • oneE a + v = w}

/-- Equations for the scalar and traceless components of the product of two directions. -/
def components (a x y w : Space 3 3) : Prop :=
  w ∈ realSpan a ∧ (⟪oneE a, w⟫_ℂ).re = (⟪x, y⟫_ℂ).re ∧
    ∀ z ∈ directions a, (⟪z, w⟫_ℂ).re = measuredTriple a x y z

/-! ### The three Fourier modes and the product of two traceless matrices -/

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
def sqrt3 : ℂ := (Real.sqrt 3 : ℂ)
def omega : ℂ := (-1 + sqrt3 * Complex.I) / 2
def phase (j s : Fin 3) : ℂ := (![![1, 1, 1], ![1, omega, omega ^ 2],
  ![1, omega ^ 2, omega]] : Fin 3 → Fin 3 → ℂ) j s
def mode (x : Space 3 3) (s : Fin 3) : Mat3 :=
  sqrt3⁻¹ • ∑ j, star (phase j s) • block x j
def traceless (A : Mat3) : Mat3 := A - (A.trace / 3) • 1
def alpha (x : Space 3 3) (s : Fin 3) : ℂ := (mode x s).trace / sqrt3
def U (x : Space 3 3) (s : Fin 3) : Mat3 := traceless (mode x s)
def nu (A : Mat3) : ℂ := (A * A).trace / 2
def okubo (A B : Mat3) : Mat3 :=
  ((1 - omega ^ 2) / sqrt3) • traceless (A * B) +
  ((1 - omega) / sqrt3) • traceless (B * A)

/-! ### The compression and its action on the symmetric square -/

/-- Two copies of the given isometry, before restriction to the symmetric square. -/
def tensorSquare (ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3) :
    Copies 4 2 2 →L[ℂ] Copies 3 3 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i =>
        ∑ κ : Fin 2 → Idx 4 2, (∏ j, ι (EuclideanSpace.single (κ j) 1) (i j)) * v κ
      map_add' := by
        intro v w
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        ext i
        simp [Finset.mul_sum, mul_left_comm] }

/-- Extend the compression by zero on the alternating tensors. -/
def compressed (ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3) : Op 4 2 2 :=
  symProj 4 2 2 ∘L (ContinuousLinearMap.adjoint (tensorSquare ι) ∘L Pi27 ∘L tensorSquare ι) ∘L
    symProj 4 2 2

/-- The symmetric square of the sixteen-dimensional Hilbert space. -/
abbrev S := ↥(symSub 4 2 2)

/-- The endomorphism on the symmetric square represented by an ambient operator. -/
def onSym (A : Op 4 2 2) : Module.End ℂ S :=
  ((symSub 4 2 2).orthogonalProjectionOnto ∘L A ∘L
    (symSub 4 2 2).subtypeL).toLinearMap

/-! ### Reversing a link -/

def firstSquare : Space 4 2 :=
  ofBlocks ![((Real.sqrt 2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ), 0, 0, 0]

def reverseSquare (i : Fin 4) (x : Space 4 2) : Space 4 2 :=
  ofBlocks (fun l => if l = i then -block x l else block x l)

def reverseFirst (x : Space 3 3) : Space 3 3 :=
  ofBlocks ![-block x 0, block x 1, block x 2]

abbrev Link := Matrix (Fin 3) (Fin 3) ℂ
abbrev SU3 := Matrix.specialUnitaryGroup (Fin 3) ℂ

def closedTriangle (U V : SU3) : Space 3 3 :=
  (1 / 3 : ℂ) • ofBlocks ![(U : Link), (V : Link), ((U : Link) * (V : Link))ᴴ]

end Observation

/-! ## Compared statements -/

/-- For loops of length at least three and systems of at least two levels, only the
qutrit triangle and the qubit square allow unambiguous detection with two copies. One copy
never suffices. The last two clauses specialize the copy threshold to triangles. -/
theorem classification :
    (∀ m d : ℕ, 3 ≤ m → 2 ≤ d → (0 < pStar m d 2 ↔ (m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2))) ∧
    (∀ m d : ℕ, 3 ≤ m → 2 ≤ d → ¬((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2)) →
      ∀ E : Op m d 2, IsUnambiguous E → ∀ g i, detectionProbability E (revState i g) = 0) ∧
    (∀ m d : ℕ, 3 ≤ m → 2 ≤ d → pStar m d 1 = 0) ∧
    (∀ d : ℕ, 2 ≤ d → Even d → ∀ k, pStar 3 d k = 0) ∧
    (∀ d : ℕ, 3 ≤ d → Odd d → IsLeast {k | 0 < pStar 3 d k} (if 3 ∣ d then 2 * d / 3 else d)) := by
  sorry

/-- On the qutrit triangle the rank-27 projection is the unique optimal test.
It detects every reversal with probability 16/135. The three blocks of qMap
are the negatives of the product differences in the paper. -/
theorem triangle :
    IsUnambiguous Pi27 ∧ (∀ g i, detectionProbability Pi27 (revState i g) = 16 / 135) ∧
    pStar 3 3 2 = 16 / 135 ∧
    (∀ E : Op 3 3 2, IsUnambiguous E → power E = 16 / 135 → E = Pi27) ∧
    unambSpace 3 3 2 = formSpan qEntries ∧
    Module.finrank ℂ (formSpan qEntries) = 27 ∧ Module.finrank ℂ (symSub 3 3 2) = 378 ∧
    (∀ x, rDet x = 2 / 5 * ‖qMap x‖ ^ 2) := by
  sorry

/-- The square has an eleven-dimensional space of quadratic forms vanishing on the
reference states. All optimal tests lie in the interval from Π₈ to Π₁₁ and give
probability 1/8 on every reversal. The determinant relation distinguishes ten forms. -/
theorem square :
    unambSpace 4 2 2 = formSpan forms11 ∧ Module.finrank ℂ (formSpan forms11) = 11 ∧
    pStar 4 2 2 = 1 / 8 ∧ IsUnambiguous Pi10 ∧ power Pi10 = 1 / 8 ∧
    (∀ E : Op 4 2 2, IsUnambiguous E → (power E = 1 / 8 ↔ Pi8 ≤ E ∧ E ≤ Pi11)) ∧
    (∀ E : Op 4 2 2, Pi8 ≤ E → E ≤ Pi11 → ∀ g i, detectionProbability E (revState i g) = 1 / 8) ∧
    (∀ g i, detectionProbability (Pi11 - Pi8) (revState i g) = 0) ∧
    (∀ x, (pForm x).det - (rForm x).det = rho1 x * rho2 x) ∧
    (∀ Γ : MvPolynomial Var11 ℂ, Γ.totalDegree ≤ 2 →
      (∀ x, MvPolynomial.eval (fun v => forms11 v x) Γ = 0) → ∃ c : ℂ, Γ = c • Gamma0) ∧
    (∀ x, detectionProbability Pi10 x =
      (frob (pForm x) + frob (rForm x) + ‖rho1 x‖ ^ 2 + ‖rho2 x‖ ^ 2) / 2) := by
  sorry

/-- At any unit zero of the triangle's test, the matrix elements of the compression in
tangent coordinates are 4/5 times those of the square test `Π₁₀`.
The full operator and both multiplicities are given by `tangent_compression`. -/
theorem restriction (x₀ : Space 3 3) (h : IsCoherent x₀) :
    ∃ ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3,
      (∀ y, y ∈ LinearMap.range ι.toLinearMap ↔
        qMap (x₀ + y) - qMap x₀ - qMap y = 0 ∧ ⟪x₀, y⟫_ℂ = 0) ∧
      ∀ u v, ⟪tpow 2 (ι u), Pi27 (tpow 2 (ι v))⟫_ℂ = (4 / 5 : ℂ) * ⟪tpow 2 u, Pi10 (tpow 2 v)⟫_ℂ := by
  sorry

/-- Zeros and maximizers on the triangle. The projective zero set is the complex
Cayley plane. A maximizer can be carried to the unit maximizer `e₀` by a symmetry.
The stabilizer of `e₀` in the cubic group acts by the automorphisms
of the real Albert algebra. -/
theorem theorem_B_null :
    (∀ x, IsCoherent x ↔ ‖x‖ = 1 ∧ qMap x = 0) ∧
    (∀ x, IsCoherent x ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, x = ζ • g E11) ∧
    (∀ x, IsCoherent x ↔ ‖x‖ = 1 ∧ sharpMap x = 0) ∧
    (∀ x, ‖x‖ = 1 → rDet x ≤ 2 / 15) ∧
    (∀ x, ‖x‖ = 1 → (rDet x = 2 / 15 ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, x = ζ • g e0)) ∧
    Function.Injective albertC ∧ Set.range albertC = Jset ∧ albertC hermitianOne = one ∧
    (∀ a b, jmul (albertC a) (albertC b) = albertC (jordanMul a b)) ∧
    (∀ a b, ⟪albertC a, albertC b⟫_ℂ = (jordanTrace (jordanMul a b) : ℂ)) ∧
    (∀ g ∈ compactE6, g e0 = e0 → ∃ f : Hermitian3 ≃ₗ[ℝ] Hermitian3,
      (∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) ∧ ∀ y, g (albertC y) = albertC (f y)) ∧
    (∀ f : Hermitian3 ≃ₗ[ℝ] Hermitian3, (∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) →
      ∃! g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3,
        g ∈ compactE6 ∧ g e0 = e0 ∧ ∀ y, g (albertC y) = albertC (f y)) ∧
    (∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ g ∈ compactE6, (∃ c : ℂ, ζ • g e0 = c • e0) →
      ∃ ζ' : ℂ, ‖ζ'‖ = 1 ∧ ∃ h ∈ compactE6, h e0 = e0 ∧ ∀ x, ζ • g x = ζ' • h x) ∧
    (∀ (ζ ζ' : ℂ) (h h' : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3), ‖ζ‖ = 1 → ‖ζ'‖ = 1 → h ∈ compactE6 →
      h' ∈ compactE6 → h e0 = e0 → h' e0 = e0 → (∀ x, ζ • h x = ζ' • h' x) → ζ = ζ') ∧
    (∀ x, ‖x‖ = 1 → (∃ c, IsCoherent c ∧ 1 / 3 ≤ ‖⟪c, x⟫_ℂ‖ ^ 2) ∧
      ((∀ c, IsCoherent c → ‖⟪c, x⟫_ℂ‖ ^ 2 ≤ 1 / 3) ↔ rDet x = 2 / 15)) := by
  sorry

/-- At a unit maximizer the antiunitary map and the product recover the real Albert algebra.
The normalized difference `F_e` is Cartan's cubic. The reflection of a unit zero in the
hyperplane orthogonal to the maximizer attains 16/135 exactly at squared overlap 1/3. -/
theorem theorem_B_real (e : Space 3 3) (he : ‖e‖ = 1) (hr : rDet e = 2 / 15) :
    (∀ w z, ⟪tauE e w, z⟫_ℂ = trE e w * trE e z - 5 * ⟪tpow 2 (oneE e), Pi27 (symTensor w z)⟫_ℂ) ∧
    (∀ w z, tauE e (w + z) = tauE e w + tauE e z) ∧
    (∀ (c : ℂ) w, tauE e (c • w) = star c • tauE e w) ∧
    (∀ w, ‖tauE e w‖ = ‖w‖) ∧ (∀ w, tauE e (tauE e w) = w) ∧ tauE e e = e ∧
    (∀ x, rDet (tauE e x) = rDet x) ∧
    (∀ g ∈ compactE6, g e = e → ∀ x, tauE e x = x → tauE e (g x) = g x) ∧
    (∀ w, tauE e0 w = tauMap w) ∧
    (∀ x z, ⟪z, sharpE e x⟫_ℂ = (5 / 2 : ℂ) * ⟪z, oneE e⟫_ℂ * ⟪tpow 2 (oneE e), Pi27 (tpow 2 x)⟫_ℂ
      - 5 * ⟪symTensor (oneE e) z, Pi27 (tpow 2 x)⟫_ℂ) ∧
    (∀ x, sharpE e0 x = sharpMap x) ∧ (∀ x y, jmulE e0 x y = jmul x y) ∧
    (∃ Φ : Space 3 3 →ₗ[ℝ] Hermitian3, Set.BijOn Φ {x | tauE e x = x} Set.univ ∧
      Φ (oneE e) = hermitianOne ∧
      (∀ x y, tauE e x = x → tauE e y = y → tauE e (jmulE e x y) = jmulE e x y) ∧
      (∀ x, tauE e x = x → trE e x = (jordanTrace (Φ x) : ℂ)) ∧
      ∀ x y, tauE e x = x → tauE e y = y → Φ (jmulE e x y) = jordanMul (Φ x) (Φ y)) ∧
    (∀ c, (tauE e c = c ∧ jmulE e c c = c ∧ trE e c = 1) ↔
      (IsCoherent c ∧ ⟪e, c⟫_ℂ = (Real.sqrt 3 : ℂ)⁻¹)) ∧
    (∀ c, (IsCoherent c ∧ ⟪e, c⟫_ℂ = (Real.sqrt 3 : ℂ)⁻¹) ↔
      (IsCoherent c ∧ tauE e c = c ∧ 0 < (⟪e, c⟫_ℂ).re ∧ (⟪e, c⟫_ℂ).im = 0)) ∧
    (∃ c, IsCoherent c ∧ ‖⟪e, c⟫_ℂ‖ ^ 2 = 1 / 3) ∧
    (∀ c c', IsCoherent c → IsCoherent c' → ‖⟪e, c⟫_ℂ‖ ^ 2 = 1 / 3 → ‖⟪e, c'⟫_ℂ‖ ^ 2 = 1 / 3 →
      ∃ g ∈ compactE6, g e = e ∧ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ g c = ζ • c') ∧
    (∀ y, tauE e y = y → ⟪e, y⟫_ℂ = 0 → ‖y‖ = 1 → (FE e y).im = 0 ∧ ∀ θ : ℝ,
      rDet ((Real.cos θ : ℂ) • e + (Real.sin θ : ℂ) • y) =
        2 / 5 * (Real.cos θ ^ 4 / 3 + Real.sin θ ^ 4 / 4
          - Real.sqrt 2 / 3 * Real.cos θ * Real.sin θ ^ 3 * (FE e y).re)) ∧
    ((fun y => (FE e y).re) '' {y | tauE e y = y ∧ ⟪e, y⟫_ℂ = 0 ∧ ‖y‖ = 1} = Set.Icc (-1) 1) ∧
    (∀ y : J0, FE e0 y = 3 * Real.sqrt 6 * Ncubic y) ∧
    (∃ I : J0 →ₗᵢ[ℝ] Space 3 3, Set.range I = {x | tauE e x = x ∧ ⟪e, x⟫_ℂ = 0} ∧
      AlbertCartanForm (fun y : J0 => (FE e (I y)).re) (Real.sqrt 6)) ∧
    (∀ c, IsCoherent c →
      rDet (c - (2 * ⟪e, c⟫_ℂ) • e) = 8 / 15 * ‖⟪e, c⟫_ℂ‖ ^ 2 * (1 - ‖⟪e, c⟫_ℂ‖ ^ 2)) ∧
    IsGreatest ((fun c => rDet (c - (2 * ⟪e, c⟫_ℂ) • e)) '' {c | IsCoherent c}) (16 / 135) ∧
    (∀ c, IsCoherent c →
      (rDet (c - (2 * ⟪e, c⟫_ℂ) • e) = 16 / 135 ↔ ‖⟪e, c⟫_ℂ‖ ^ 2 = 1 / 3)) := by
  sorry

/-- For special unitary links the ordered loop product determines detection
probability through the real part of its normalized trace. -/
theorem holonomy :
    (∀ V : Fin 3 → Matrix.specialUnitaryGroup (Fin 3) ℂ,
      detectionProbability Pi27 (loopState V) = 4 / 45 * (1 - wilson V)) ∧
    (∀ (V : Fin 4 → Matrix.specialUnitaryGroup (Fin 2) ℂ) (E : Op 4 2 2), Pi8 ≤ E → E ≤ Pi11 →
      detectionProbability E (loopState V) = 1 / 16 * (1 - wilson V)) ∧
    (∀ m d : ℕ, 3 ≤ m → ¬((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2)) →
      ∀ (V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ) (E : Op m d 2), IsUnambiguous E →
        E (tpow 2 (loopState V)) = 0) := by
  sorry

/-- The exact threshold for any number of copies, including the cases in which no
finite number suffices. The result includes loops of length two and one-level systems. -/
theorem threshold (m d : ℕ) (hm : 2 ≤ m) (hd : 0 < d) :
    (∀ k, 0 < pStar m d k ↔ (Odd d ∧ d ≤ k) ∨ (1 < Nat.gcd m d ∧ Odd (d / Nat.gcd m d) ∧
      (m - m / Nat.gcd m d) * (d / Nat.gcd m d) ≤ k)) ∧
    ((∀ k, pStar m d k = 0) ↔ Even (d / Nat.gcd m d)) := by
  sorry

/-- Equal-weight superpositions give the two extreme cases and the cubic with a
different scale. See `excess_extremes` and `measured_algebra` for the weighted
superpositions of the paper. -/
theorem four_probabilities :
    let rp : Space 3 3 → Space 3 3 → ℝ := fun a v => rDet (((Real.sqrt 2 : ℂ)⁻¹) • (a + v))
    let rm : Space 3 3 → Space 3 3 → ℝ := fun a v => rDet (((Real.sqrt 2 : ℂ)⁻¹) • (a - v))
    let D : Space 3 3 → Space 3 3 → ℝ := fun a v => 2 * rp a v + 2 * rm a v - rDet a - rDet v
    let B : Space 3 3 → Space 3 3 → Space 3 3 := fun a v => qMap (a + v) - qMap a - qMap v
    (∀ a v, D a v = 2 / 5 * (2 * (⟪qMap a, qMap v⟫_ℂ).re + ‖B a v‖ ^ 2) ∧
      rm a v - rp a v = -(2 / 5) * (⟪qMap a + qMap v, B a v⟫_ℂ).re) ∧
    (∀ a, IsCoherent a → (∀ v, D a v = 2 / 5 * ‖B a v‖ ^ 2) ∧
      ∃ ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3, Module.finrank ℂ (LinearMap.range ι.toLinearMap) = 16 ∧
        (∀ v, v ∈ LinearMap.range ι.toLinearMap ↔ ⟪a, v⟫_ℂ = 0 ∧ D a v = 0) ∧
        (∀ v, v ∈ LinearMap.range ι.toLinearMap → rp a v = rDet v / 4 ∧ rm a v = rDet v / 4) ∧
        ∀ u, detectionProbability Pi10 u = 5 * rp a (ι u) ∧
          detectionProbability Pi10 u = 5 * rm a (ι u)) ∧
    (∀ e, ‖e‖ = 1 → rDet e = 2 / 15 →
      (∀ v, ⟪e, v⟫_ℂ = 0 → D e v = 1 / 15 * ‖v - tauE e v‖ ^ 2 ∧ (D e v = 0 ↔ tauE e v = v)) ∧
      (∃ W : Submodule ℝ (Space 3 3), Module.finrank ℝ W = 26 ∧
        ∀ v, v ∈ W ↔ ⟪e, v⟫_ℂ = 0 ∧ D e v = 0) ∧
      ∀ v, tauE e v = v → ⟪e, v⟫_ℂ = 0 →
        FE e v = ((15 / Real.sqrt 2 * (rm e v - rp e v) : ℝ) : ℂ)) ∧
    ∀ v, tauMap v = v → ⟪e0, v⟫_ℂ = 0 →
      ((rm e0 v - rp e0 v : ℝ) : ℂ) = ((2 * Real.sqrt 3 / 5 : ℝ) : ℂ) * Ncubic v := by
  sorry

/-- A unitary preserves the detection probability on every unit vector exactly when
it is a phase times a unitary preserving the cubic. -/
theorem symmetry (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) :
    (∀ x, ‖x‖ = 1 → rDet (V x) = rDet x) ↔
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, ∀ x, V x = ζ • g x := by
  sorry

open Observation

/-- All quadratic forms vanishing on the reference states, outside the triangle of qutrits and the
square of qubits. For links with `d = 2` they are the combinations of differences of block
determinants; for `d ≠ 2` only the zero form vanishes. -/
theorem vanishing_forms {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hmd : ¬ ((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2))) {v : Copies m d 2}
    (hv : v ∈ symSub m d 2) :
    (∀ g : Frames m d, ⟪v, tpow 2 (refState g)⟫_ℂ = 0) ↔
      ∃ c : Fin m → ℂ, (d ≠ 2 → c = 0) ∧ (∑ l, c l = 0) ∧
        ∀ x : Space m d, ⟪v, tpow 2 x⟫_ℂ = ∑ l, c l * (block x l).det := by
  sorry

/-- Nonnegative excess in every orthogonal unit direction characterizes the two extremes. -/
theorem excess_extremes (a : Space 3 3) (ha : ‖a‖ = 1) :
    (∀ v : Space 3 3, ‖v‖ = 1 → ⟪a, v⟫_ℂ = 0 → 0 ≤ excess a v) ↔
      rDet a = 0 ∨ rDet a = 2 / 15 := by
  sorry

/-- The determinant in the three Fourier modes. The terms after the diagonal product
use the quadratic form `ν` and Okubo's product on traceless matrices. -/
theorem determinant_modes (x : Space 3 3) :
    Ncubic x = alpha x 0 * alpha x 1 * alpha x 2 - ∑ s : Fin 3, alpha x s * nu (U x s) +
      (U x 0 * okubo (U x 1) (U x 2)).trace := by
  sorry

/-- Compression at any unit zero of the triangle's test. Both multiplicities
refer to the symmetric square, whose dimension is 136. -/
theorem tangent_compression (x : Space 3 3) (hx : IsCoherent x) :
    ∃ ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3,
      (∀ y, y ∈ LinearMap.range ι.toLinearMap ↔
        qMap (x + y) - qMap x - qMap y = 0 ∧ ⟪x, y⟫_ℂ = 0) ∧
      compressed ι = (4 / 5 : ℂ) • Pi10 ∧
      Module.finrank ℂ (Module.End.eigenspace (onSym (compressed ι)) (4 / 5 : ℂ)) = 10 ∧
      Module.finrank ℂ (Module.End.eigenspace (onSym (compressed ι)) 0) = 126 := by
  sorry

/-- At a maximizer the two weighted probabilities determine a cubic on the
26-dimensional space of real directions. Its polarization determines multiplication on the span
with the identity element. -/
theorem measured_algebra (a : Space 3 3) (ha : ‖a‖ = 1) (hr : rDet a = 2 / 15) :
    (∃ L : Submodule ℝ (Space 3 3), (L : Set (Space 3 3)) = directions a ∧
      Module.finrank ℝ L = 26) ∧
    (∀ v ∈ directions a, ‖v‖ = 1 → Rplus a v + Rminus a v = 16 / 135 ∧
      Rplus a v = 8 / 135 * (1 - contrast a v) ∧ Rminus a v = 8 / 135 * (1 + contrast a v)) ∧
    contrast a '' {v | v ∈ directions a ∧ ‖v‖ = 1} = Set.Icc (-1) 1 ∧
    (∀ x ∈ directions a, ∀ y ∈ directions a,
      (∃! w, components a x y w) ∧ components a x y (jmulE a x y)) ∧
    (∀ x, jmulE a (oneE a) x = x) ∧
    ∃ T : Space 3 3 →ₗ[ℝ] Hermitian3, Set.BijOn T (realSpan a) Set.univ ∧
      T (oneE a) = hermitianOne ∧
      ∀ x ∈ realSpan a, ∀ y ∈ realSpan a,
        jmulE a x y ∈ realSpan a ∧ T (jmulE a x y) = jordanMul (T x) (T y) ∧
          (jordanTrace (jordanMul (T x) (T y)) : ℂ) = ⟪x, y⟫_ℂ := by
  sorry

/-- Every maximizer of the square test moves to the state `firstSquare`, supported on
the first link, by a unitary that preserves detection probability on the whole space. -/
theorem square_extremum (a : Space 4 2) (ha : ‖a‖ = 1) :
    detectionProbability Pi10 a ≤ 1 / 8 ∧
      (detectionProbability Pi10 a = 1 / 8 ↔
        ∃ V : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2,
          (∀ x, detectionProbability Pi10 (V x) = detectionProbability Pi10 x) ∧
          V a = firstSquare) := by
  sorry

/-- On the square every optimal test gives probability at most one eighth after
the reversal of a link of a unit vector it annihilates. -/
theorem square_reversal (E : Op 4 2 2) (h8 : Pi8 ≤ E) (h11 : E ≤ Pi11)
    (x : Space 4 2) (hx : ‖x‖ = 1) (hz : detectionProbability E x = 0) (i : Fin 4) :
    detectionProbability E (reverseSquare i x) =
      detectionProbability Pi8 (reverseSquare i x) ∧
    detectionProbability E (reverseSquare i x) ≤ 1 / 8 := by
  sorry

/-- Reversing the first link and reflecting along `e₀` are different maps. The first
recovers the reference states up to phase. Requiring equality
for both selects those with first link equal to the identity, up to overall phase. -/
theorem preparations (x : Space 3 3) (hx : ‖x‖ = 1) (hz : rDet x = 0) :
    (rDet (reverseFirst x) ≤ 16 / 135 ∧
      (rDet (reverseFirst x) = 16 / 135 ↔
        ∃ (ζ : ℂ) (U V : SU3), ‖ζ‖ = 1 ∧ x = ζ • closedTriangle U V)) ∧
    ((rDet (x - (2 * ⟪e0, x⟫_ℂ) • e0) = 16 / 135 ∧ rDet (reverseFirst x) = 16 / 135) ↔
      ∃ (ζ : ℂ) (V : SU3), ‖ζ‖ = 1 ∧ x = ζ • closedTriangle 1 V) := by
  sorry

end Challenge.EntangledLoops
