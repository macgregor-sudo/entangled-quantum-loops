/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EntangledLoops.Definitions
import QuantumLoops.All
import QuantumLoops.Main.Experiments
import QuantumLoops.Main.Triangle
import QuantumLoops.Main.TheoremBNull
import QuantumLoops.Main.Square
import QuantumLoops.Main.Restriction
import QuantumLoops.Main.Classification
import QuantumLoops.Main.TheoremBReal
import QuantumLoops.Main.Holonomy
import QuantumLoops.Main.Threshold
import QuantumLoops.Main.FourProbabilities
import QuantumLoops.Main.Symmetry

/-!
# Entangled quantum loops and the Cayley plane: proofs of the compared statements

The statements agree with the independent statement file. Their definitions are
in `EntangledLoops.Definitions`. The proofs use
the declarations in `QuantumLoops.Main`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace Challenge.EntangledLoops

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
    (∀ d : ℕ, 3 ≤ d → Odd d → IsLeast {k | 0 < pStar 3 d k} (if 3 ∣ d then 2 * d / 3 else d)) :=
  QuantumLoops.Main.classification

/-- On the qutrit triangle the rank-27 projection is the unique optimal test.
It detects every reversal with probability 16/135. The three blocks of qMap
are the negatives of the product differences in the paper. -/
theorem triangle :
    IsUnambiguous Pi27 ∧ (∀ g i, detectionProbability Pi27 (revState i g) = 16 / 135) ∧
    pStar 3 3 2 = 16 / 135 ∧
    (∀ E : Op 3 3 2, IsUnambiguous E → power E = 16 / 135 → E = Pi27) ∧
    unambSpace 3 3 2 = formSpan qEntries ∧
    Module.finrank ℂ (formSpan qEntries) = 27 ∧ Module.finrank ℂ (symSub 3 3 2) = 378 ∧
    (∀ x, rDet x = 2 / 5 * ‖qMap x‖ ^ 2) :=
  QuantumLoops.Main.triangle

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
      (frob (pForm x) + frob (rForm x) + ‖rho1 x‖ ^ 2 + ‖rho2 x‖ ^ 2) / 2) :=
  QuantumLoops.Main.square

/-- At any unit zero of the triangle's test, the matrix elements of the compression in
tangent coordinates are 4/5 times those of the square test `Π₁₀`.
The full operator and both multiplicities are given by `tangent_compression`. -/
theorem restriction (x₀ : Space 3 3) (h : IsCoherent x₀) :
    ∃ ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3,
      (∀ y, y ∈ LinearMap.range ι.toLinearMap ↔
        qMap (x₀ + y) - qMap x₀ - qMap y = 0 ∧ ⟪x₀, y⟫_ℂ = 0) ∧
      ∀ u v, ⟪tpow 2 (ι u), Pi27 (tpow 2 (ι v))⟫_ℂ = (4 / 5 : ℂ) * ⟪tpow 2 u, Pi10 (tpow 2 v)⟫_ℂ :=
  QuantumLoops.Main.restriction x₀ h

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
      ((∀ c, IsCoherent c → ‖⟪c, x⟫_ℂ‖ ^ 2 ≤ 1 / 3) ↔ rDet x = 2 / 15)) :=
  QuantumLoops.Main.theorem_B_null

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
      (rDet (c - (2 * ⟪e, c⟫_ℂ) • e) = 16 / 135 ↔ ‖⟪e, c⟫_ℂ‖ ^ 2 = 1 / 3)) :=
  QuantumLoops.Main.theorem_B_real e he hr

/-- For special unitary links the ordered loop product determines detection
probability through the real part of its normalized trace. -/
theorem holonomy :
    (∀ V : Fin 3 → Matrix.specialUnitaryGroup (Fin 3) ℂ,
      detectionProbability Pi27 (loopState V) = 4 / 45 * (1 - wilson V)) ∧
    (∀ (V : Fin 4 → Matrix.specialUnitaryGroup (Fin 2) ℂ) (E : Op 4 2 2), Pi8 ≤ E → E ≤ Pi11 →
      detectionProbability E (loopState V) = 1 / 16 * (1 - wilson V)) ∧
    (∀ m d : ℕ, 3 ≤ m → ¬((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2)) →
      ∀ (V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ) (E : Op m d 2), IsUnambiguous E →
        E (tpow 2 (loopState V)) = 0) :=
  QuantumLoops.Main.holonomy

/-- The exact threshold for any number of copies, including the cases in which no
finite number suffices. The result includes loops of length two and one-level systems. -/
theorem threshold (m d : ℕ) (hm : 2 ≤ m) (hd : 0 < d) :
    (∀ k, 0 < pStar m d k ↔ (Odd d ∧ d ≤ k) ∨ (1 < Nat.gcd m d ∧ Odd (d / Nat.gcd m d) ∧
      (m - m / Nat.gcd m d) * (d / Nat.gcd m d) ≤ k)) ∧
    ((∀ k, pStar m d k = 0) ↔ Even (d / Nat.gcd m d)) :=
  QuantumLoops.Main.threshold m d hm hd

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
      ((rm e0 v - rp e0 v : ℝ) : ℂ) = ((2 * Real.sqrt 3 / 5 : ℝ) : ℂ) * Ncubic v :=
  QuantumLoops.Main.four_probabilities

/-- A unitary preserves the detection probability on every unit vector exactly when
it is a phase times a unitary preserving the cubic. -/
theorem symmetry (V : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) :
    (∀ x, ‖x‖ = 1 → rDet (V x) = rDet x) ↔
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ g ∈ compactE6, ∀ x, V x = ζ • g x :=
  QuantumLoops.Main.symmetry V

open Observation

/-- All quadratic forms vanishing on the reference states, outside the triangle of qutrits and the
square of qubits. For links with `d = 2` they are the combinations of differences of block
determinants; for `d ≠ 2` only the zero form vanishes. -/
theorem vanishing_forms {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hmd : ¬ ((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2))) {v : Copies m d 2}
    (hv : v ∈ symSub m d 2) :
    (∀ g : Frames m d, ⟪v, tpow 2 (refState g)⟫_ℂ = 0) ↔
      ∃ c : Fin m → ℂ, (d ≠ 2 → c = 0) ∧ (∑ l, c l = 0) ∧
        ∀ x : Space m d, ⟪v, tpow 2 x⟫_ℂ = ∑ l, c l * (block x l).det :=
  QuantumLoops.Main.vanishing_forms hm hd hmd hv

/-- Nonnegative excess in every orthogonal unit direction characterizes the two extremes. -/
theorem excess_extremes (a : Space 3 3) (ha : ‖a‖ = 1) :
    (∀ v : Space 3 3, ‖v‖ = 1 → ⟪a, v⟫_ℂ = 0 → 0 ≤ excess a v) ↔
      rDet a = 0 ∨ rDet a = 2 / 15 :=
  QuantumLoops.Main.excess_extremes a ha

/-- The determinant in the three Fourier modes. The terms after the diagonal product
use the quadratic form `ν` and Okubo's product on traceless matrices. -/
theorem determinant_modes (x : Space 3 3) :
    Ncubic x = alpha x 0 * alpha x 1 * alpha x 2 - ∑ s : Fin 3, alpha x s * nu (U x s) +
      (U x 0 * okubo (U x 1) (U x 2)).trace :=
  QuantumLoops.Main.determinant_modes x

/-- Compression at any unit zero of the triangle's test. Both multiplicities
refer to the symmetric square, whose dimension is 136. -/
theorem tangent_compression (x : Space 3 3) (hx : IsCoherent x) :
    ∃ ι : Space 4 2 →ₗᵢ[ℂ] Space 3 3,
      (∀ y, y ∈ LinearMap.range ι.toLinearMap ↔
        qMap (x + y) - qMap x - qMap y = 0 ∧ ⟪x, y⟫_ℂ = 0) ∧
      compressed ι = (4 / 5 : ℂ) • Pi10 ∧
      Module.finrank ℂ (Module.End.eigenspace (onSym (compressed ι)) (4 / 5 : ℂ)) = 10 ∧
      Module.finrank ℂ (Module.End.eigenspace (onSym (compressed ι)) 0) = 126 :=
  QuantumLoops.Main.tangent_compression x hx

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
          (jordanTrace (jordanMul (T x) (T y)) : ℂ) = ⟪x, y⟫_ℂ :=
  QuantumLoops.Main.measured_algebra a ha hr

/-- Every maximizer of the square test moves to the state `firstSquare`, supported on
the first link, by a unitary that preserves detection probability on the whole space. -/
theorem square_extremum (a : Space 4 2) (ha : ‖a‖ = 1) :
    detectionProbability Pi10 a ≤ 1 / 8 ∧
      (detectionProbability Pi10 a = 1 / 8 ↔
        ∃ V : Space 4 2 ≃ₗᵢ[ℂ] Space 4 2,
          (∀ x, detectionProbability Pi10 (V x) = detectionProbability Pi10 x) ∧
          V a = firstSquare) :=
  QuantumLoops.Main.square_extremum a ha

/-- On the square every optimal test gives probability at most one eighth after
the reversal of a link of a unit vector it annihilates. -/
theorem square_reversal (E : Op 4 2 2) (h8 : Pi8 ≤ E) (h11 : E ≤ Pi11)
    (x : Space 4 2) (hx : ‖x‖ = 1) (hz : detectionProbability E x = 0) (i : Fin 4) :
    detectionProbability E (reverseSquare i x) =
      detectionProbability Pi8 (reverseSquare i x) ∧
    detectionProbability E (reverseSquare i x) ≤ 1 / 8 :=
  QuantumLoops.Main.square_reversal E h8 h11 x hx hz i

/-- Reversing the first link and reflecting along `e₀` are different maps. The first
recovers the reference states up to phase. Requiring equality
for both selects those with first link equal to the identity, up to overall phase. -/
theorem preparations (x : Space 3 3) (hx : ‖x‖ = 1) (hz : rDet x = 0) :
    (rDet (reverseFirst x) ≤ 16 / 135 ∧
      (rDet (reverseFirst x) = 16 / 135 ↔
        ∃ (ζ : ℂ) (U V : SU3), ‖ζ‖ = 1 ∧ x = ζ • closedTriangle U V)) ∧
    ((rDet (x - (2 * ⟪e0, x⟫_ℂ) • e0) = 16 / 135 ∧ rDet (reverseFirst x) = 16 / 135) ↔
      ∃ (ζ : ℂ) (V : SU3), ‖ζ‖ = 1 ∧ x = ζ • closedTriangle 1 V) :=
  QuantumLoops.Main.preparations x hx hz

end Challenge.EntangledLoops
