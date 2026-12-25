/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EntangledLoops.Definitions
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Joining a matrix of determinant one to the special unitary group by one complex variable

For `Y ∈ SL_n(ℂ)` the construction gives an entire family `F : ℂ → M_n(ℂ)` with `F 1 = Y` and `F (i t) ∈ SU(n)`
for every real `t`, together with an entire family `G` with `F z * G z = 1` for all `z`, so that
`G 1 = Y⁻¹` and `G (i t) = F (i t)†`. This is the one-variable deformation behind the extension
from `SU(d)` to `SL_d(ℂ)` in `QuantumLoops.Tools.Extend`.

The construction avoids the matrix exponential and the continuous functional calculus. The
Hermitian matrix `A = Y Y†` is positive definite; by the spectral theorem `A = W diag(μ) W†` with
`W` unitary and `μ > 0`. Put `Q(z) = W diag(exp(z log μₖ / 2)) W†`. Then `Q(z) Q(w) = Q(z + w)`,
`Q(0) = 1`, `Q(2) = A`, `Q(z)† = Q(z̄)` and `det Q(z) = 1` (because `∏ μₖ = |det Y|² = 1`). The
family is `F(z) = Q(z - 1) Y` and `G(z) = Y⁻¹ Q(1 - z)`; on the imaginary axis
`F F† = Q(z - 1) Q(2) Q(z̄ - 1) = Q(z + z̄) = 1`. (Here `Q(z - 1)` is `P^{z-1}` for the polar
factor `P = (Y Y†)^{1/2}`.)

## Main results

* `QuantumLoops.Tools.PolarFamily.IsEntire`: every entry of a matrix-valued function of one
  complex variable is differentiable on `ℂ`.
* `QuantumLoops.Tools.PolarFamily.prod_ofFn_mul_inv_finRotate`,
  `QuantumLoops.Tools.PolarFamily.exists_eq_mul_inv_finRotate`: in any group, the links
  `Y_ℓ Y_{ℓ+1}⁻¹` of frames multiply to `1`, and every tuple with product `1` arises so.
* `QuantumLoops.Tools.PolarFamily.powFamily`: the family `Q(z)` above, with its laws.
* `QuantumLoops.Tools.PolarFamily.exists_unitary_path`: the families `F`, `G` above.
* `QuantumLoops.Tools.PolarFamily.exists_family`: for `X₁, …, X_m ∈ SL_n(ℂ)` with product `1`, an
  entire family of `m`-tuples with product `1` at every `z`, special unitary blocks on the imaginary
  axis, and value `X` at `z = 1` (the family used to extend vanishing to frames in `SL_n(ℂ)`).

## References

* The spectral theorem for Hermitian matrices (`Matrix.IsHermitian.spectral_theorem`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix ComplexConjugate
open Complex

namespace QuantumLoops.Tools.PolarFamily

/-- A matrix-valued function of one complex variable is entire if every entry is differentiable on
all of `ℂ`. -/
def IsEntire {n p : Type*} (A : ℂ → Matrix n p ℂ) : Prop :=
  ∀ i j, Differentiable ℂ fun z => A z i j

/-! ## Tuples with product one in a group -/

section Group

variable {G : Type*} [Group G]

/-- The cyclic successor of `i.castSucc` is `i.succ`. -/
theorem finRotate_castSucc' {n : ℕ} (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ :=
  Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]; simp)

/-- Telescoping along a path: `(Z₀ Z₁⁻¹)(Z₁ Z₂⁻¹) ⋯ (Z_{n-1} Z_n⁻¹) = Z₀ Z_n⁻¹`. -/
theorem prod_ofFn_castSucc_mul_inv_succ : ∀ {n : ℕ} (Z : Fin (n + 1) → G),
    (List.ofFn fun i : Fin n => Z i.castSucc * (Z i.succ)⁻¹).prod = Z 0 * (Z (Fin.last n))⁻¹
  | 0, Z => by simp
  | n + 1, Z => by
    rw [List.ofFn_succ', List.prod_concat]
    have ih := prod_ofFn_castSucc_mul_inv_succ (fun i : Fin (n + 1) => Z i.castSucc)
    simp only [← Fin.succ_castSucc] at ih
    rw [ih]
    simp [Fin.succ_last, mul_assoc]

/-- The links of frames, taken around the loop, multiply to one: for `Y : Fin m → G`,
`(Y₀ Y₁⁻¹)(Y₁ Y₂⁻¹) ⋯ (Y_{m-1} Y₀⁻¹) = 1`. -/
theorem prod_ofFn_mul_inv_finRotate {m : ℕ} (Y : Fin m → G) :
    (List.ofFn fun l => Y l * (Y (finRotate m l))⁻¹).prod = 1 := by
  cases m with
  | zero => simp
  | succ n =>
    rw [List.ofFn_succ', List.prod_concat]
    have hpath : (List.ofFn fun i : Fin n =>
        Y i.castSucc * (Y (finRotate (n + 1) i.castSucc))⁻¹).prod = Y 0 * (Y (Fin.last n))⁻¹ := by
      simp only [finRotate_castSucc']
      exact prod_ofFn_castSucc_mul_inv_succ Y
    rw [hpath, finRotate_last]
    group

/-- Every tuple with product one consists of the links of some frames: if `X₀ X₁ ⋯ X_{m-1} = 1` then
`X_ℓ = Y_ℓ Y_{ℓ+1}⁻¹` (indices cyclic) for `Y_ℓ = (X₀ ⋯ X_{ℓ-1})⁻¹`. -/
theorem exists_eq_mul_inv_finRotate {m : ℕ} (X : Fin m → G) (hX : (List.ofFn X).prod = 1) :
    ∃ Y : Fin m → G, ∀ l, X l = Y l * (Y (finRotate m l))⁻¹ := by
  -- `P l = X₀ ⋯ X_{l-1}` satisfies `P (l + 1) = P l * X l`.
  have hstep : ∀ (i : ℕ) (hi : i < m),
      ((List.ofFn X).take (i + 1)).prod = ((List.ofFn X).take i).prod * X ⟨i, hi⟩ := by
    intro i hi
    rw [List.prod_take_succ _ _ (by simpa using hi)]
    simp
  refine ⟨fun l => (((List.ofFn X).take l).prod)⁻¹, fun l => ?_⟩
  cases m with
  | zero => exact l.elim0
  | succ n =>
    induction l using Fin.lastCases with
    | last =>
      have h := hstep n (Nat.lt_succ_self n)
      rw [List.take_of_length_le (by simp), hX] at h
      simp only [finRotate_last, Fin.val_last, Fin.val_zero, List.take_zero, List.prod_nil,
        inv_one, mul_one]
      exact eq_inv_of_mul_eq_one_right h.symm
    | cast i =>
      simp only [finRotate_castSucc', Fin.val_succ, Fin.val_castSucc, inv_inv]
      rw [hstep i (by omega)]
      simp [Fin.castSucc, Fin.castAdd, Fin.castLE]

end Group

/-! ## The one-variable family -/

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Products of entire matrix families are entire. -/
theorem IsEntire.mul {A B : ℂ → Matrix n n ℂ} (hA : IsEntire A) (hB : IsEntire B) :
    IsEntire fun z => A z * B z := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun k _ => (hA i k).mul (hB k j)

omit [Fintype n] [DecidableEq n] in
/-- Constant matrix families are entire. -/
theorem isEntire_const (M : Matrix n n ℂ) : IsEntire fun _ : ℂ => M :=
  fun _ _ => differentiable_const _

omit [Fintype n] [DecidableEq n] in
/-- Precomposing an entire family with an entire function gives an entire family. -/
theorem IsEntire.comp {A : ℂ → Matrix n n ℂ} (hA : IsEntire A) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : IsEntire fun z => A (f z) :=
  fun i j => (hA i j).comp hf

/-- Complex powers of a positive matrix in a fixed eigenbasis: `powFamily W a z = W diag(e^{z aₖ}) W†`
for a unitary `W` and real exponents `a`. With `aₖ = log μₖ / 2` it is `(W diag(μ) W†)^{z/2}`. -/
def powFamily (W : Matrix.unitaryGroup n ℂ) (a : n → ℝ) (z : ℂ) : Matrix n n ℂ :=
  (W : Matrix n n ℂ) * Matrix.diagonal (fun k => exp (z * a k)) * star (W : Matrix n n ℂ)

section powFamily

variable (W : Matrix.unitaryGroup n ℂ) (a : n → ℝ)

theorem powFamily_mul (z w : ℂ) : powFamily W a z * powFamily W a w = powFamily W a (z + w) := by
  have hW : star (W : Matrix n n ℂ) * (W : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self W
  simp only [powFamily]
  calc (W : Matrix n n ℂ) * Matrix.diagonal (fun k => exp (z * a k)) * star (W : Matrix n n ℂ) *
        ((W : Matrix n n ℂ) * Matrix.diagonal (fun k => exp (w * a k)) * star (W : Matrix n n ℂ))
      = (W : Matrix n n ℂ) * Matrix.diagonal (fun k => exp (z * a k)) *
          (star (W : Matrix n n ℂ) * (W : Matrix n n ℂ)) *
          Matrix.diagonal (fun k => exp (w * a k)) * star (W : Matrix n n ℂ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hW, Matrix.mul_one, Matrix.mul_assoc (W : Matrix n n ℂ), Matrix.diagonal_mul_diagonal]
        congr 3
        funext k
        rw [← Complex.exp_add, add_mul]

theorem powFamily_zero : powFamily W a 0 = 1 := by
  simp [powFamily]

theorem star_powFamily (z : ℂ) : star (powFamily W a z) = powFamily W a (conj z) := by
  simp only [powFamily, star_mul, star_star, Matrix.mul_assoc]
  congr 2
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext k
  simp [← Complex.exp_conj]

theorem det_powFamily (z : ℂ) : (powFamily W a z).det = exp (z * ∑ k, (a k : ℂ)) := by
  have hW : (star (W : Matrix n n ℂ)).det * (W : Matrix n n ℂ).det = 1 := by
    rw [← Matrix.det_mul, Unitary.coe_star_mul_self W, Matrix.det_one]
  rw [powFamily, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.mul_sum,
    Complex.exp_sum]
  linear_combination (∏ k, exp (z * a k)) * hW

theorem isEntire_powFamily : IsEntire (powFamily W a) := by
  intro i j
  simp only [powFamily, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  fun_prop

end powFamily

/-- Joining a matrix of determinant one to `SU(n)`: for `Y ∈ SL_n(ℂ)` there are entire families
`F`, `G` with `F z * G z = 1` for all `z`, `F 1 = Y`, `G 1 = Y⁻¹`, and for real `t` the matrix
`F (t i)` is special unitary with inverse `G (t i) = F (t i)†`. -/
theorem exists_unitary_path (Y : Matrix.SpecialLinearGroup n ℂ) :
    ∃ F G : ℂ → Matrix n n ℂ, IsEntire F ∧ IsEntire G ∧ (∀ z, F z * G z = 1) ∧
      F 1 = (Y : Matrix n n ℂ) ∧ G 1 = ((Y⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) ∧
      ∀ t : ℝ, F (t * I) ∈ Matrix.specialUnitaryGroup n ℂ ∧ G (t * I) = star (F (t * I)) := by
  set M : Matrix n n ℂ := (Y : Matrix n n ℂ) with hM
  have hMdet : M.det = 1 := Y.prop
  have hMinv : M * ((Y⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) = 1 := by
    rw [hM, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  -- Spectral decomposition of the positive matrix `A = M M†`.
  have hA := Matrix.isHermitian_mul_conjTranspose_self M
  set W := hA.eigenvectorUnitary
  set μ := hA.eigenvalues
  have hspec : M * Mᴴ = (W : Matrix n n ℂ) * Matrix.diagonal (fun k => (μ k : ℂ)) *
      star (W : Matrix n n ℂ) := by
    conv_lhs => rw [hA.spectral_theorem]
    rfl
  have hprodC : ∏ k, (μ k : ℂ) = 1 := by
    have h := hA.det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_conjTranspose, hMdet] at h
    simpa using h.symm
  have hprod : ∏ k, μ k = 1 := by exact_mod_cast hprodC
  have hμ : ∀ k, 0 < μ k := by
    intro k
    refine lt_of_le_of_ne (Matrix.eigenvalues_self_mul_conjTranspose_nonneg M k) fun h0 => ?_
    have : ∏ k, μ k = 0 := Finset.prod_eq_zero (Finset.mem_univ k) h0.symm
    rw [hprod] at this
    exact one_ne_zero this
  -- The exponents `aₖ = log μₖ / 2` sum to zero.
  set a : n → ℝ := fun k => Real.log (μ k) / 2
  have hsum : ∑ k, (a k : ℂ) = 0 := by
    have : ∑ k, a k = 0 := by
      simp only [a, ← Finset.sum_div, ← Real.log_prod (fun k _ => (hμ k).ne'), hprod,
        Real.log_one, zero_div]
    exact_mod_cast this
  set Q := powFamily W a
  have hQdet : ∀ z, (Q z).det = 1 := fun z => by
    rw [det_powFamily, hsum, mul_zero, Complex.exp_zero]
  have hQ2 : Q 2 = M * star M := by
    rw [Matrix.star_eq_conjTranspose, hspec]
    simp only [Q, powFamily]
    congr 3
    funext k
    rw [show (2 : ℂ) * (a k : ℂ) = ((Real.log (μ k) : ℝ) : ℂ) by push_cast [a]; ring,
      ← Complex.ofReal_exp, Real.exp_log (hμ k)]
  refine ⟨fun z => Q (z - 1) * M, fun z => ((Y⁻¹ : Matrix.SpecialLinearGroup n ℂ) :
    Matrix n n ℂ) * Q (1 - z), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((isEntire_powFamily W a).comp (by fun_prop)).mul (isEntire_const M)
  · exact (isEntire_const _).mul ((isEntire_powFamily W a).comp (by fun_prop))
  · intro z
    calc Q (z - 1) * M * (((Y⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) * Q (1 - z))
        = Q (z - 1) * (M * ((Y⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ)) * Q (1 - z) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMinv, Matrix.mul_one, powFamily_mul, sub_add_sub_cancel', sub_self,
          powFamily_zero]
  · simp [Q, powFamily_zero]
  · simp [Q, powFamily_zero]
  · intro t
    have hconj : ∀ w : ℂ, star (Q w) = Q (conj w) := star_powFamily W a
    have hunit : Q (t * I - 1) * M * star (Q (t * I - 1) * M) = 1 := by
      rw [star_mul, hconj]
      calc Q (t * I - 1) * M * (star M * Q (conj (t * I - 1)))
          = Q (t * I - 1) * (M * star M) * Q (conj (t * I - 1)) := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [← hQ2, powFamily_mul, powFamily_mul]
          convert powFamily_zero W a using 2
          simp [Complex.ext_iff]
          ring
    have hmem : Q (t * I - 1) * M ∈ Matrix.specialUnitaryGroup n ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.det_mul, hQdet,
        hMdet, mul_one]
      exact ⟨hunit, rfl⟩
    refine ⟨hmem, ?_⟩
    have hFG : Q (t * I - 1) * M * (((Y⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) *
        Q (1 - t * I)) = 1 := by
      calc Q (t * I - 1) * M * (((Y⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) *
            Q (1 - t * I))
          = Q (t * I - 1) * (M * ((Y⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ)) *
              Q (1 - t * I) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hMinv, Matrix.mul_one, powFamily_mul, sub_add_sub_cancel', sub_self,
            powFamily_zero]
    have hstarF : star (Q (t * I - 1) * M) * (Q (t * I - 1) * M) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hmem).1
    calc ((Y⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) * Q (1 - t * I)
        = star (Q (t * I - 1) * M) * (Q (t * I - 1) * M) *
            (((Y⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) * Q (1 - t * I)) := by
          rw [hstarF, Matrix.one_mul]
      _ = star (Q (t * I - 1) * M) := by rw [Matrix.mul_assoc, hFG, Matrix.mul_one]

/-- The family used to extend vanishing to frames in `SL_n(ℂ)`. For `X₀, …, X_{m-1} ∈ SL_n(ℂ)` with
`X₀ X₁ ⋯ X_{m-1} = 1` there is an entire family `z ↦ (F z 0, …, F z (m-1))` of `m`-tuples of
matrices with product `1` for every `z`, special unitary blocks at every point `t i` of the
imaginary axis, and value `X` at `z = 1`. -/
theorem exists_family {m : ℕ} (X : Fin m → Matrix.SpecialLinearGroup n ℂ)
    (hX : (List.ofFn X).prod = 1) :
    ∃ F : ℂ → Fin m → Matrix n n ℂ, (∀ l, IsEntire fun z => F z l) ∧
      (∀ t : ℝ, ∀ l, F (t * I) l ∈ Matrix.specialUnitaryGroup n ℂ) ∧
      (∀ z, (List.ofFn (F z)).prod = 1) ∧ F 1 = fun l => (X l : Matrix n n ℂ) := by
  -- Write the tuple as the links of frames `Y`, and deform every frame separately.
  obtain ⟨Y, hY⟩ := exists_eq_mul_inv_finRotate X hX
  choose Fs Gs hF hG hFG hF1 hG1 hFt using fun l => exists_unitary_path (Y l)
  refine ⟨fun z l => Fs l z * Gs (finRotate m l) z, fun l => (hF l).mul (hG _), ?_, ?_, ?_⟩
  · intro t l
    have h1 := (hFt l t).1
    have h2 : Gs (finRotate m l) (t * I) ∈ Matrix.specialUnitaryGroup n ℂ := by
      rw [(hFt (finRotate m l) t).2]
      have h := Matrix.mem_specialUnitaryGroup_iff.mp (hFt (finRotate m l) t).1
      refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Unitary.star_mem h.1, ?_⟩
      rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, h.2, star_one]
    exact Submonoid.mul_mem _ h1 h2
  · intro z
    -- Each frame is a unit with inverse `Gs l z`; the links telescope in the unit group.
    let u : Fin m → (Matrix n n ℂ)ˣ := fun l =>
      ⟨Fs l z, Gs l z, hFG l z, mul_eq_one_comm.mp (hFG l z)⟩
    have hlink : ∀ l, Fs l z * Gs (finRotate m l) z = ((u l * (u (finRotate m l))⁻¹ : _) :
        Matrix n n ℂ) := fun l => rfl
    have key := congrArg (Units.coeHom (Matrix n n ℂ)) (prod_ofFn_mul_inv_finRotate u)
    rw [map_list_prod, List.map_ofFn, map_one] at key
    simp only [hlink]
    exact key
  · funext l
    show Fs l 1 * Gs (finRotate m l) 1 = _
    rw [hF1, hG1, hY l, Matrix.SpecialLinearGroup.coe_mul]

end QuantumLoops.Tools.PolarFamily
