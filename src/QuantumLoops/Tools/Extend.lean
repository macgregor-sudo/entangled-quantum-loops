/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Tools.PolarFamily
public import QuantumLoops.Core.Copies
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# From `SU(d)` to `SL_d(ℂ)` (extension to complex determinant-one frames)

A homogeneous polynomial on `M_d(ℂ)^m` that vanishes at every tuple of special unitary matrices
with product `1` vanishes at every scalar multiple of a tuple of matrices of determinant one with
product `1`; a homogeneous polynomial on `M_d(ℂ)` that vanishes on `SU(d)` is zero.

The proof joins the given point to the special unitary tuples by one complex variable
(`QuantumLoops.Tools.PolarFamily.exists_unitary_path`) and applies the identity theorem: an entire
function vanishing on the imaginary axis vanishes everywhere. Deforming the frames gives the required link matrices:
for `Y : Fin m → SL_d(ℂ)` the links `F_l(z) G_{l+1}(z)` are entire, equal `Y_l Y_{l+1}⁻¹` at `z = 1`
and are the links of special unitary frames on the imaginary axis, so a polynomial vanishing on
the reference states vanishes there. Every tuple of `SL_d(ℂ)` with product `1` has this form
(`QuantumLoops.Tools.PolarFamily.exists_eq_mul_inv_finRotate`). The single-matrix statement
multiplies by the determinant polynomial, which is not a zero divisor.

## Main results

* `QuantumLoops.Tools.Extend.eq_zero_of_imaginary_axis`: identity theorem on the imaginary axis.
* `QuantumLoops.Tools.Extend.vanish_on_sl_loops` (extension to complex determinant-one frames, first claim).
* `QuantumLoops.Tools.Extend.homogeneous_eq_zero_of_su` (extension to complex determinant-one frames, last claim).
* `QuantumLoops.Tools.Extend.inner_tpow_eq_zero_of_frames`,
  `QuantumLoops.Tools.Extend.inner_tpow_eq_zero_of_prod`: the same in the language of `k` copies:
  a vector orthogonal to every `ψ₀(g)^{⊗k}` is orthogonal to `x^{⊗k}` whenever the blocks of `x`
  are `c X_ℓ` with `X_ℓ ∈ SL_d(ℂ)` and `X₀ X₁ ⋯ X_{m-1} = 1`.
* `QuantumLoops.Tools.Extend.inner_tpow_eq_zero_of_su`, `QuantumLoops.Tools.Extend.eq_zero_of_su`:
  the single-matrix statement for vectors of `k` copies of `M_d(ℂ)` (one block).

## References

* The identity theorem for analytic functions (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Matrix ComplexConjugate
open Complex Challenge.EntangledLoops QuantumLoops.Tools.PolarFamily Filter Topology

namespace QuantumLoops.Tools.Extend

/-- Identity theorem on the imaginary axis: an entire function that vanishes at every point `t i`,
`t` real, vanishes everywhere. -/
theorem eq_zero_of_imaginary_axis {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∀ t : ℝ, g (t * I) = 0) (z : ℂ) : g z = 0 := by
  have hU : AnalyticOnNhd ℂ g Set.univ := fun w _ => hg.analyticAt w
  -- The points `i / (n + 1)` accumulate at `0` from outside `0`.
  have hseq : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 := ((Complex.continuous_ofReal.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I
      simpa using h1
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, mul_eq_zero, Complex.I_ne_zero,
        or_false, Complex.ofReal_eq_zero]
      positivity
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), g w = 0 :=
    hseq.frequently (Frequently.of_forall fun n => h _)
  exact hU.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0)
    hfreq (Set.mem_univ z)

/-- Engine of extension to complex determinant-one frames, frame form. Let `φ` be a function of `m`-tuples of `d × d`
matrices that is entire along entire families (for instance a polynomial in the entries). If `φ`
vanishes at the links `(U_ℓ U_{ℓ+1}†)_ℓ` of all special unitary frames, it vanishes at the links
`(Y_ℓ Y_{ℓ+1}⁻¹)_ℓ` of all frames `Y_ℓ ∈ SL_d(ℂ)` (indices cyclic, as in `link`). -/
theorem eq_zero_of_frames {m d : ℕ} (φ : (Fin m → Matrix (Fin d) (Fin d) ℂ) → ℂ)
    (hφ : ∀ B : ℂ → Fin m → Matrix (Fin d) (Fin d) ℂ, (∀ l, IsEntire fun z => B z l) →
      Differentiable ℂ fun z => φ (B z))
    (h0 : ∀ g : Frames m d, φ (link g) = 0) (Y : Fin m → Matrix.SpecialLinearGroup (Fin d) ℂ) :
    φ (fun l => ((Y l * (Y (finRotate m l))⁻¹ : Matrix.SpecialLinearGroup (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ)) = 0 := by
  choose Fs Gs hF hG _ hF1 hG1 hFt using fun l => exists_unitary_path (Y l)
  -- Deform every frame: the links `Fs l z * Gs (l + 1) z` form an entire family.
  have hdiff := hφ (fun z l => Fs l z * Gs (finRotate m l) z) fun l => (hF l).mul (hG _)
  have hzero := eq_zero_of_imaginary_axis hdiff (fun t => ?_) 1
  · convert hzero using 2
    funext l
    simp only [hF1, hG1, Matrix.SpecialLinearGroup.coe_mul]
  · -- On the imaginary axis the deformed frames are special unitary.
    convert h0 (fun l => ⟨Fs l (t * I), (hFt l t).1⟩) using 2
    funext l
    simp only [link, (hFt _ t).2]

/-- A polynomial evaluated along a family of points with entire coordinates is entire. -/
theorem differentiable_eval {σ : Type*} (f : MvPolynomial σ ℂ) (x : ℂ → σ → ℂ)
    (hx : ∀ i, Differentiable ℂ fun z => x z i) :
    Differentiable ℂ fun z => MvPolynomial.eval (x z) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (hx i)

/-- The pairing of a vector of `k` copies with `x^{⊗k}` in coordinates of the blocks of `x`. -/
theorem inner_tpow_ofBlocks {m d k : ℕ} (v : Copies m d k)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    ⟪v, tpow k (ofBlocks B)⟫_ℂ = ∑ ι, conj (v ι) * ∏ j, B (ι j).1 (ι j).2.1 (ι j).2.2 := by
  simp [tpow, ofBlocks, PiLp.inner_apply, mul_comm]

/-- The pairing with `x^{⊗k}` is entire along a family of tuples with entire entries. -/
theorem differentiable_inner_tpow {m d k : ℕ} (v : Copies m d k)
    (B : ℂ → Fin m → Matrix (Fin d) (Fin d) ℂ) (hB : ∀ l, IsEntire fun z => B z l) :
    Differentiable ℂ fun z => ⟪v, tpow k (ofBlocks (B z))⟫_ℂ := by
  simp only [inner_tpow_ofBlocks]
  exact Differentiable.fun_sum fun ι _ => (differentiable_const _).mul
    (Differentiable.fun_finsetProd fun j _ => hB (ι j).1 (ι j).2.1 (ι j).2.2)

/-- extension to complex determinant-one frames, first claim. A homogeneous polynomial `f` of degree `k` in the entries of
`(V₀, …, V_{m-1}) ∈ M_d(ℂ)^m` that vanishes whenever every `V_ℓ ∈ SU(d)` and `V₀ V₁ ⋯ V_{m-1} = 1`
vanishes at `c (X₀, …, X_{m-1})` for every `c ∈ ℂ` and every `X_ℓ ∈ SL_d(ℂ)` with
`X₀ X₁ ⋯ X_{m-1} = 1`. -/
theorem vanish_on_sl_loops {m d k : ℕ} (f : MvPolynomial (Idx m d) ℂ) (hf : f.IsHomogeneous k)
    (h0 : ∀ V : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ, (List.ofFn V).prod = 1 →
      MvPolynomial.eval (fun p : Idx m d => (V p.1 : Matrix (Fin d) (Fin d) ℂ) p.2.1 p.2.2) f = 0)
    (c : ℂ) (X : Fin m → Matrix.SpecialLinearGroup (Fin d) ℂ) (hX : (List.ofFn X).prod = 1) :
    MvPolynomial.eval (fun p : Idx m d => c * (X p.1 : Matrix (Fin d) (Fin d) ℂ) p.2.1 p.2.2) f
      = 0 := by
  obtain ⟨Y, hY⟩ := exists_eq_mul_inv_finRotate X hX
  let φ : (Fin m → Matrix (Fin d) (Fin d) ℂ) → ℂ :=
    fun B => MvPolynomial.eval (fun p : Idx m d => B p.1 p.2.1 p.2.2) f
  -- The links of special unitary frames form a special unitary loop with product `1`.
  have h0' : ∀ g : Frames m d, φ (link g) = 0 := fun g =>
    h0 (fun l => g l * (g (finRotate m l))⁻¹) (prod_ofFn_mul_inv_finRotate g)
  have hφ : ∀ B : ℂ → Fin m → Matrix (Fin d) (Fin d) ℂ, (∀ l, IsEntire fun z => B z l) →
      Differentiable ℂ fun z => φ (B z) :=
    fun B hB => differentiable_eval f _ fun p => hB p.1 p.2.1 p.2.2
  have hXY : (fun p : Idx m d => c * (X p.1 : Matrix (Fin d) (Fin d) ℂ) p.2.1 p.2.2) =
      c • fun p : Idx m d => ((Y p.1 * (Y (finRotate m p.1))⁻¹ :
        Matrix.SpecialLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) p.2.1 p.2.2 := by
    funext p
    simp [hY p.1]
  rw [hXY, hf.eval_smul, show MvPolynomial.eval _ f = 0 from eq_zero_of_frames φ hφ h0' Y,
    mul_zero]

/-- extension to complex determinant-one frames, last claim. A homogeneous polynomial in the entries of a `d × d` matrix
that vanishes on `SU(d)` is the zero polynomial. -/
theorem homogeneous_eq_zero_of_su {d k : ℕ} (f : MvPolynomial (Fin d × Fin d) ℂ)
    (hf : f.IsHomogeneous k)
    (h : ∀ U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ, MvPolynomial.eval (fun p => U p.1 p.2) f = 0) :
    f = 0 := by
  -- Step 1: `f` vanishes on `SL_d(ℂ)`, by the identity theorem along a path into `SU(d)`.
  have hSL : ∀ Y : Matrix.SpecialLinearGroup (Fin d) ℂ,
      MvPolynomial.eval (fun p => (Y : Matrix (Fin d) (Fin d) ℂ) p.1 p.2) f = 0 := fun Y => by
    obtain ⟨F, G, hF, -, -, hF1, -, hFt⟩ := exists_unitary_path Y
    have := eq_zero_of_imaginary_axis
      (differentiable_eval f (fun z p => F z p.1 p.2) fun p => hF p.1 p.2)
      (fun t => h _ (hFt t).1) 1
    simpa [hF1] using this
  -- Step 2: by homogeneity, on every invertible matrix `M = c Y` with `c ^ d = det M`.
  have hGL : ∀ M : Matrix (Fin d) (Fin d) ℂ, M.det ≠ 0 →
      MvPolynomial.eval (fun p => M p.1 p.2) f = 0 := by
    intro M hM
    obtain ⟨c, hc0, hc⟩ : ∃ c : ℂ, c ≠ 0 ∧ c ^ d = M.det := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact ⟨1, one_ne_zero, by simp⟩
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq M.det hd
        exact ⟨c, by rintro rfl; rw [zero_pow hd.ne'] at hc; exact hM hc.symm, hc⟩
    let Y : Matrix.SpecialLinearGroup (Fin d) ℂ := ⟨c⁻¹ • M, by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hc, inv_mul_cancel₀ hM]⟩
    have hMY : (fun p : Fin d × Fin d => M p.1 p.2) =
        c • fun p => (Y : Matrix (Fin d) (Fin d) ℂ) p.1 p.2 := by
      funext p
      simp [Y, hc0]
    rw [hMY, hf.eval_smul, hSL, mul_zero]
  -- Step 3: `det · f` vanishes everywhere, and the determinant polynomial is not zero.
  have hprod : (Matrix.mvPolynomialX (Fin d) (Fin d) ℂ).det * f = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_mul, Matrix.eval_det_mvPolynomialX, map_zero]
    by_cases hx : (Matrix.of fun i j => x (i, j)).det = 0
    · rw [hx, zero_mul]
    · rw [show x = fun p => (Matrix.of fun i j => x (i, j)) p.1 p.2 from rfl, hGL _ hx, mul_zero]
  exact (mul_eq_zero.mp hprod).resolve_left (Matrix.det_mvPolynomialX_ne_zero _ _)

/-- extension to complex determinant-one frames for `k` copies, frame form. If `v` is orthogonal to `ψ₀(g)^{⊗k}` for all
special unitary frames `g`, then `v` is orthogonal to `x^{⊗k}` for `x = c (Y_ℓ Y_{ℓ+1}⁻¹)_ℓ`, any
`c ∈ ℂ` and any frames `Y_ℓ ∈ SL_d(ℂ)` (indices cyclic, as in `link`). -/
theorem inner_tpow_eq_zero_of_frames {m d k : ℕ} (v : Copies m d k)
    (h : ∀ g : Frames m d, ⟪v, tpow k (refState g)⟫_ℂ = 0) (c : ℂ)
    (Y : Fin m → Matrix.SpecialLinearGroup (Fin d) ℂ) :
    ⟪v, tpow k (c • ofBlocks fun l => ((Y l * (Y (finRotate m l))⁻¹ :
      Matrix.SpecialLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ))⟫_ℂ = 0 := by
  rcases isEmpty_or_nonempty (Idx m d) with hE | ⟨⟨l, i, -⟩⟩
  · -- `m = 0` or `d = 0`: the space is zero.
    rw [show c • ofBlocks _ = refState 1 by ext p; exact isEmptyElim p]
    exact h 1
  · have hs : ((Real.sqrt (m * d) : ℝ) : ℂ)⁻¹ ≠ 0 := by
      have hm : (0 : ℝ) < m := Nat.cast_pos.mpr l.pos
      have hd : (0 : ℝ) < d := Nat.cast_pos.mpr i.pos
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hm hd)).ne')
    have h0 : ∀ g : Frames m d, ⟪v, tpow k (ofBlocks (link g))⟫_ℂ = 0 := fun g => by
      have hg := h g
      rw [refState, Core.tpow_smul, inner_smul_right] at hg
      exact (mul_eq_zero.mp hg).resolve_left (pow_ne_zero _ hs)
    rw [Core.tpow_smul, inner_smul_right, eq_zero_of_frames (fun B => ⟪v, tpow k (ofBlocks B)⟫_ℂ)
      (differentiable_inner_tpow v) h0 Y, mul_zero]

/-- extension to complex determinant-one frames for `k` copies. If `v` is orthogonal to `ψ₀(g)^{⊗k}` for all special unitary
frames `g`, then `v` is orthogonal to `x^{⊗k}` whenever the blocks of `x` are `c X₀, …, c X_{m-1}`
with `c ∈ ℂ`, every `X_ℓ ∈ SL_d(ℂ)` and `X₀ X₁ ⋯ X_{m-1} = 1` (the order of the links, as for
`link g`, whose product in this order is `1`). -/
theorem inner_tpow_eq_zero_of_prod {m d k : ℕ} (v : Copies m d k)
    (h : ∀ g : Frames m d, ⟪v, tpow k (refState g)⟫_ℂ = 0) (c : ℂ)
    (X : Fin m → Matrix.SpecialLinearGroup (Fin d) ℂ) (hX : (List.ofFn X).prod = 1) :
    ⟪v, tpow k (c • ofBlocks fun l => (X l : Matrix (Fin d) (Fin d) ℂ))⟫_ℂ = 0 := by
  obtain ⟨Y, hY⟩ := exists_eq_mul_inv_finRotate X hX
  have hXY : (fun l => (X l : Matrix (Fin d) (Fin d) ℂ)) = fun l => ((Y l * (Y (finRotate m l))⁻¹ :
      Matrix.SpecialLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) :=
    funext fun l => by rw [hY l]
  rw [hXY]
  exact inner_tpow_eq_zero_of_frames v h c Y

/-- extension to complex determinant-one frames, last claim, for `k` copies of `M_d(ℂ)` (one block): a vector orthogonal to
`U^{⊗k}` for every `U ∈ SU(d)` is orthogonal to `x^{⊗k}` for every `x ∈ M_d(ℂ)`. -/
theorem inner_tpow_eq_zero_of_su {d k : ℕ} (v : Copies 1 d k)
    (h : ∀ U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ, ⟪v, tpow k (ofBlocks fun _ => U)⟫_ℂ = 0)
    (x : Space 1 d) : ⟪v, tpow k x⟫_ℂ = 0 := by
  -- The pairing with `x^{⊗k}` is a homogeneous polynomial of degree `k` in the entries.
  let P : MvPolynomial (Fin d × Fin d) ℂ :=
    ∑ ι : Fin k → Idx 1 d, MvPolynomial.C (conj (v ι)) * ∏ j, MvPolynomial.X (ι j).2
  have hP : P.IsHomogeneous k := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun ι _ => ?_
    simpa using (MvPolynomial.isHomogeneous_C _ (conj (v ι))).mul
      (MvPolynomial.IsHomogeneous.prod Finset.univ (fun j => MvPolynomial.X (ι j).2) (fun _ => 1)
        fun j _ => MvPolynomial.isHomogeneous_X _ _)
  have hevalP : ∀ U : Matrix (Fin d) (Fin d) ℂ,
      MvPolynomial.eval (fun p => U p.1 p.2) P = ⟪v, tpow k (ofBlocks fun _ => U)⟫_ℂ := by
    intro U
    simp [P, inner_tpow_ofBlocks]
  have hP0 : P = 0 := homogeneous_eq_zero_of_su P hP fun U hU => by rw [hevalP, h U hU]
  have hx : x = ofBlocks fun _ => block x 0 := by
    ext ⟨l, i, j⟩
    rw [Subsingleton.elim l 0]
    rfl
  rw [hx, ← hevalP, hP0, map_zero]

/-- A vector of `Symᵏ M_d(ℂ)` orthogonal to `U^{⊗k}` for every `U ∈ SU(d)` is zero. -/
theorem eq_zero_of_su {d k : ℕ} (v : Copies 1 d k) (hv : v ∈ symSub 1 d k)
    (h : ∀ U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ, ⟪v, tpow k (ofBlocks fun _ => U)⟫_ℂ = 0) :
    v = 0 := by
  have hall : ∀ w ∈ symSub 1 d k, ⟪v, w⟫_ℂ = 0 := fun w hw => by
    refine Submodule.span_induction (fun _ ⟨x, hx⟩ => hx ▸ inner_tpow_eq_zero_of_su v h x)
      (by simp) (fun _ _ _ _ h1 h2 => by rw [inner_add_right, h1, h2, add_zero])
      (fun a _ _ h1 => by rw [inner_smul_right, h1, mul_zero]) hw
  exact inner_self_eq_zero.mp (hall v hv)

end QuantumLoops.Tools.Extend
