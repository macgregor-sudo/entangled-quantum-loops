/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Spin.Clifford
public import QuantumLoops.Spin.NormalGeometry

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix
open Matrix

namespace QuantumLoops.Spin

abbrev NormalReal := NormalIndex → ℝ

def realNormalFlip (n : NormalReal) : NormalReal := Sum.elim (n ∘ Sum.inl) (-(n ∘ Sum.inr))

theorem realNormalFlip_dot (n k : NormalReal) :
    realNormalFlip n ⬝ᵥ realNormalFlip k = n ⬝ᵥ k := by
  simp only [realNormalFlip, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, Pi.neg_apply, neg_mul, mul_neg, neg_neg]

theorem realNormalFlip_smul (r : ℝ) (n : NormalReal) :
    realNormalFlip (r • n) = r • realNormalFlip n := by
  funext j
  cases j <;> simp [realNormalFlip]

theorem realNormalFlip_fix (n : NormalReal) (hn : n ⬝ᵥ Pi.single normal0 1 = 0) :
    realNormalFlip n = -n := by
  rw [dotProduct_single_one] at hn
  funext j
  cases j with
  | inl j =>
    cases j
    change n normal0 = -n normal0
    simp [hn]
  | inr j => rfl

theorem realNormalFlip_normal0 :
    realNormalFlip (Pi.single normal0 (1 : ℝ)) = Pi.single normal0 1 := by
  funext j
  cases j <;> simp [realNormalFlip, normal0]

theorem realNormalFlip_neg (n : NormalReal) :
    realNormalFlip (-n) = -realNormalFlip n := by
  simpa using realNormalFlip_smul (-1) n

theorem vecRe_normalAction (n : NormalReal) (q : NormalVec) :
    vecRe (normalFlip ((2 * (vecOfReal n ⬝ᵥ q)) • vecOfReal n - q)) =
      realNormalFlip (lineReflection n (vecRe q)) := by
  have h : (vecOfReal n ⬝ᵥ q).re = n ⬝ᵥ vecRe q := by
    simp [dotProduct, vecOfReal, vecRe, Complex.re_sum, Complex.mul_re]
  funext j
  cases j <;> simp [vecRe, normalFlip, realNormalFlip, lineReflection, vecOfReal,
    Complex.mul_re, Complex.sub_re, h]

theorem vecIm_normalAction (n : NormalReal) (q : NormalVec) :
    vecIm (normalFlip ((2 * (vecOfReal n ⬝ᵥ q)) • vecOfReal n - q)) =
      realNormalFlip (lineReflection n (vecIm q)) := by
  have h : (vecOfReal n ⬝ᵥ q).im = n ⬝ᵥ vecIm q := by
    simp [dotProduct, vecOfReal, vecIm, Complex.im_sum, Complex.mul_im]
  funext j
  cases j <;> simp [vecIm, normalFlip, realNormalFlip, lineReflection, vecOfReal,
    Complex.mul_im, Complex.sub_im, h]

def spinMatrixEquiv {n : NormalReal} (hn : n ⬝ᵥ n = 1) : SpinSpace ≃ₗᵢ[ℂ] SpinSpace := by
  let c := vecOfReal n
  have hc : c ⬝ᵥ c = 1 := by simp [c, vecOfReal_dot, hn]
  have hreal : ∀ j, conj (c j) = c j := by simp [c, vecOfReal]
  let A := (spinMatrix c).toEuclideanLin
  let B := (spinMatrix (normalFlip c)).toEuclideanLin
  have hBA : spinMatrix (normalFlip c) * spinMatrix c = 1 := by
    have h := spinMatrix_mul_flip (normalFlip c)
    rw [normalFlip_flip, normalFlip_dot, normalFlip_flip, hc, one_smul] at h
    exact h
  have hAB : spinMatrix c * spinMatrix (normalFlip c) = 1 := by
    simpa only [hc, one_smul] using spinMatrix_mul_flip c
  have hleft (z : SpinSpace) : B (A z) = z := by
    ext i
    change (spinMatrix (normalFlip c) *ᵥ (spinMatrix c *ᵥ (z : SpinIndex → ℂ))) i = z i
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  have hright (z : SpinSpace) : A (B z) = z := by
    ext i
    change (spinMatrix c *ᵥ (spinMatrix (normalFlip c) *ᵥ (z : SpinIndex → ℂ))) i = z i
    rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have hadj : A.adjoint = B := by
    change (spinMatrix c).toEuclideanLin.adjoint = _
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, spinMatrix_conjTranspose hreal]
  exact LinearEquiv.isometryOfInner
    { A with invFun := B, left_inv := hleft, right_inv := hright }
    (fun x y => by
      change ⟪A x, A y⟫_ℂ = _
      rw [← LinearMap.adjoint_inner_right, hadj, hleft])

theorem spinMatrixEquiv_apply {n : NormalReal} (hn : n ⬝ᵥ n = 1) (z : SpinSpace) :
    (spinMatrixEquiv hn z : SpinIndex → ℂ) = spinMatrix (vecOfReal n) *ᵥ (z : SpinIndex → ℂ) :=
  rfl

def spinEnergy (z : SpinSpace) : ℝ :=
  ‖(WithLp.toLp 2 (spinQuadratic z) : NormalSpace)‖ ^ 2

theorem spinMatrixEquiv_quadratic {n : NormalReal} (hn : n ⬝ᵥ n = 1) (z : SpinSpace) :
    spinQuadratic (spinMatrixEquiv hn z) =
      normalFlip ((2 * (vecOfReal n ⬝ᵥ spinQuadratic z)) • vecOfReal n - spinQuadratic z) := by
  rw [spinMatrixEquiv_apply]
  apply spinQuadratic_mulVec
  simp [vecOfReal_dot, hn]

theorem spinMatrixEquiv_re {n : NormalReal} (hn : n ⬝ᵥ n = 1) (z : SpinSpace) :
    vecRe (spinQuadratic (spinMatrixEquiv hn z)) =
      realNormalFlip (lineReflection n (vecRe (spinQuadratic z))) := by
  rw [spinMatrixEquiv_quadratic, vecRe_normalAction]

theorem spinMatrixEquiv_im {n : NormalReal} (hn : n ⬝ᵥ n = 1) (z : SpinSpace) :
    vecIm (spinQuadratic (spinMatrixEquiv hn z)) =
      realNormalFlip (lineReflection n (vecIm (spinQuadratic z))) := by
  rw [spinMatrixEquiv_quadratic, vecIm_normalAction]

theorem spinMatrixEquiv_energy {n : NormalReal} (hn : n ⬝ᵥ n = 1) (z : SpinSpace) :
    spinEnergy (spinMatrixEquiv hn z) = spinEnergy z := by
  simp only [spinEnergy, complex_vec_norm_sq, spinMatrixEquiv_re, spinMatrixEquiv_im,
    realNormalFlip_dot, lineReflection_dot hn]

def spinPhase (ζ : ℂ) (hζ : ‖ζ‖ = 1) : SpinSpace ≃ₗᵢ[ℂ] SpinSpace :=
  ⟨LinearEquiv.smulOfNeZero ℂ _ ζ (norm_ne_zero_iff.mp (by simp [hζ])),
    fun z => by
      change ‖ζ • z‖ = _
      rw [norm_smul, hζ, one_mul]⟩

theorem spinPhase_apply (ζ : ℂ) (hζ : ‖ζ‖ = 1) (z : SpinSpace) :
    spinPhase ζ hζ z = ζ • z := rfl

theorem spinQuadratic_smul (ζ : ℂ) (z : SpinIndex → ℂ) :
    spinQuadratic (ζ • z) = (ζ * ζ) • spinQuadratic z := by
  have hl : (ζ • z) ∘ Sum.inl = ζ • (z ∘ Sum.inl) := rfl
  have hr : (ζ • z) ∘ Sum.inr = ζ • (z ∘ Sum.inr) := rfl
  funext j
  simp only [spinQuadratic, hl, hr, smul_dotProduct, dotProduct_smul, octVecMul_smul_left,
    octVecMul_smul_right, Pi.smul_apply, smul_eq_mul]
  rcases j with (_ | _ | j) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> ring

theorem spinPhase_energy (ζ : ℂ) (hζ : ‖ζ‖ = 1) (z : SpinSpace) :
    spinEnergy (spinPhase ζ hζ z) = spinEnergy z := by
  unfold spinEnergy
  rw [spinPhase_apply]
  change ‖(WithLp.toLp 2 (spinQuadratic (ζ • (z : SpinIndex → ℂ))) : NormalSpace)‖ ^ 2 = _
  rw [spinQuadratic_smul]
  change ‖(ζ * ζ) • (WithLp.toLp 2 (spinQuadratic z) : NormalSpace)‖ ^ 2 = _
  rw [norm_smul, norm_mul, hζ, one_mul, one_mul]

end QuantumLoops.Spin
