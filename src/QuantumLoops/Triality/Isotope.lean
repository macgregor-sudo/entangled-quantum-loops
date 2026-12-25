/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Triality.Orbit
public import QuantumLoops.Excess.WaveReadings
public import QuantumLoops.Isotopy.Norm

/-! Octonion coordinates for the isotope of Okubo's product, the product made unital by means of
`h`, for any traceless Hermitian `h` with `ν(h) = 1`. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix
open Challenge.EntangledLoops QuantumLoops.Measure QuantumLoops.Waves QuantumLoops.Cubic
open QuantumLoops.Excess QuantumLoops.Variable

namespace QuantumLoops.Triality

/-- Okubo's product on the traceless Hermitian matrices, the real traceless modes. -/
def realOkubo (A B : realTraceZero) : realTraceZero :=
  ⟨okubo A.1 B.1, trace_okubo _ _, Isotopy.okubo_isHermitian A.2.2 B.2.2⟩

def rightLinear (h : realTraceZero) : realTraceZero →ₗ[ℝ] realTraceZero where
  toFun A := realOkubo A h
  map_add' A B := by
    apply Subtype.ext
    change okubo (A.1 + B.1) h.1 = okubo A.1 h.1 + okubo B.1 h.1
    simp only [okubo, Matrix.add_mul, Matrix.mul_add, traceless_add, smul_add]
    abel
  map_smul' c A := by
    apply Subtype.ext
    change okubo (c • A.1) h.1 = c • okubo A.1 h.1
    rw [← algebraMap_smul ℂ c A.1, ← algebraMap_smul ℂ c (okubo A.1 h.1)]
    simp only [okubo, Matrix.smul_mul, Matrix.mul_smul, traceless_smul, smul_add]
    module

def leftLinear (h : realTraceZero) : realTraceZero →ₗ[ℝ] realTraceZero where
  toFun B := realOkubo h B
  map_add' A B := by
    apply Subtype.ext
    change okubo h.1 (A.1 + B.1) = okubo h.1 A.1 + okubo h.1 B.1
    simp only [okubo, Matrix.add_mul, Matrix.mul_add, traceless_add, smul_add]
    abel
  map_smul' c B := by
    apply Subtype.ext
    change okubo h.1 (c • B.1) = c • okubo h.1 B.1
    rw [← algebraMap_smul ℂ c B.1, ← algebraMap_smul ℂ c (okubo h.1 B.1)]
    simp only [okubo, Matrix.smul_mul, Matrix.mul_smul, traceless_smul, smul_add]
    module

/-- The quadratic form `ν` on the real traceless modes. -/
def modeNormSq (x : realTraceZero) : ℝ := octNormSq (hermitianModeEquiv x)

theorem modeNormSq_eq_nu (x : realTraceZero) : (modeNormSq x : ℂ) = nu x.1 :=
  Isotopy.octNormSq_output x.1 x.2.1 x.2.2

theorem modeNormSq_eq_half_frob (x : realTraceZero) : modeNormSq x = frobSq x.1 / 2 := by
  apply Complex.ofReal_injective
  rw [modeNormSq_eq_nu, Complex.ofReal_div, Complex.ofReal_ofNat]
  have h := Isotopy.frob_eq_two_nu x.1 x.2.1 x.2.2
  change (frobSq x.1 : ℂ) = 2 * nu x.1 at h
  rw [h]
  ring

theorem modeNormSq_okubo (A B : realTraceZero) :
    modeNormSq (realOkubo A B) = modeNormSq A * modeNormSq B := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, modeNormSq_eq_nu, modeNormSq_eq_nu, modeNormSq_eq_nu]
  exact nu_okubo A.1 B.1 A.2.1 B.2.1

theorem modeNormSq_eq_zero_iff (x : realTraceZero) : modeNormSq x = 0 ↔ x = 0 := by
  rw [modeNormSq, normSq_eq_zero_iff, ← map_zero hermitianModeEquiv]
  exact hermitianModeEquiv.injective.eq_iff

def modeNormEquiv (f : realTraceZero →ₗ[ℝ] realTraceZero)
    (h : ∀ x, modeNormSq (f x) = modeNormSq x) : realTraceZero ≃ₗ[ℝ] realTraceZero := by
  have hi : Function.Injective f := by
    intro A B hab
    apply sub_eq_zero.mp
    apply (modeNormSq_eq_zero_iff _).mp
    rw [← h, map_sub, hab, sub_self]
    exact (modeNormSq_eq_zero_iff _).mpr rfl
  exact LinearEquiv.ofBijective f ⟨hi, LinearMap.surjective_of_injective hi⟩

theorem right_isometric (h : realTraceZero) (hh : modeNormSq h = 1) (A : realTraceZero) :
    modeNormSq (realOkubo A h) = modeNormSq A := by
  rw [modeNormSq_okubo, hh, _root_.mul_one]

theorem left_isometric (h : realTraceZero) (hh : modeNormSq h = 1) (A : realTraceZero) :
    modeNormSq (realOkubo h A) = modeNormSq A := by
  rw [modeNormSq_okubo, hh, _root_.one_mul]

/-- Right multiplication by a traceless Hermitian `h` with `ν(h) = 1`. -/
def rightH (h : realTraceZero) (hh : modeNormSq h = 1) : realTraceZero ≃ₗ[ℝ] realTraceZero :=
  modeNormEquiv (rightLinear h) (right_isometric h hh)

/-- Left multiplication by a traceless Hermitian `h` with `ν(h) = 1`. -/
def leftH (h : realTraceZero) (hh : modeNormSq h = 1) : realTraceZero ≃ₗ[ℝ] realTraceZero :=
  modeNormEquiv (leftLinear h) (left_isometric h hh)

theorem rightH_apply (h : realTraceZero) (hh : modeNormSq h = 1) (A : realTraceZero) :
    rightH h hh A = realOkubo A h := rfl

theorem leftH_apply (h : realTraceZero) (hh : modeNormSq h = 1) (A : realTraceZero) :
    leftH h hh A = realOkubo h A := rfl

/-- The isotope of Okubo's product: the product made unital by means of `h`. -/
def hProduct (h : realTraceZero) (hh : modeNormSq h = 1)
    (X Y : realTraceZero) : realTraceZero :=
  realOkubo ((rightH h hh).symm X) ((leftH h hh).symm Y)

theorem hProduct_intertwines (h : realTraceZero) (hh : modeNormSq h = 1) (A B : realTraceZero) :
    hProduct h hh (rightH h hh A) (leftH h hh B) = realOkubo A B := by
  simp [hProduct]

theorem hProduct_unit (h : realTraceZero) (hh : modeNormSq h = 1) (A : realTraceZero) :
    hProduct h hh (realOkubo h h) A = A ∧ hProduct h hh A (realOkubo h h) = A := by
  constructor
  · rw [← rightH_apply h hh h, hProduct, LinearEquiv.symm_apply_apply, ← leftH_apply h hh,
      LinearEquiv.apply_symm_apply]
  · rw [← leftH_apply h hh h, hProduct, LinearEquiv.symm_apply_apply, ← rightH_apply h hh,
      LinearEquiv.apply_symm_apply]

theorem hProduct_norm (h : realTraceZero) (hh : modeNormSq h = 1) (A B : realTraceZero) :
    modeNormSq (hProduct h hh A B) = modeNormSq A * modeNormSq B := by
  have hR := right_isometric h hh ((rightH h hh).symm A)
  have hL := left_isometric h hh ((leftH h hh).symm B)
  rw [← rightH_apply h hh, LinearEquiv.apply_symm_apply] at hR
  rw [← leftH_apply h hh, LinearEquiv.apply_symm_apply] at hL
  rw [hProduct, modeNormSq_okubo, ← hR, ← hL]

def baseH : realTraceZero := ⟨Isotopy.h, Isotopy.h_trace, Isotopy.h_isHermitian⟩

theorem norm_baseH : modeNormSq baseH = 1 := by
  apply Complex.ofReal_injective
  rw [modeNormSq_eq_nu, Complex.ofReal_one]
  exact Isotopy.h_nu

/-- The particular right input factor used in the explicit isotope calculation. -/
def baseRight : realTraceZero ≃ₗ[ℝ] Octonion :=
  (rightH baseH norm_baseH).trans hermitianModeEquiv

/-- The particular left input factor used in the explicit isotope calculation. -/
def baseLeft : realTraceZero ≃ₗ[ℝ] Octonion :=
  (leftH baseH norm_baseH).trans hermitianModeEquiv

theorem baseRight_apply (A : realTraceZero) : baseRight A = Isotopy.rightInput A.1 := rfl

theorem baseLeft_apply (A : realTraceZero) : baseLeft A = Isotopy.leftInput A.1 := rfl

theorem baseRight_norm (A : realTraceZero) : octNormSq (baseRight A) = modeNormSq A :=
  right_isometric baseH norm_baseH A

theorem baseLeft_norm (A : realTraceZero) : octNormSq (baseLeft A) = modeNormSq A :=
  left_isometric baseH norm_baseH A

theorem baseFactors_product (A B : realTraceZero) :
    octMul (baseRight A) (baseLeft B) = hermitianModeEquiv (realOkubo A B) :=
  (Isotopy.output_okubo A.1 B.1 A.2.1 B.2.1 A.2.2 B.2.2).symm

/-- For every traceless Hermitian `h` with `ν(h) = 1` the isotope is isomorphic to the real
octonions by an isometric map. -/
theorem exists_isometric_isotope_equiv (h : realTraceZero) (hh : modeNormSq h = 1) :
    ∃ ψ : realTraceZero ≃ₗ[ℝ] Octonion,
      (∀ A B, ψ (hProduct h hh A B) = octMul (ψ A) (ψ B)) ∧
      (∀ A, octNormSq (ψ A) = modeNormSq A) := by
  obtain ⟨T, hR, hL⟩ := exists_isometricTriple_sends_units (baseRight h) (baseLeft h)
    ((baseRight_norm h).trans hh) ((baseLeft_norm h).trans hh)
  let ψ := hermitianModeEquiv.trans T.C
  have hright (A : realTraceZero) : ψ (rightH h hh A) = T.A (baseRight A) := by
    change T.C (hermitianModeEquiv (realOkubo A h)) = _
    rw [← baseFactors_product, ← T.mul, hL, mul_one]
  have hleft (B : realTraceZero) : ψ (leftH h hh B) = T.B (baseLeft B) := by
    change T.C (hermitianModeEquiv (realOkubo h B)) = _
    rw [← baseFactors_product, ← T.mul, hR, one_mul]
  refine ⟨ψ, fun A B => ?_, fun A => T.norm_C (hermitianModeEquiv A)⟩
  let a := (rightH h hh).symm A
  let b := (leftH h hh).symm B
  calc
    ψ (hProduct h hh A B) = T.C (hermitianModeEquiv (realOkubo a b)) := rfl
    _ = octMul (T.A (baseRight a)) (T.B (baseLeft b)) := by
      rw [← baseFactors_product, T.mul]
    _ = octMul (ψ A) (ψ B) := by
      rw [← hright, ← hleft, show rightH h hh a = A from (rightH h hh).apply_symm_apply A,
        show leftH h hh b = B from (leftH h hh).apply_symm_apply B]

/-- Any linear algebra isomorphism from the chosen isotope to octonions preserves the norm. -/
theorem isotope_equiv_norm (h : realTraceZero) (hh : modeNormSq h = 1)
    (ψ : realTraceZero ≃ₗ[ℝ] Octonion)
    (hψ : ∀ A B, ψ (hProduct h hh A B) = octMul (ψ A) (ψ B)) (A : realTraceZero) :
    octNormSq (ψ A) = modeNormSq A := by
  obtain ⟨ψ₀, hψ₀, hN⟩ := exists_isometric_isotope_equiv h hh
  let f := ψ₀.symm.trans ψ
  have hm (x y : Octonion) : f (octMul x y) = octMul (f x) (f y) := by
    have he := hψ₀ (ψ₀.symm x) (ψ₀.symm y)
    rw [ψ₀.apply_symm_apply, ψ₀.apply_symm_apply] at he
    change ψ (ψ₀.symm (octMul x y)) = octMul (ψ (ψ₀.symm x)) (ψ (ψ₀.symm y))
    rw [← he, LinearEquiv.symm_apply_apply, hψ]
  have hn := Isotopy.octNormSq_equiv f hm (ψ₀ A)
  rw [show f (ψ₀ A) = ψ A by simp [f], hN A] at hn
  exact hn

/-- The three factor maps for any `h` with `ν(h) = 1` and any multiplicative choice of ψ. -/
theorem exists_triality_of_isotope_equiv (h : realTraceZero) (hh : modeNormSq h = 1)
    (ψ : realTraceZero ≃ₗ[ℝ] Octonion)
    (hψ : ∀ A B, ψ (hProduct h hh A B) = octMul (ψ A) (ψ B)) :
    ∃ T : IsometricTriple,
      (∀ A, T.A (baseRight A) = ψ (rightH h hh A)) ∧
      (∀ B, T.B (baseLeft B) = ψ (leftH h hh B)) ∧
      (∀ X, T.C (hermitianModeEquiv X) = ψ X) := by
  let A := baseRight.symm.trans ((rightH h hh).trans ψ)
  let B := baseLeft.symm.trans ((leftH h hh).trans ψ)
  let C := hermitianModeEquiv.symm.trans ψ
  have hn := isotope_equiv_norm h hh ψ hψ
  have hA (x : Octonion) : octNormSq (A x) = octNormSq x := by
    change octNormSq (ψ (rightH h hh (baseRight.symm x))) = _
    rw [hn, rightH_apply, right_isometric h hh, ← baseRight_norm, LinearEquiv.apply_symm_apply]
  have hB (y : Octonion) : octNormSq (B y) = octNormSq y := by
    change octNormSq (ψ (leftH h hh (baseLeft.symm y))) = _
    rw [hn, leftH_apply, left_isometric h hh, ← baseLeft_norm, LinearEquiv.apply_symm_apply]
  have hC (z : Octonion) : octNormSq (C z) = octNormSq z := by
    change octNormSq (ψ (hermitianModeEquiv.symm z)) = _
    rw [hn, modeNormSq, LinearEquiv.apply_symm_apply]
  have hm (x y : Octonion) : octMul (A x) (B y) = C (octMul x y) := by
    have he := baseFactors_product (baseRight.symm x) (baseLeft.symm y)
    rw [baseRight.apply_symm_apply, baseLeft.apply_symm_apply] at he
    change octMul (ψ (rightH h hh (baseRight.symm x))) (ψ (leftH h hh (baseLeft.symm y))) =
      ψ (hermitianModeEquiv.symm (octMul x y))
    rw [he, LinearEquiv.symm_apply_apply, ← hψ, hProduct_intertwines]
  refine ⟨⟨A, B, C, hA, hB, hC, hm⟩, ?_, ?_, ?_⟩
  · intro a
    change ψ (rightH h hh (baseRight.symm (baseRight a))) = _
    rw [LinearEquiv.symm_apply_apply]
  · intro b
    change ψ (leftH h hh (baseLeft.symm (baseLeft b))) = _
    rw [LinearEquiv.symm_apply_apply]
  · intro X
    change ψ (hermitianModeEquiv.symm (hermitianModeEquiv X)) = _
    rw [LinearEquiv.symm_apply_apply]

end QuantumLoops.Triality
