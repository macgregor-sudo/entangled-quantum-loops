/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Waves.Modes

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace Matrix
open Challenge.EntangledLoops QuantumLoops.Waves

namespace QuantumLoops.Cubic

/-- The cycle of the three link blocks. -/
def sigma (x : Space 3 3) : Space 3 3 := ofBlocks ![block x 1, block x 2, block x 0]

/-- The diagonal cube-root phase action on the link blocks. -/
def kappa (x : Space 3 3) : Space 3 3 := ofBlocks ![block x 0, omega • block x 1, omega ^ 2 • block x 2]

/-- Transpose the links and reverse their order about the first link. -/
def transposeReverse (x : Space 3 3) : Space 3 3 := ofBlocks ![(block x 0)ᵀ, (block x 2)ᵀ, (block x 1)ᵀ]

private theorem omega_mul_sq : omega * omega ^ 2 = 1 := by rw [← pow_succ', omega_cube]
private theorem omega_sq_mul : omega ^ 2 * omega = 1 := by rw [mul_comm, omega_mul_sq]
private theorem omega_sq_mul_sq : omega ^ 2 * omega ^ 2 = omega := by
  calc
    omega ^ 2 * omega ^ 2 = omega ^ 3 * omega := by ring
    _ = omega := by rw [omega_cube, one_mul]
private theorem omega_sq_sq : (omega ^ 2) ^ 2 = omega := by rw [pow_two, omega_sq_mul_sq]
private theorem omega_sq_cube : (omega ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, omega_cube, one_pow]
private theorem star_omega_sq : star (omega ^ 2) = omega := by
  rw [star_pow, star_omega, pow_two, omega_sq_mul_sq]

private theorem starEnd_omega : (starRingEnd ℂ) omega = omega ^ 2 := star_omega
private theorem starEnd_omega_sq : (starRingEnd ℂ) (omega ^ 2) = omega := star_omega_sq

theorem sigma_Ncubic (x : Space 3 3) : Ncubic (sigma x) = Ncubic x := by
  simp only [Ncubic, sigma, Core.block_ofBlocks, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (block x 1).det + (block x 2).det + (block x 0).det -
    (block x 1 * block x 2 * block x 0).trace = _
  rw [Matrix.trace_mul_cycle]
  ring

theorem kappa_Ncubic (x : Space 3 3) : Ncubic (kappa x) = Ncubic x := by
  simp [Ncubic, kappa, smul_smul, smul_eq_mul, omega_cube, omega_sq_cube]

theorem transposeReverse_Ncubic (x : Space 3 3) : Ncubic (transposeReverse x) = Ncubic x := by
  simp only [Ncubic, transposeReverse, Core.block_ofBlocks, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (block x 0)ᵀ.det + (block x 2)ᵀ.det + (block x 1)ᵀ.det -
    ((block x 0)ᵀ * (block x 2)ᵀ * (block x 1)ᵀ).trace = _
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.trace_transpose, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle]
  simp [Matrix.det_transpose]
  ring

theorem sigma_modes (x : Space 3 3) (s : Fin 3) : mode (sigma x) s = phase 1 s • mode x s := by
  fin_cases s <;> simp [mode, sigma, phase, Fin.sum_univ_three, smul_add, smul_smul]
  · abel
  · simp only [starEnd_omega, mul_left_comm omega sqrt3⁻¹, omega_mul_sq, mul_one]
    rw [omega_sq_sq]
    simp only [mul_comm omega sqrt3⁻¹, ← pow_two]
    abel
  · simp only [starEnd_omega, mul_left_comm (omega ^ 2) sqrt3⁻¹, ← pow_two, omega_sq_sq,
      omega_sq_mul, mul_one]
    simp only [mul_comm (omega ^ 2) sqrt3⁻¹]
    abel

theorem kappa_modes (x : Space 3 3) (s : Fin 3) : mode (kappa x) s = mode x (s - 1) := by
  fin_cases s <;> simp [mode, kappa, phase, Fin.sum_univ_three, smul_add, smul_smul]
  · simp only [starEnd_omega, omega_sq_sq, add_assoc]
  · simp only [starEnd_omega, omega_sq_mul, omega_sq_sq, omega_mul_sq, mul_one]
  · simp only [starEnd_omega, ← pow_two, omega_sq_sq, add_assoc]

theorem transposeReverse_modes (x : Space 3 3) (s : Fin 3) :
    mode (transposeReverse x) s = (mode x (-s))ᵀ := by
  fin_cases s <;>
    simp [mode, transposeReverse, phase, Fin.sum_univ_three, Matrix.transpose_add]
  all_goals abel

theorem kappa_pPhase (s : Fin 3) : kappa (pPhase s) = pPhase (s + 1) := by
  apply Core.ext_block
  intro j
  fin_cases s <;> fin_cases j <;>
    simp [kappa, phase, smul_smul, div_eq_mul_inv]
  all_goals rw [← mul_assoc]; simp only [← pow_two, omega_sq_sq, omega_mul_sq, omega_sq_mul, one_mul]

theorem transposeReverse_pPhase (s : Fin 3) : transposeReverse (pPhase s) = pPhase (-s) := by
  apply Core.ext_block
  intro j
  fin_cases s <;> fin_cases j <;> simp [transposeReverse, phase]

theorem sigma_three (x : Space 3 3) : sigma (sigma (sigma x)) = x := by
  apply Core.ext_block
  intro j
  fin_cases j <;> rfl

theorem kappa_three (x : Space 3 3) : kappa (kappa (kappa x)) = x := by
  apply Core.ext_block
  intro j
  fin_cases j <;> simp [kappa, smul_smul, ← pow_two]

theorem transposeReverse_two (x : Space 3 3) : transposeReverse (transposeReverse x) = x := by
  apply Core.ext_block
  intro j
  fin_cases j <;> rfl

theorem trace_frob_transpose (a : Mat3) :
    ((aᵀ)ᴴ * aᵀ).trace = (aᴴ * a).trace := by
  rw [show (aᵀ)ᴴ = (aᴴ)ᵀ by rfl, Matrix.trace_transpose_mul]

def linkUnitary (f g : Space 3 3 → Space 3 3)
    (hleft : Function.LeftInverse g f) (hright : Function.RightInverse g f)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (c : ℂ) x, f (c • x) = c • f x)
    (hn : ∀ x, ⟪f x, f x⟫_ℂ = ⟪x, x⟫_ℂ) : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3 where
  toFun := f
  invFun := g
  left_inv := hleft
  right_inv := hright
  map_add' := hadd
  map_smul' := hsmul
  norm_map' x := by
    have h := congrArg Complex.re (hn x)
    change RCLike.re ⟪f x, f x⟫_ℂ = RCLike.re ⟪x, x⟫_ℂ at h
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The cyclic shift is unitary. -/
def sigmaUnitary : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3 :=
  linkUnitary sigma (sigma ∘ sigma) sigma_three sigma_three (by
    intro x y; apply Core.ext_block; intro j; fin_cases j <;> rfl) (by
    intro c x; apply Core.ext_block; intro j; fin_cases j <;> rfl) (by
    intro x; rw [Core.inner_eq_sum_trace, Core.inner_eq_sum_trace]; simp [sigma, Fin.sum_univ_three]; ring)

/-- The cube-root phase shift is unitary. -/
def kappaUnitary : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3 :=
  linkUnitary kappa (kappa ∘ kappa) kappa_three kappa_three (by
    intro x y; apply Core.ext_block; intro j; fin_cases j <;> simp [kappa, smul_add]) (by
    intro c x; apply Core.ext_block; intro j; fin_cases j <;> simp [kappa, smul_comm c]) (by
    intro x; rw [Core.inner_eq_sum_trace, Core.inner_eq_sum_trace]
    simp [kappa, Fin.sum_univ_three, ← mul_assoc])

/-- The reversed list of transposed links is unitary. -/
def transposeReverseUnitary : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3 :=
  linkUnitary transposeReverse transposeReverse transposeReverse_two transposeReverse_two (by
    intro x y; apply Core.ext_block; intro j; fin_cases j <;> rfl) (by
    intro c x; apply Core.ext_block; intro j; fin_cases j <;> rfl) (by
    intro x
    rw [Core.inner_eq_sum_trace, Core.inner_eq_sum_trace]
    simp [transposeReverse, Fin.sum_univ_three, trace_frob_transpose]
    ring)

theorem sigma_mem_compactE6 : sigmaUnitary ∈ compactE6 := sigma_Ncubic

theorem kappa_mem_compactE6 : kappaUnitary ∈ compactE6 := kappa_Ncubic

theorem transposeReverse_mem_compactE6 : transposeReverseUnitary ∈ compactE6 := transposeReverse_Ncubic

end QuantumLoops.Cubic
