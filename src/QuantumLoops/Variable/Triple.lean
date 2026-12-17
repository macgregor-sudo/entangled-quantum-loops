/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Isotopy.Product

/-! Isometric triples on the compact real octonions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Challenge.EntangledLoops QuantumLoops.Measure

namespace QuantumLoops.Variable

/-- Isometries on both inputs and the output intertwining octonion multiplication. -/
structure IsometricTriple where
  A : Octonion ≃ₗ[ℝ] Octonion
  B : Octonion ≃ₗ[ℝ] Octonion
  C : Octonion ≃ₗ[ℝ] Octonion
  norm_A (x : Octonion) : octNormSq (A x) = octNormSq x
  norm_B (x : Octonion) : octNormSq (B x) = octNormSq x
  norm_C (x : Octonion) : octNormSq (C x) = octNormSq x
  mul (x y : Octonion) : octMul (A x) (B y) = C (octMul x y)

end QuantumLoops.Variable
