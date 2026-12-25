/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.Albert
public import ThirteenPlanes.Tits.TitsSquare
public import Glennie.Diagonalization

/-!
# The stabilizer of `𝟏` in compact `E₆` is the automorphism group of `(J, ∘)`

Restriction to the real form and complex linear extension give inverse descriptions of this
stabilizer.

* `exists_jordanAut_of_commute`: a complex linear isometry `g` of `ℂ²⁷` commuting with `τ` and
  preserving the Jordan product `jmul` restricts, through `albertCoord`, to a Jordan automorphism
  `f` of the Albert algebra `Hermitian3`. That every `g ∈ compactE6` with `g e₀ = e₀` commutes
  with `τ` and preserves `jmul` follows from the sharp map at the unit maximizer (`Null.stab_e0_commute`); the two directions
  are combined in `Null.stab_e0_jordanAut` and `Null.jordanAut_extends_albertC`.
* `jordanAut_extends`: every Jordan automorphism `f` of `Hermitian3` extends uniquely to a
  `g ∈ compactE6` with `g e₀ = e₀` and `g ∘ albertCoord = albertCoord ∘ f`.

## Ingredients

* `jordanTrace_jordanAut`: a Jordan automorphism of the Albert algebra preserves the trace. The
  proof diagonalizes by a compact automorphism (`Glennie.native_diagonalization` of
  albert-sequential-measurements); the images
  of the three diagonal idempotents are nonzero idempotents, each of trace at least one, with
  total trace three, so each has trace one.
* `Ncubic_eq`: `6 N(x) = Tr(x)³ − 3 Tr(x) Tr(x ∘ x) + 2 Tr(x ∘ (x ∘ x))` on all of `ℂ²⁷`, the
  Newton identity of the generic norm; so a complex linear map preserving `Tr` and `∘` preserves
  `N`.
* The extension `x = a + i b ↦ f̃ a + i f̃ b` is unitary because the trace form on `J` is real.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Measure

open Challenge.EntangledLoops AlbertLean.Generic.C1Coordinates

/-! ## Jordan automorphisms preserve the trace -/

/-- A Jordan automorphism of the Albert algebra `Glennie.Albert` fixes the identity element. -/
lemma glennie_aut_one {φ : Glennie.Albert ≃ₗ[ℝ] Glennie.Albert}
    (hφ : ∀ x y, φ (Glennie.jordan x y) = Glennie.jordan (φ x) (φ y)) : φ 1 = 1 := by
  have h := hφ 1 (φ.symm 1)
  rw [Glennie.jordan_unit_left, LinearEquiv.apply_symm_apply, Glennie.jordan_unit_right] at h
  exact h.symm

lemma glennie_trace_add (x y : Glennie.Albert) :
    Glennie.trace (x + y) = Glennie.trace x + Glennie.trace y := by
  simp only [Glennie.trace, Glennie.Albert.add_d0, Glennie.Albert.add_d1, Glennie.Albert.add_d2]
  ring

lemma glennie_trace_smul (r : ℝ) (x : Glennie.Albert) :
    Glennie.trace (r • x) = r * Glennie.trace x := by
  simp only [Glennie.trace, Glennie.Albert.smul_d0, Glennie.Albert.smul_d1, Glennie.Albert.smul_d2]
  ring

/-- A nonzero idempotent of the Albert algebra has trace at least one (its diagonalized form has
entries `0` or `1`, not all zero). -/
lemma glennie_one_le_trace {q : Glennie.Albert} (hq : Glennie.jordan q q = q) (h0 : q ≠ 0) :
    1 ≤ Glennie.trace q := by
  obtain ⟨g, h01, h02, h12⟩ := Glennie.native_diagonalization q
  set d := g.equiv q with hd_def
  have hd : Glennie.jordan d d = d := by rw [hd_def, ← g.map_jordan, hq]
  have e0 := congrArg Glennie.Albert.d0 hd
  have e1 := congrArg Glennie.Albert.d1 hd
  have e2 := congrArg Glennie.Albert.d2 hd
  rw [Glennie.jordan_d0, h01, h02] at e0
  rw [Glennie.jordan_d1, h01, h12] at e1
  rw [Glennie.jordan_d2, h02, h12] at e2
  have hz : Glennie.octDot 0 0 = 0 := by rw [Glennie.octDot_coordinates]; simp
  rw [hz] at e0 e1 e2
  have hdne : d ≠ 0 := fun h => h0 (g.equiv.injective (h.trans (map_zero _).symm))
  have htr : Glennie.trace q = d.d0 + d.d1 + d.d2 := by rw [← g.map_trace]; rfl
  rw [htr]
  have k0 : d.d0 * (d.d0 - 1) = 0 := by linear_combination e0
  have k1 : d.d1 * (d.d1 - 1) = 0 := by linear_combination e1
  have k2 : d.d2 * (d.d2 - 1) = 0 := by linear_combination e2
  rcases mul_eq_zero.mp k0 with a | a <;> rcases mul_eq_zero.mp k1 with b | b <;>
    rcases mul_eq_zero.mp k2 with c | c <;> try linarith
  exact absurd (Glennie.Albert.ext a b c h01 h02 h12) hdne

/-- A Jordan automorphism of the Albert algebra `Glennie.Albert` preserves the trace. -/
theorem glennie_trace_aut {φ : Glennie.Albert ≃ₗ[ℝ] Glennie.Albert}
    (hφ : ∀ x y, φ (Glennie.jordan x y) = Glennie.jordan (φ x) (φ y)) (x : Glennie.Albert) :
    Glennie.trace (φ x) = Glennie.trace x := by
  obtain ⟨g, h01, h02, h12⟩ := Glennie.native_diagonalization x
  set d := g.equiv x with hd_def
  have hE := Glennie.standardFrame_isFrame
  set E := Glennie.standardFrame
  have hsymm : ∀ u v, g.equiv.symm (Glennie.jordan u v) =
      Glennie.jordan (g.equiv.symm u) (g.equiv.symm v) := by
    intro u v
    apply g.equiv.injective
    rw [g.map_jordan, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  have hdE : d = d.d0 • E 0 + d.d1 • E 1 + d.d2 • E 2 := by
    apply Glennie.Albert.ext <;>
      simp [E, Glennie.standardFrame, h01, h02, h12]
  -- the pulled-back frame `p i = g⁻¹ E i` and its image `r i = φ (p i)`
  set r : Fin 3 → Glennie.Albert := fun i => φ (g.equiv.symm (E i)) with hr_def
  have hr_idem : ∀ i, Glennie.jordan (r i) (r i) = r i := by
    intro i
    simp only [hr_def]
    rw [← hφ, ← hsymm, hE.idempotent]
  have hr_ne : ∀ i, r i ≠ 0 := by
    intro i h
    have h' : E i = 0 := by
      have := congrArg (fun z => g.equiv (φ.symm z)) h
      simpa [hr_def] using this
    have := hE.trace_one i
    rw [h'] at this
    simp [Glennie.trace] at this
  have hr_sum : r 0 + r 1 + r 2 = 1 := by
    simp only [hr_def]
    rw [← map_add, ← map_add, ← map_add, ← map_add, hE.sum_unit,
      glennie_aut_one hsymm, glennie_aut_one hφ]
  have t0 := glennie_one_le_trace (hr_idem 0) (hr_ne 0)
  have t1 := glennie_one_le_trace (hr_idem 1) (hr_ne 1)
  have t2 := glennie_one_le_trace (hr_idem 2) (hr_ne 2)
  have tsum : Glennie.trace (r 0) + Glennie.trace (r 1) + Glennie.trace (r 2) = 3 := by
    rw [← glennie_trace_add, ← glennie_trace_add, hr_sum]
    simp [Glennie.trace]
    norm_num
  have hx : x = g.equiv.symm d := by rw [hd_def, LinearEquiv.symm_apply_apply]
  have hφx : φ x = d.d0 • r 0 + d.d1 • r 1 + d.d2 • r 2 := by
    rw [hx]
    conv_lhs => rw [hdE]
    simp only [map_add, map_smul, hr_def]
  have htx : Glennie.trace x = d.d0 + d.d1 + d.d2 := by rw [← g.map_trace]; rfl
  have T0 : Glennie.trace (r 0) = 1 := by linarith
  have T1 : Glennie.trace (r 1) = 1 := by linarith
  have T2 : Glennie.trace (r 2) = 1 := by linarith
  rw [hφx, glennie_trace_add, glennie_trace_add, glennie_trace_smul, glennie_trace_smul,
    glennie_trace_smul, T0, T1, T2, htx]
  ring

/- The coordinate equivalence and product comparison follow `glennieAlbertEquiv` and
`glennieAlbertEquiv_jordan` in `src/AlbertCarrierBridge.lean`, lines 15–48, of
https://github.com/macgregor-sudo/cartan-cubic-planes at
`1757cc7c89275ab7add4f8bbde4ca7171422bbc4` (Apache-2.0, PALOMAR-2026-11-27-000073),
earlier AI-generated work of Robert R. MacGregor. The forward map `toGlennie` is
separate from `toGlennieEquiv`, and the comparison lemmas use local names.
Thanks to the contributors to cartan-cubic-planes.
"If I have seen further it is by standing on the sholders of Giants." — Isaac Newton, letter to Robert Hooke, 1676. -/

/-- `toGlennie` as a real linear equivalence. -/
def toGlennieEquiv : Hermitian3 ≃ₗ[ℝ] Glennie.Albert where
  toFun := toGlennie
  invFun x := (![x.d0, x.d1, x.d2], ![x.o01, x.o02, x.o12])
  left_inv x := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toGlennieEquiv_apply (y : Hermitian3) : toGlennieEquiv y = toGlennie y := rfl

lemma trace_toGlennie (y : Hermitian3) : Glennie.trace (toGlennie y) = jordanTrace y := by
  simp [Glennie.trace, toGlennie, jordanTrace, Fin.sum_univ_three]

/-- A real linear automorphism of `Hermitian3`, read in `Glennie.Albert`. -/
def glennieConj (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) : Glennie.Albert ≃ₗ[ℝ] Glennie.Albert :=
  (toGlennieEquiv.symm.trans f).trans toGlennieEquiv

lemma glennieConj_toGlennie (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) (y : Hermitian3) :
    glennieConj f (toGlennie y) = toGlennie (f y) := by
  simp only [glennieConj, LinearEquiv.trans_apply, ← toGlennieEquiv_apply,
    LinearEquiv.symm_apply_apply]

lemma glennieConj_jordan (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) (x z : Glennie.Albert) :
    glennieConj f (Glennie.jordan x z) =
      Glennie.jordan (glennieConj f x) (glennieConj f z) := by
  obtain ⟨a, rfl⟩ := toGlennieEquiv.surjective x
  obtain ⟨b, rfl⟩ := toGlennieEquiv.surjective z
  simp only [toGlennieEquiv_apply]
  rw [← toGlennie_jordanMul, glennieConj_toGlennie, glennieConj_toGlennie, glennieConj_toGlennie,
    hf, toGlennie_jordanMul]

/-- A Jordan automorphism `f` of the Albert algebra `Hermitian3` (a real linear bijection
preserving `jordanMul`) preserves the trace. -/
theorem jordanTrace_jordanAut (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) (y : Hermitian3) :
    jordanTrace (f y) = jordanTrace y := by
  have h := glennie_trace_aut (glennieConj_jordan f hf) (toGlennie y)
  rwa [glennieConj_toGlennie, trace_toGlennie, trace_toGlennie] at h

/-- A Jordan automorphism fixes the identity matrix. -/
lemma jordanAut_one (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) : f hermitianOne = hermitianOne := by
  apply toGlennieEquiv.injective
  rw [toGlennieEquiv_apply, ← glennieConj_toGlennie]
  exact glennie_aut_one (glennieConj_jordan f hf)

/-- A Jordan automorphism preserves the trace form `Tr(a ∘ b)`. -/
lemma jordanTrace_jordanMul_jordanAut (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) (a b : Hermitian3) :
    jordanTrace (jordanMul (f a) (f b)) = jordanTrace (jordanMul a b) := by
  rw [← hf, jordanTrace_jordanAut f hf]

/-! ## The Jordan product of `ℂ²⁷` is complex bilinear, and `N` is determined by it -/

namespace Albert

open AlbertLean.Generic.TitsLinear AlbertLean.Generic.TitsSquare

lemma toTau_toFT_jmul (x y : Space 3 3) :
    toTau (R := ℂ) (toFT (jmul x y)) = toTau (toFT x) * toTau (toFT y) := by
  rw [toFT_jmul, toTau_polarProduct]

lemma jmul_add_left (x y z : Space 3 3) : jmul (x + y) z = jmul x z + jmul y z := by
  apply toFT_injective
  apply (toTau (R := ℂ)).injective
  simp only [toTau_toFT_jmul, toFT_add, map_add, add_mul]

lemma jmul_add_right (x y z : Space 3 3) : jmul x (y + z) = jmul x y + jmul x z := by
  rw [jmul_comm, jmul_add_left, jmul_comm y, jmul_comm z]

lemma jmul_smul_left (c : ℂ) (x y : Space 3 3) : jmul (c • x) y = c • jmul x y := by
  apply toFT_injective
  apply (toTau (R := ℂ)).injective
  simp only [toTau_toFT_jmul, toFT_smul, map_smul, smul_mul_assoc]

lemma jmul_smul_right (c : ℂ) (x y : Space 3 3) : jmul x (c • y) = c • jmul x y := by
  rw [jmul_comm, jmul_smul_left, jmul_comm]

/-- The Jordan product of `a + i b` and `c + i d`. -/
lemma jmul_re_im (a b c d : Space 3 3) :
    jmul (a + Complex.I • b) (c + Complex.I • d) =
      jmul a c - jmul b d + Complex.I • (jmul a d + jmul b c) := by
  rw [jmul_add_left, jmul_add_right, jmul_add_right, jmul_smul_left, jmul_smul_left,
    jmul_smul_right, jmul_smul_right, smul_smul, Complex.I_mul_I, smul_add]
  rw [neg_one_smul]
  abel

/-- The Newton identity for the cubic norm: `6 N(x) = Tr(x)³ − 3 Tr(x) ⟪τx, x⟫ + 2 ⟪τx, x ∘ x⟫`,
with `⟪τx, y⟫ = Tr(x ∘ y)` (`inner_one_jmul`). -/
theorem Ncubic_eq (x : Space 3 3) :
    6 * Ncubic x = ⟪one, x⟫_ℂ ^ 3 - 3 * ⟪one, x⟫_ℂ * ⟪tauMap x, x⟫_ℂ +
      2 * ⟪tauMap x, jsq x⟫_ℂ := by
  simp only [jsq, inner_one_eq]
  simp [Ncubic, PiLp.inner_apply, tauMap, ofBlocks, block, sharpMap, one,
    Matrix.det_fin_three, Matrix.adjugate_fin_three, Matrix.trace_fin_three, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.conjTranspose_apply]
  ring

/-- A complex linear map preserving `Tr` and the Jordan product preserves the cubic `N`. -/
theorem Ncubic_map (g : Space 3 3 →ₗ[ℂ] Space 3 3) (hT : ∀ x, ⟪one, g x⟫_ℂ = ⟪one, x⟫_ℂ)
    (hm : ∀ x y, g (jmul x y) = jmul (g x) (g y)) (x : Space 3 3) :
    Ncubic (g x) = Ncubic x := by
  have h2 : ⟪tauMap (g x), g x⟫_ℂ = ⟪tauMap x, x⟫_ℂ := by
    rw [← inner_one_jmul, ← inner_one_jmul, ← hm, hT]
  have h3 : ⟪tauMap (g x), jsq (g x)⟫_ℂ = ⟪tauMap x, jsq x⟫_ℂ := by
    rw [← jmul_self, ← hm, jmul_self, ← inner_one_jmul, ← inner_one_jmul, ← hm, hT]
  have h := Ncubic_eq (g x)
  rw [hT, h2, h3, ← Ncubic_eq] at h
  exact mul_left_cancel₀ (by norm_num) h

end Albert

open Albert

/-! ## Closure of `J` -/

lemma add_mem_Jset {x y : Space 3 3} (hx : x ∈ Jset) (hy : y ∈ Jset) : x + y ∈ Jset := by
  change tauMap (x + y) = x + y
  rw [tauMap_add, hx, hy]

lemma sub_mem_Jset {x y : Space 3 3} (hx : x ∈ Jset) (hy : y ∈ Jset) : x - y ∈ Jset := by
  change tauMap (x - y) = x - y
  rw [tauMap_sub, hx, hy]

lemma ofReal_smul_mem_Jset (r : ℝ) {x : Space 3 3} (hx : x ∈ Jset) : (r : ℂ) • x ∈ Jset := by
  change tauMap ((r : ℂ) • x) = (r : ℂ) • x
  rw [tau_smul, hx, Complex.star_def, Complex.conj_ofReal]

/-- The decomposition of `a + i b` returns `a` and `b`. -/
lemma jRe_jIm_re_im {a b : Space 3 3} (ha : a ∈ Jset) (hb : b ∈ Jset) :
    jRe (a + Complex.I • b) = a ∧ jIm (a + Complex.I • b) = b := by
  obtain ⟨p, -, hp⟩ := exists_unique_re_im (a + Complex.I • b)
  have h1 := hp (a, b) ⟨ha, hb, rfl⟩
  have h2 := hp (jRe (a + Complex.I • b), jIm (a + Complex.I • b))
    ⟨jRe_mem _, jIm_mem _, (jRe_add_I_jIm _).symm⟩
  have := h2.trans h1.symm
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- For `a, b ∈ J`, `‖a + i b‖² = ‖a‖² + ‖b‖²`, since the Hermitian product is real on `J`. -/
lemma norm_sq_re_im {a b : Space 3 3} (ha : a ∈ Jset) (hb : b ∈ Jset) :
    ‖a + Complex.I • b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hreal : (⟪a, b⟫_ℂ).im = 0 := by
    rw [← range_albertCoord] at ha hb
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    rw [inner_albertCoord, Complex.ofReal_im]
  rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, Complex.norm_I, one_mul]
  simp [hreal]

/-! ## Extending a Jordan automorphism to `ℂ²⁷` -/

/-- The real linear map `albertCoord ∘ f ∘ albertCoordInv` induced on `J` by `f`. -/
def realExt (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) : Space 3 3 →ₗ[ℝ] Space 3 3 :=
  albertCoord ∘ₗ f.toLinearMap ∘ₗ albertCoordInv

lemma realExt_mem (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) (x : Space 3 3) : realExt f x ∈ Jset :=
  albertCoord_mem_Jset _

lemma realExt_albertCoord (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) (y : Hermitian3) :
    realExt f (albertCoord y) = albertCoord (f y) := by
  simp [realExt, albertCoordInv_albertCoord]

lemma realExt_ofReal_smul (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) (r : ℝ) (x : Space 3 3) :
    realExt f ((r : ℂ) • x) = (r : ℂ) • realExt f x := by
  rw [Complex.coe_smul, map_smul, Complex.coe_smul]

lemma realExt_symm_realExt (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) {a : Space 3 3} (ha : a ∈ Jset) :
    realExt f.symm (realExt f a) = a := by
  simp [realExt, albertCoordInv_albertCoord, albertCoord_albertCoordInv ha]

/-- The complex linear extension `a + i b ↦ f̃ a + i f̃ b` of `f̃ = realExt f`. -/
def complexExtFun (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) (x : Space 3 3) : Space 3 3 :=
  realExt f (jRe x) + Complex.I • realExt f (jIm x)

lemma complexExtFun_re_im (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) {a b : Space 3 3} (ha : a ∈ Jset)
    (hb : b ∈ Jset) :
    complexExtFun f (a + Complex.I • b) = realExt f a + Complex.I • realExt f b := by
  obtain ⟨h1, h2⟩ := jRe_jIm_re_im ha hb
  rw [complexExtFun, h1, h2]

lemma complexExtFun_add (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) (x y : Space 3 3) :
    complexExtFun f (x + y) = complexExtFun f x + complexExtFun f y := by
  have hxy : x + y = (jRe x + jRe y) + Complex.I • (jIm x + jIm y) := by
    conv_lhs => rw [← jRe_add_I_jIm x, ← jRe_add_I_jIm y]
    rw [smul_add]; abel
  rw [hxy, complexExtFun_re_im f (add_mem_Jset (jRe_mem x) (jRe_mem y))
    (add_mem_Jset (jIm_mem x) (jIm_mem y)), complexExtFun, complexExtFun, map_add, map_add,
    smul_add]
  abel

/-- `c (u + i v) = (Re c · u − Im c · v) + i (Re c · v + Im c · u)`. -/
lemma smul_re_im (c : ℂ) (u v : Space 3 3) :
    c • (u + Complex.I • v) = ((c.re : ℂ) • u - (c.im : ℂ) • v) +
      Complex.I • ((c.re : ℂ) • v + (c.im : ℂ) • u) := by
  ext p
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

lemma complexExtFun_smul (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) (c : ℂ) (x : Space 3 3) :
    complexExtFun f (c • x) = c • complexExtFun f x := by
  conv_lhs => rw [← jRe_add_I_jIm x, smul_re_im]
  rw [complexExtFun_re_im f
    (sub_mem_Jset (ofReal_smul_mem_Jset _ (jRe_mem x)) (ofReal_smul_mem_Jset _ (jIm_mem x)))
    (add_mem_Jset (ofReal_smul_mem_Jset _ (jIm_mem x)) (ofReal_smul_mem_Jset _ (jRe_mem x)))]
  rw [map_sub, map_add, realExt_ofReal_smul, realExt_ofReal_smul, realExt_ofReal_smul,
    realExt_ofReal_smul, complexExtFun, smul_re_im]

/-- The complex linear extension of `realExt f`. -/
def complexExt (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) : Space 3 3 →ₗ[ℂ] Space 3 3 where
  toFun := complexExtFun f
  map_add' := complexExtFun_add f
  map_smul' := complexExtFun_smul f

lemma complexExt_re_im (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) {a b : Space 3 3} (ha : a ∈ Jset)
    (hb : b ∈ Jset) :
    complexExt f (a + Complex.I • b) = realExt f a + Complex.I • realExt f b :=
  complexExtFun_re_im f ha hb

lemma complexExt_of_mem (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) {a : Space 3 3} (ha : a ∈ Jset) :
    complexExt f a = realExt f a := by
  have h := complexExt_re_im f ha (show (0 : Space 3 3) ∈ Jset from by
    change tauMap 0 = 0
    simpa using tau_smul 0 0)
  simpa using h

lemma complexExt_albertCoord (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) (y : Hermitian3) :
    complexExt f (albertCoord y) = albertCoord (f y) := by
  rw [complexExt_of_mem f (albertCoord_mem_Jset y), realExt_albertCoord]

lemma complexExt_symm_complexExt (f : Hermitian3 ≃ₗ[ℝ] Hermitian3) (x : Space 3 3) :
    complexExt f.symm (complexExt f x) = x := by
  conv_lhs => rw [← jRe_add_I_jIm x]
  rw [complexExt_re_im f (jRe_mem x) (jIm_mem x),
    complexExt_re_im f.symm (realExt_mem f _) (realExt_mem f _),
    realExt_symm_realExt f (jRe_mem x), realExt_symm_realExt f (jIm_mem x), jRe_add_I_jIm]

lemma zero_mem_Jset : (0 : Space 3 3) ∈ Jset := by
  rw [← range_albertCoord]
  exact ⟨0, map_zero _⟩

/-- `realExt f` preserves the Jordan product on `J`. -/
lemma realExt_jmul (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) {a b : Space 3 3} (ha : a ∈ Jset)
    (hb : b ∈ Jset) : realExt f (jmul a b) = jmul (realExt f a) (realExt f b) := by
  rw [← range_albertCoord] at ha hb
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  rw [jmul_albertCoord, realExt_albertCoord, realExt_albertCoord, realExt_albertCoord, hf,
    jmul_albertCoord]

lemma complexExt_jmul (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) (x y : Space 3 3) :
    complexExt f (jmul x y) = jmul (complexExt f x) (complexExt f y) := by
  have ha := jRe_mem x
  have hb := jIm_mem x
  have hc := jRe_mem y
  have hd := jIm_mem y
  conv_lhs => rw [← jRe_add_I_jIm x, ← jRe_add_I_jIm y]
  conv_rhs => rw [← jRe_add_I_jIm x, ← jRe_add_I_jIm y]
  rw [jmul_re_im, complexExt_re_im f (sub_mem_Jset (jmul_mem_Jset ha hc) (jmul_mem_Jset hb hd))
    (add_mem_Jset (jmul_mem_Jset ha hd) (jmul_mem_Jset hb hc)), complexExt_re_im f ha hb,
    complexExt_re_im f hc hd, jmul_re_im, map_sub, map_add, realExt_jmul f hf ha hc,
    realExt_jmul f hf hb hd, realExt_jmul f hf ha hd, realExt_jmul f hf hb hc]

lemma complexExt_inner_one (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) (x : Space 3 3) :
    ⟪one, complexExt f x⟫_ℂ = ⟪one, x⟫_ℂ := by
  have hJ : ∀ a, a ∈ Jset → ⟪one, realExt f a⟫_ℂ = ⟪one, a⟫_ℂ := by
    intro a ha
    rw [← range_albertCoord] at ha
    obtain ⟨a', rfl⟩ := ha
    rw [realExt_albertCoord, inner_one_albertCoord, inner_one_albertCoord,
      jordanTrace_jordanAut f hf]
  conv_lhs => rw [← jRe_add_I_jIm x]
  conv_rhs => rw [← jRe_add_I_jIm x]
  rw [complexExt_re_im f (jRe_mem x) (jIm_mem x), inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right, hJ _ (jRe_mem x), hJ _ (jIm_mem x)]

lemma norm_realExt (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) {a : Space 3 3} (ha : a ∈ Jset) :
    ‖realExt f a‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [← range_albertCoord] at ha
  obtain ⟨a', rfl⟩ := ha
  rw [realExt_albertCoord, @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, inner_albertCoord,
    inner_albertCoord, jordanTrace_jordanMul_jordanAut f hf]

lemma norm_complexExt (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) (x : Space 3 3) :
    ‖complexExt f x‖ = ‖x‖ := by
  have h : ‖complexExt f x‖ ^ 2 = ‖x‖ ^ 2 := by
    conv_lhs => rw [← jRe_add_I_jIm x]
    conv_rhs => rw [← jRe_add_I_jIm x]
    rw [complexExt_re_im f (jRe_mem x) (jIm_mem x),
      norm_sq_re_im (realExt_mem f _) (realExt_mem f _), norm_sq_re_im (jRe_mem x) (jIm_mem x),
      norm_realExt f hf (jRe_mem x), norm_realExt f hf (jIm_mem x)]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The unitary extension of a Jordan automorphism `f` to `ℂ²⁷`. -/
def complexExtIso (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3 where
  toLinearMap := complexExt f
  invFun := complexExt f.symm
  left_inv := complexExt_symm_complexExt f
  right_inv x := by
    have h := complexExt_symm_complexExt f.symm x
    rwa [LinearEquiv.symm_symm] at h
  norm_map' := norm_complexExt f hf

lemma complexExtIso_apply (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) (x : Space 3 3) :
    complexExtIso f hf x = complexExt f x := rfl

/-- Two complex linear maps that agree on `J` agree everywhere. -/
lemma eq_of_eq_on_Jset {g g' : Space 3 3 →ₗ[ℂ] Space 3 3}
    (h : ∀ a, a ∈ Jset → g a = g' a) (x : Space 3 3) : g x = g' x := by
  rw [← jRe_add_I_jIm x, map_add, map_add, map_smul, map_smul, h _ (jRe_mem x),
    h _ (jIm_mem x)]

/-- **Stabilizer of `e₀`** (`theorem_B_null`), extension direction. Every Jordan automorphism `f`
of the Albert algebra `Hermitian3` extends, through `albertCoord`, to a unique complex linear
isometry `g` of `ℂ²⁷`; this `g` lies in `compactE6` and fixes `e₀`. -/
theorem jordanAut_extends (f : Hermitian3 ≃ₗ[ℝ] Hermitian3)
    (hf : ∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) :
    ∃! g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3,
      g ∈ compactE6 ∧ g e0 = e0 ∧ ∀ y, g (albertCoord y) = albertCoord (f y) := by
  refine ⟨complexExtIso f hf, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    exact Ncubic_map (complexExt f) (complexExt_inner_one f hf) (complexExt_jmul f hf) x
  · rw [e0, map_smul, complexExtIso_apply, ← albertCoord_one, complexExt_albertCoord,
      jordanAut_one f hf]
  · exact complexExt_albertCoord f
  · rintro g' ⟨-, -, hg'⟩
    apply LinearIsometryEquiv.ext
    intro x
    have := eq_of_eq_on_Jset (g := g'.toLinearEquiv.toLinearMap) (g' := complexExt f) (by
      intro a ha
      rw [← range_albertCoord] at ha
      obtain ⟨a', rfl⟩ := ha
      exact (hg' a').trans (complexExt_albertCoord f a').symm) x
    exact this

/-! ## Restriction to `J` -/

/-- A complex linear isometry commuting with `τ` maps `J` into `J`. -/
lemma map_mem_Jset_of_commute (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3)
    (hτ : ∀ x, g (tauMap x) = tauMap (g x)) {a : Space 3 3} (ha : a ∈ Jset) : g a ∈ Jset := by
  change tauMap (g a) = g a
  rw [← hτ, ha]

lemma symm_commute (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3)
    (hτ : ∀ x, g (tauMap x) = tauMap (g x)) (x : Space 3 3) :
    g.symm (tauMap x) = tauMap (g.symm x) := by
  apply g.injective
  rw [LinearIsometryEquiv.apply_symm_apply, hτ, LinearIsometryEquiv.apply_symm_apply]

/-- The real linear map `albertCoordInv ∘ g ∘ albertCoord` of `Hermitian3`. -/
def restrictMap (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) : Hermitian3 →ₗ[ℝ] Hermitian3 :=
  albertCoordInv ∘ₗ (g.toLinearEquiv.toLinearMap.restrictScalars ℝ) ∘ₗ albertCoord

lemma albertCoord_restrictMap (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3)
    (hτ : ∀ x, g (tauMap x) = tauMap (g x)) (y : Hermitian3) :
    albertCoord (restrictMap g y) = g (albertCoord y) := by
  simp only [restrictMap, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  exact albertCoord_albertCoordInv (map_mem_Jset_of_commute g hτ (albertCoord_mem_Jset y))

/-- The restriction of `g` to `J` as a real linear automorphism of `Hermitian3`. -/
def restrictEquiv (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3)
    (hτ : ∀ x, g (tauMap x) = tauMap (g x)) : Hermitian3 ≃ₗ[ℝ] Hermitian3 where
  toLinearMap := restrictMap g
  invFun := restrictMap g.symm
  left_inv y := by
    show restrictMap g.symm (restrictMap g y) = y
    apply albertCoord_injective
    rw [albertCoord_restrictMap g.symm (symm_commute g hτ), albertCoord_restrictMap g hτ,
      LinearIsometryEquiv.symm_apply_apply]
  right_inv y := by
    show restrictMap g (restrictMap g.symm y) = y
    apply albertCoord_injective
    rw [albertCoord_restrictMap g hτ, albertCoord_restrictMap g.symm (symm_commute g hτ),
      LinearIsometryEquiv.apply_symm_apply]

lemma restrictEquiv_apply (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3)
    (hτ : ∀ x, g (tauMap x) = tauMap (g x)) (y : Hermitian3) :
    restrictEquiv g hτ y = restrictMap g y := rfl

/-- **Stabilizer of `e₀`** (`theorem_B_null`), restriction direction. A complex linear isometry `g`
of `ℂ²⁷` that commutes with `τ` and preserves the Jordan product restricts, through
`albertCoord`, to a Jordan automorphism `f` of `Hermitian3`. -/
theorem exists_jordanAut_of_commute (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3)
    (hτ : ∀ x, g (tauMap x) = tauMap (g x)) (hmul : ∀ x y, g (jmul x y) = jmul (g x) (g y)) :
    ∃ f : Hermitian3 ≃ₗ[ℝ] Hermitian3,
      (∀ a b, f (jordanMul a b) = jordanMul (f a) (f b)) ∧
      ∀ y, g (albertCoord y) = albertCoord (f y) := by
  refine ⟨restrictEquiv g hτ, ?_, fun y => ?_⟩
  · intro a b
    apply albertCoord_injective
    rw [restrictEquiv_apply, restrictEquiv_apply, restrictEquiv_apply,
      albertCoord_restrictMap g hτ, ← jmul_albertCoord, hmul, ← albertCoord_restrictMap g hτ a,
      ← albertCoord_restrictMap g hτ b, jmul_albertCoord]
  · rw [restrictEquiv_apply, albertCoord_restrictMap g hτ]

end QuantumLoops.Measure
