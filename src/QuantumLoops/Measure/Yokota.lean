/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Measure.AlbertStabilizer

/-!
# The complex extension of the Albert coordinates (the real Albert coordinate map)

The complex linear extension of the isometry
`J ≅ H₃(𝕆)` carries `τ` to complex conjugation, the Hermitian product of `ℂ²⁷` to that of the
complexified Albert algebra, and compact `E₆` to the group Yokota denotes `E₆`.

The complexified Albert algebra `H₃(𝕆)^ℂ = H₃(𝕆) ⊕ i H₃(𝕆)` is written as pairs `(a, b)`
for `a + i b` (`AlbertC`), with the complex structure `i (a, b) = (−b, a)`, the conjugation
`(a, b) ↦ (a, −b)`, the complex linear trace and Jordan product, the Hermitian product
`⟨z, w⟩ = Tr(z̄ ∘ w)` and the complex determinant given by Newton's identity
`det z = (Tr(z)³ − 3 Tr(z) Tr(z∘z) + 2 Tr(z∘(z∘z)))/6`, which restricts to Freudenthal's
determinant `albertDet` on `H₃(𝕆)` (`complexAlbertDet_real`). The complex linear extension of
`albertCoord` is `albertCoordC (a, b) = albertCoord a + i albertCoord b`.

Yokota (*Exceptional Lie groups*, 2009, §3.1) defines his compact `E₆` as the group of complex
linear isomorphisms `α` of `H₃(𝕆)^ℂ` with `det αX = det X` and `⟨αX, αY⟩ = ⟨X, Y⟩`, his
Hermitian product being `(τX, Y)` with `(·,·)` the complex bilinear trace form. `IsYokotaE6`
states exactly that condition for the pairs model. That his determinant and Hermitian product
coincide with the ones above (his `det X = (X × X, X)/3` against Newton's identity) is part of the
standard theory of the cubic norm (Springer–Veldkamp 2000, §5.1; Yokota 2009, §2.2 and §3.1) and is
not formalized here: the name "Yokota's `E₆`" is a naming convention for the group `IsYokotaE6`
defines. Theorem 3.1.1 of Yokota, that this group is a compact connected simple Lie group of type
`E₆`, is cited in the paper and not formalized.

## Main results

* `albertCoordC_bijective`, `albertCoordC_add`, `albertCoordC_real_smul`, `albertCoordC_I`: the
  complex linear extension is a complex linear bijection `H₃(𝕆)^ℂ → ℂ²⁷`.
* `tauMap_albertCoordC`: it carries the conjugation of `H₃(𝕆)^ℂ` to `τ`.
* `inner_albertCoordC`: it carries the Hermitian product of `H₃(𝕆)^ℂ` to that of `ℂ²⁷`.
* `jmul_albertCoordC`, `Ncubic_albertCoordC`: it carries the complex Jordan product to `∘` and the
  complex determinant to `N`.
* `compactE6_iff_yokotaE6`, `yokotaE6_extends`: conjugation by it is a bijection of compact `E₆`
  onto the group `IsYokotaE6`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate Matrix

namespace QuantumLoops.Measure

open Challenge.EntangledLoops

/-! ## The complexified Albert algebra -/

/-- The complexified Albert algebra `H₃(𝕆)^ℂ`, with `(a, b)` standing for `a + i b`. -/
abbrev AlbertC := Hermitian3 × Hermitian3

/-- Multiplication by `i`: `i (a + i b) = −b + i a`. -/
def complexAlbertI (z : AlbertC) : AlbertC := (-z.2, z.1)

/-- The complex conjugation `a + i b ↦ a − i b`. -/
def complexAlbertConj (z : AlbertC) : AlbertC := (z.1, -z.2)

/-- The complex linear trace `Tr(a + i b) = Tr a + i Tr b`. -/
def complexAlbertTrace (z : AlbertC) : ℂ := (jordanTrace z.1 : ℂ) + Complex.I * jordanTrace z.2

/-- The complex bilinear Jordan product
`(a + i b) ∘ (c + i d) = (a ∘ c − b ∘ d) + i (a ∘ d + b ∘ c)`. -/
def complexAlbertMul (z w : AlbertC) : AlbertC :=
  (jordanMul z.1 w.1 - jordanMul z.2 w.2, jordanMul z.1 w.2 + jordanMul z.2 w.1)

/-- The Hermitian product `⟨z, w⟩ = Tr(z̄ ∘ w)` of the complexified Albert algebra. -/
def complexAlbertInner (z w : AlbertC) : ℂ :=
  complexAlbertTrace (complexAlbertMul (complexAlbertConj z) w)

/-- The complex determinant (cubic norm) of `H₃(𝕆)^ℂ`, by Newton's identity
`det z = (Tr(z)³ − 3 Tr(z) Tr(z ∘ z) + 2 Tr(z ∘ (z ∘ z)))/6`. -/
def complexAlbertDet (z : AlbertC) : ℂ :=
  (complexAlbertTrace z ^ 3 - 3 * complexAlbertTrace z * complexAlbertTrace (complexAlbertMul z z) +
    2 * complexAlbertTrace (complexAlbertMul z (complexAlbertMul z z))) / 6

/-- The complex linear extension `a + i b ↦ albertCoord a + i albertCoord b` of the octonionic
coordinates. -/
def albertCoordC (z : AlbertC) : Space 3 3 := albertCoord z.1 + Complex.I • albertCoord z.2

/-- Yokota's condition defining compact `E₆` (Yokota 2009, §3.1) on a map `G` of the
complexified Albert algebra: `G` is a complex linear bijection preserving the determinant and the
Hermitian product. -/
def IsYokotaE6 (G : AlbertC → AlbertC) : Prop :=
  (∀ z w, G (z + w) = G z + G w) ∧ (∀ (r : ℝ) z, G (r • z) = r • G z) ∧
    (∀ z, G (complexAlbertI z) = complexAlbertI (G z)) ∧ Function.Bijective G ∧
    (∀ z w, complexAlbertInner (G z) (G w) = complexAlbertInner z w) ∧
    ∀ z, complexAlbertDet (G z) = complexAlbertDet z

/-- The identity satisfies Yokota's condition (the condition is not vacuous). -/
theorem isYokotaE6_id : IsYokotaE6 id :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, Function.bijective_id, fun _ _ => rfl, fun _ => rfl⟩

/-! ## The complex linear extension -/

/-- `albertCoordC` extends `albertCoord`. -/
theorem albertCoordC_real (a : Hermitian3) : albertCoordC (a, 0) = albertCoord a := by
  simp [albertCoordC]

/-- `albertCoordC` is additive. -/
theorem albertCoordC_add (z w : AlbertC) : albertCoordC (z + w) = albertCoordC z + albertCoordC w := by
  simp only [albertCoordC, Prod.fst_add, Prod.snd_add, map_add, smul_add]
  abel

/-- `albertCoordC` is real linear. -/
theorem albertCoordC_real_smul (r : ℝ) (z : AlbertC) : albertCoordC (r • z) = (r : ℂ) • albertCoordC z := by
  simp only [albertCoordC, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, Complex.coe_smul]
  rw [smul_comm r Complex.I]

/-- `albertCoordC` commutes with multiplication by `i`: it is complex linear. -/
theorem albertCoordC_I (z : AlbertC) : albertCoordC (complexAlbertI z) = Complex.I • albertCoordC z := by
  simp only [albertCoordC, complexAlbertI, map_neg, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

/-- `albertCoordC` is a bijection of `H₃(𝕆)^ℂ` onto `ℂ²⁷`. -/
theorem albertCoordC_bijective : Function.Bijective albertCoordC := by
  refine ⟨fun z w h => ?_, fun x => ?_⟩
  · -- uniqueness of the decomposition `x = a + i b` with `a, b ∈ J`
    obtain ⟨p, -, hp⟩ := exists_unique_re_im (albertCoordC z)
    have h1 := hp (albertCoord z.1, albertCoord z.2)
      ⟨albertCoord_mem_Jset _, albertCoord_mem_Jset _, rfl⟩
    have h2 := hp (albertCoord w.1, albertCoord w.2)
      ⟨albertCoord_mem_Jset _, albertCoord_mem_Jset _, h⟩
    rw [← h2] at h1
    exact Prod.ext (albertCoord_injective (congrArg Prod.fst h1))
      (albertCoord_injective (congrArg Prod.snd h1))
  · have ha : jRe x ∈ Set.range albertCoord := by rw [range_albertCoord]; exact jRe_mem x
    have hb : jIm x ∈ Set.range albertCoord := by rw [range_albertCoord]; exact jIm_mem x
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact ⟨(a, b), by rw [albertCoordC, ha, hb, jRe_add_I_jIm]⟩

/-- **the real Albert coordinate map**: the complex linear extension carries complex conjugation to `τ`. -/
theorem tauMap_albertCoordC (z : AlbertC) : tauMap (albertCoordC z) = albertCoordC (complexAlbertConj z) := by
  rw [albertCoordC, tauMap_re_im (albertCoord_mem_Jset _) (albertCoord_mem_Jset _), albertCoordC,
    complexAlbertConj, map_neg, smul_neg, sub_eq_add_neg]

/-- The complex linear extension carries the complex Jordan product to `∘`. -/
theorem jmul_albertCoordC (z w : AlbertC) :
    jmul (albertCoordC z) (albertCoordC w) = albertCoordC (complexAlbertMul z w) := by
  rw [albertCoordC, albertCoordC, Albert.jmul_re_im, jmul_albertCoord, jmul_albertCoord,
    jmul_albertCoord, jmul_albertCoord, albertCoordC, complexAlbertMul, map_sub, map_add]

/-- The complex linear extension carries the complex trace to `Tr = ⟪𝟏, ·⟫`. -/
theorem inner_one_albertCoordC (z : AlbertC) : ⟪one, albertCoordC z⟫_ℂ = complexAlbertTrace z := by
  rw [albertCoordC, inner_add_right, inner_smul_right, inner_one_albertCoord, inner_one_albertCoord,
    complexAlbertTrace]

/-- **the real Albert coordinate map**: the complex linear extension carries the Hermitian product of the
complexified Albert algebra to that of `ℂ²⁷`. -/
theorem inner_albertCoordC (z w : AlbertC) :
    ⟪albertCoordC z, albertCoordC w⟫_ℂ = complexAlbertInner z w := by
  -- `⟪x, y⟫ = ⟪τ(τx), y⟫ = Tr((τx) ∘ y)`
  conv_lhs => rw [← tauMap_tauMap (albertCoordC z)]
  rw [← inner_one_jmul, tauMap_albertCoordC, jmul_albertCoordC, inner_one_albertCoordC,
    complexAlbertInner]

/-- The complex linear extension carries the complex determinant to `N`. -/
theorem Ncubic_albertCoordC (z : AlbertC) : Ncubic (albertCoordC z) = complexAlbertDet z := by
  -- Newton's identity `6N(x) = Tr(x)³ − 3 Tr(x) Tr(x∘x) + 2 Tr(x∘(x∘x))` on `ℂ²⁷`, transported
  have h := Albert.Ncubic_eq (albertCoordC z)
  rw [← Measure.jmul_self, ← inner_one_jmul, ← inner_one_jmul] at h
  simp only [jmul_albertCoordC, inner_one_albertCoordC] at h
  rw [complexAlbertDet]
  linear_combination h / 6

/-- The complex determinant restricts to Freudenthal's determinant on `H₃(𝕆)`. -/
theorem complexAlbertDet_real (a : Hermitian3) : complexAlbertDet (a, 0) = (albertDet a : ℂ) := by
  rw [← Ncubic_albertCoordC, albertCoordC_real, Ncubic_albertCoord]

/-! ## Compact `E₆` -/

/-- `albertCoordC` as an equivalence of types. -/
def albertCoordCEquiv : AlbertC ≃ Space 3 3 := Equiv.ofBijective albertCoordC albertCoordC_bijective

theorem albertCoordCEquiv_apply (z : AlbertC) : albertCoordCEquiv z = albertCoordC z := rfl

theorem albertCoordC_symm (x : Space 3 3) : albertCoordC (albertCoordCEquiv.symm x) = x :=
  albertCoordCEquiv.apply_symm_apply x

/-- The inverse of `albertCoordC` is additive. -/
theorem albertCoordCEquiv_symm_add (x y : Space 3 3) :
    albertCoordCEquiv.symm (x + y) = albertCoordCEquiv.symm x + albertCoordCEquiv.symm y :=
  albertCoordC_bijective.1 (by rw [albertCoordC_add, albertCoordC_symm, albertCoordC_symm,
    albertCoordC_symm])

/-- The inverse of `albertCoordC` is complex linear: `c (a + i b)` in pairs is
`Re c · z + Im c · i z`. -/
theorem albertCoordCEquiv_symm_smul (c : ℂ) (x : Space 3 3) :
    albertCoordCEquiv.symm (c • x) =
      c.re • albertCoordCEquiv.symm x + c.im • complexAlbertI (albertCoordCEquiv.symm x) :=
  albertCoordC_bijective.1 (by
    rw [albertCoordC_add, albertCoordC_real_smul, albertCoordC_real_smul, albertCoordC_I,
      albertCoordC_symm, albertCoordC_symm, smul_smul, ← add_smul]
    congr 1
    exact (Complex.re_add_im c).symm.trans (by ring))

/-- **the real Albert coordinate map**, compact `E₆` clause, first half: an isometry `g` of `ℂ²⁷` lies in
compact `E₆` exactly when it is conjugate through `albertCoordC` to a map satisfying Yokota's
condition. -/
theorem compactE6_iff_yokotaE6 (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) :
    g ∈ compactE6 ↔ ∃ G : AlbertC → AlbertC, IsYokotaE6 G ∧ ∀ z, g (albertCoordC z) = albertCoordC (G z) := by
  constructor
  · intro hg
    set G : AlbertC → AlbertC := fun z => albertCoordCEquiv.symm (g (albertCoordC z)) with hGdef
    have hG : ∀ z, albertCoordC (G z) = g (albertCoordC z) := fun z => albertCoordC_symm _
    have inj := albertCoordC_bijective.1
    refine ⟨G, ⟨fun z w => inj ?_, fun r z => inj ?_, fun z => inj ?_, ?_, fun z w => ?_,
      fun z => ?_⟩, fun z => (hG z).symm⟩
    · rw [hG, albertCoordC_add, map_add, albertCoordC_add, hG, hG]
    · rw [hG, albertCoordC_real_smul, map_smul, albertCoordC_real_smul, hG]
    · rw [hG, albertCoordC_I, map_smul, albertCoordC_I, hG]
    · exact (albertCoordCEquiv.symm.bijective.comp g.bijective).comp albertCoordC_bijective
    · rw [← inner_albertCoordC, hG, hG, LinearIsometryEquiv.inner_map_map, inner_albertCoordC]
    · rw [← Ncubic_albertCoordC, hG, hg, Ncubic_albertCoordC]
  · rintro ⟨G, hG, hcomm⟩ x
    obtain ⟨z, rfl⟩ := albertCoordC_bijective.2 x
    rw [hcomm, Ncubic_albertCoordC, Ncubic_albertCoordC, hG.2.2.2.2.2]

/-- **the real Albert coordinate map**, compact `E₆` clause, second half: every map satisfying Yokota's condition
is conjugate through `albertCoordC` to a unique element of compact `E₆`. -/
theorem yokotaE6_extends (G : AlbertC → AlbertC) (hG : IsYokotaE6 G) :
    ∃! g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3, g ∈ compactE6 ∧ ∀ z, g (albertCoordC z) = albertCoordC (G z) := by
  obtain ⟨hadd, hsmul, hI, hbij, hinner, hdet⟩ := hG
  -- the conjugate `f = Ψ ∘ G ∘ Ψ⁻¹` as a complex linear map
  let L : Space 3 3 →ₗ[ℂ] Space 3 3 :=
    { toFun := fun x => albertCoordC (G (albertCoordCEquiv.symm x))
      map_add' := fun x y => by
        simp only [albertCoordCEquiv_symm_add, hadd, albertCoordC_add]
      map_smul' := fun c x => by
        simp only [albertCoordCEquiv_symm_smul, hadd, hsmul, hI, albertCoordC_add,
          albertCoordC_real_smul, albertCoordC_I, RingHom.id_apply, smul_smul, ← add_smul]
        congr 1
        exact Complex.re_add_im c }
  have hL : ∀ z, L (albertCoordC z) = albertCoordC (G z) := fun z => by
    change albertCoordC (G (albertCoordCEquiv.symm (albertCoordCEquiv z))) = _
    rw [Equiv.symm_apply_apply]
  have hLbij : Function.Bijective L :=
    (albertCoordC_bijective.comp hbij).comp albertCoordCEquiv.symm.bijective
  have hLinner : ∀ x y, ⟪L x, L y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y
    obtain ⟨z, rfl⟩ := albertCoordC_bijective.2 x
    obtain ⟨w, rfl⟩ := albertCoordC_bijective.2 y
    rw [hL, hL, inner_albertCoordC, inner_albertCoordC, hinner]
  let g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3 := (LinearEquiv.ofBijective L hLbij).isometryOfInner hLinner
  have hg : ∀ x, g x = L x := fun _ => rfl
  refine ⟨g, ⟨fun x => ?_, fun z => by rw [hg, hL]⟩, ?_⟩
  · obtain ⟨z, rfl⟩ := albertCoordC_bijective.2 x
    rw [hg, hL, Ncubic_albertCoordC, Ncubic_albertCoordC, hdet]
  · rintro g' ⟨-, hg'⟩
    ext1 x
    obtain ⟨z, rfl⟩ := albertCoordC_bijective.2 x
    rw [hg', hg, hL]

end QuantumLoops.Measure
