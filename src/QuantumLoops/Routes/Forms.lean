/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Count.Two
public import QuantumLoops.Loops.Correspondence
public import QuantumLoops.Square.Space
public import QuantumLoops.Triangle.Space

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

open Challenge.EntangledLoops QuantumLoops.Core QuantumLoops.Tools

namespace QuantumLoops.Routes

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
private abbrev SU (d : ℕ) := Matrix.specialUnitaryGroup (Fin d) ℂ

open Triangle.FormSpace (pairT tpow_two_eq_pairT)

private def rawBilinear {m d : ℕ} (v : Copies m d 2) :
    Space m d →ₗ[ℂ] Space m d →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => ⟪v, pairT x y⟫_ℂ)
    (fun x x' y => by
      rw [← inner_add_right]; congr 1; ext ι; simp [pairT, add_mul])
    (fun c x y => by
      rw [smul_eq_mul, ← inner_smul_right]; congr 1; ext ι; simp [pairT, mul_assoc])
    (fun x y y' => by
      rw [← inner_add_right]; congr 1; ext ι; simp [pairT, mul_add])
    (fun c x y => by
      rw [smul_eq_mul, ← inner_smul_right]; congr 1; ext ι; simp [pairT]; ring)

private def formBilinear {m d : ℕ} (v : Copies m d 2) :
    Space m d →ₗ[ℂ] Space m d →ₗ[ℂ] ℂ :=
  (1 / 2 : ℂ) • (rawBilinear v + (rawBilinear v).flip)

private theorem formBilinear_symm {m d : ℕ} (v : Copies m d 2) (x y : Space m d) :
    formBilinear v x y = formBilinear v y x := by
  simp only [formBilinear, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply]
  rw [add_comm]

private theorem formBilinear_diag {m d : ℕ} (v : Copies m d 2) (x : Space m d) :
    formBilinear v x x = ⟪v, tpow 2 x⟫_ℂ := by
  rw [tpow_two_eq_pairT]
  simp only [formBilinear, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply,
    rawBilinear, LinearMap.mk₂_apply, smul_eq_mul]
  ring

private def insertBlock {m d : ℕ} (l : Fin m) : Mat d →ₗ[ℂ] Space m d where
  toFun A := ofBlocks fun j => if j = l then A else 0
  map_add' A B := by
    apply ext_block
    intro j
    by_cases h : j = l <;> simp [h]
  map_smul' c A := by
    apply ext_block
    intro j
    by_cases h : j = l <;> simp [h]

private theorem sum_insertBlock {m d : ℕ} (x : Space m d) :
    (∑ l, insertBlock l (block x l)) = x := by
  ext ⟨l, i, j⟩
  rw [WithLp.ofLp_sum]
  simp only [insertBlock, LinearMap.coe_mk, AddHom.coe_mk, ofBlocks_apply, Finset.sum_apply]
  change (∑ b, (if l = b then block x b else 0) i j) = x (l, i, j)
  rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb.symm])
    (fun h => (h (Finset.mem_univ l)).elim)]
  simp only [ite_true]
  rfl

private def blockBilinear {m d : ℕ} (v : Copies m d 2) (l j : Fin m) :
    Mat d →ₗ[ℂ] Mat d →ₗ[ℂ] ℂ :=
  (formBilinear v).compl₁₂ (insertBlock l) (insertBlock j)

private theorem linear_eq_zero_of_Su {d : ℕ} (L : Mat d →ₗ[ℂ] ℂ)
    (h : ∀ A : SU d, L A = 0) (A : Mat d) : L A = 0 := by
  have hL (M : Mat d) : L M = ∑ i, ∑ j, L (Matrix.single i j 1) * M i j := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  have hc := Count.eq_zero_of_sum_mul_specialUnitary
    (c := fun i j => L (Matrix.single i j 1)) (fun U hU => by rw [← hL]; exact h ⟨U, hU⟩)
  rw [hL]
  simp [show ∀ i j, L (Matrix.single i j 1) = 0 from fun i j => congrFun (congrFun hc i) j]

private def phaseSu {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : z ^ d = 1) (A : SU d) : SU d :=
  ⟨z • (A : Mat d), by
    have hn : ‖z‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne').mp (by rw [← norm_pow, hz, norm_one])
    have hs : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
      norm_num
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [star_smul, smul_mul_smul_comm, hs, one_smul]
      exact Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp A.2).1
    · rw [Matrix.det_smul, Fintype.card_fin, hz, one_mul]
      exact (Matrix.mem_specialUnitaryGroup_iff.mp A.2).2⟩

private def unpack {m d : ℕ} (U : Fin m → SU d) : Space m d :=
  ofBlocks fun l => (U l : Mat d)

private theorem unpack_update_phase {m d : ℕ} {z : ℂ} (hd : 0 < d) (hz : z ^ d = 1)
    (U : Fin m → SU d) (l : Fin m) :
    unpack (Function.update U l (phaseSu hd hz (U l))) =
      unpack U + (z - 1) • insertBlock l (U l : Mat d) := by
  apply ext_block
  intro j
  by_cases h : j = l
  · subst j
    simp [unpack, phaseSu, insertBlock, sub_smul]
  · simp [unpack, insertBlock, h]

private theorem cross_eq_zero {m d : ℕ} {v : Copies m d 2} (hd : 2 ≤ d)
    (h : ∀ U : Fin m → SU d, formBilinear v (unpack U) (unpack U) = 0)
    {l j : Fin m} (hlj : l ≠ j) (A B : Mat d) :
    blockBilinear v l j A B = 0 := by
  change ((blockBilinear v l j).flip B) A = 0
  apply linear_eq_zero_of_Su ((blockBilinear v l j).flip B) _ A
  intro X
  change blockBilinear v l j (X : Mat d) B = 0
  apply linear_eq_zero_of_Su (blockBilinear v l j (X : Mat d)) _ B
  intro Y
  have hd0 : 0 < d := by omega
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z d :=
    ⟨_, Complex.isPrimitiveRoot_exp _ hd0.ne'⟩
  have hz1 : z ≠ 1 := fun he => by
    have := hz.dvd_of_pow_eq_one 1 (by simp [he])
    exact (by omega : ¬ d ≤ 1) (Nat.le_of_dvd Nat.one_pos this)
  let U : Fin m → SU d := Function.update (Function.update 1 j Y) l X
  let V : Fin m → SU d := Function.update U l (phaseSu hd0 hz.pow_eq_one (U l))
  let W : Fin m → SU d := Function.update U j (phaseSu hd0 hz.pow_eq_one (U j))
  let T : Fin m → SU d := Function.update V j (phaseSu hd0 hz.pow_eq_one (V j))
  have hu : U l = X := by simp [U]
  have hu' : U j = Y := by simp [U, Function.update_of_ne hlj.symm]
  have hv : V j = Y := by simp [V, Function.update_of_ne hlj.symm, hu']
  have eV : unpack V = unpack U + (z - 1) • insertBlock l (X : Mat d) := by
    change unpack (Function.update U l _) = _
    rw [unpack_update_phase, hu]
  have eW : unpack W = unpack U + (z - 1) • insertBlock j (Y : Mat d) := by
    change unpack (Function.update U j _) = _
    rw [unpack_update_phase, hu']
  have eT : unpack T = unpack V + (z - 1) • insertBlock j (Y : Mat d) := by
    change unpack (Function.update V j _) = _
    rw [unpack_update_phase, hv]
  have hV := h V
  have hW := h W
  have hT := h T
  rw [eT, eV] at hT
  rw [eV] at hV
  rw [eW] at hW
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hT hV hW
  have he : 2 * (z - 1) ^ 2 * blockBilinear v l j (X : Mat d) (Y : Mat d) = 0 := by
    change 2 * (z - 1) ^ 2 * formBilinear v (insertBlock l (X : Mat d))
      (insertBlock j (Y : Mat d)) = 0
    rw [formBilinear_symm v (insertBlock j (Y : Mat d)) (insertBlock l (X : Mat d))] at hT
    linear_combination hT - hV - hW + h U
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr hz1)))

private theorem form_eq_sum_blocks {m d : ℕ} {v : Copies m d 2} (hd : 2 ≤ d)
    (h : ∀ U : Fin m → SU d, formBilinear v (unpack U) (unpack U) = 0) (x : Space m d) :
    ⟪v, tpow 2 x⟫_ℂ = ∑ l, blockBilinear v l l (block x l) (block x l) := by
  have htotal : formBilinear v x x =
      ∑ l, ∑ j, blockBilinear v l j (block x l) (block x j) := by
    let y (l : Fin m) := insertBlock l (block x l)
    have hpair (l j : Fin m) :
        formBilinear v (y l) (y j) = blockBilinear v l j (block x l) (block x j) := rfl
    calc
      formBilinear v x x = formBilinear v (∑ l, y l) (∑ j, y j) := by
        rw [show (∑ l, y l) = x from sum_insertBlock x]
      _ = _ := by
        simp only [map_sum, LinearMap.sum_apply, hpair]
        rw [Finset.sum_comm]
  rw [← formBilinear_diag, htotal]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact Finset.sum_eq_single l (fun j _ hj => cross_eq_zero hd h hj.symm _ _)
    (fun h => (h (Finset.mem_univ l)).elim)

private def diagonalPoly {d : ℕ} (q : Mat d →ₗ[ℂ] Mat d →ₗ[ℂ] ℂ) :
    MvPolynomial (Fin d × Fin d) ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, MvPolynomial.C (q (Matrix.single k l 1) (Matrix.single i j 1)) *
    (MvPolynomial.X (i, j) * MvPolynomial.X (k, l))

private theorem diagonalPoly_homogeneous {d : ℕ} (q : Mat d →ₗ[ℂ] Mat d →ₗ[ℂ] ℂ) :
    (diagonalPoly q).IsHomogeneous 2 := by
  unfold diagonalPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ => ?_
  exact ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).C_mul _

private theorem eval_diagonalPoly {d : ℕ} (q : Mat d →ₗ[ℂ] Mat d →ₗ[ℂ] ℂ) (A : Mat d) :
    MvPolynomial.eval (fun p => A p.1 p.2) (diagonalPoly q) = q A A := by
  have hA : A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : ℂ) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A
  conv_rhs => rw [hA]
  simp only [diagonalPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem diag_eq_zero {d : ℕ} (q : Mat d →ₗ[ℂ] Mat d →ₗ[ℂ] ℂ)
    (h : ∀ A : SU d, q A A = 0) (A : Mat d) : q A A = 0 := by
  have e := Extend.homogeneous_eq_zero_of_su (diagonalPoly q) (diagonalPoly_homogeneous q)
    (fun U hu => by rw [eval_diagonalPoly]; exact h ⟨U, hu⟩)
  rw [← eval_diagonalPoly, e, map_zero]

private theorem diag_eq_det (q : Mat 2 →ₗ[ℂ] Mat 2 →ₗ[ℂ] ℂ) (c : ℂ)
    (h : ∀ A : SU 2, q A A = c) (A : Mat 2) : q A A = c * A.det := by
  let P : MvPolynomial (Fin 2 × Fin 2) ℂ :=
    MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
    MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)
  have hP : P.IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub
      ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))
  have heval (M : Mat 2) : MvPolynomial.eval (fun p => M p.1 p.2) P = M.det := by
    simp [P, Matrix.det_fin_two]
  have hzero := Extend.homogeneous_eq_zero_of_su (diagonalPoly q - MvPolynomial.C c * P)
    ((diagonalPoly_homogeneous q).sub (hP.C_mul c)) (fun M hM => by
      rw [map_sub, map_mul, MvPolynomial.eval_C, eval_diagonalPoly, heval,
        (Matrix.mem_specialUnitaryGroup_iff.mp hM).2, mul_one]
      exact sub_eq_zero.mpr (h ⟨M, hM⟩))
  have e := congrArg (MvPolynomial.eval (fun p : Fin 2 × Fin 2 => A p.1 p.2)) hzero
  rw [map_sub, map_mul, MvPolynomial.eval_C, eval_diagonalPoly, heval, map_zero] at e
  exact sub_eq_zero.mp e

private theorem diag_constant_eq_zero {d : ℕ} (hd : 2 < d)
    (q : Mat d →ₗ[ℂ] Mat d →ₗ[ℂ] ℂ) (c : ℂ) (h : ∀ A : SU d, q A A = c) : c = 0 := by
  have hd0 : 0 < d := by omega
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z d :=
    ⟨_, Complex.isPrimitiveRoot_exp _ hd0.ne'⟩
  have hz2 : z ^ 2 ≠ 1 := fun he => by
    exact (not_le.mpr hd) (Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) (hz.dvd_of_pow_eq_one 2 he))
  have e := h (phaseSu hd0 hz.pow_eq_one (1 : SU d))
  change q (z • ((1 : SU d) : Mat d)) (z • ((1 : SU d) : Mat d)) = c at e
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h 1] at e
  have he : (z ^ 2 - 1) * c = 0 := by linear_combination e
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hz2)

/-- The linear forms, and below the quadratic forms on the two loops of Theorem A, in
`thm:forms`. -/
theorem linearForms {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) :
    unambSpace m d 1 = ⊥ :=
  Count.unambSpace_one_eq_bot hm hd

theorem triangleForms :
    unambSpace 3 3 2 = formSpan qEntries :=
  Triangle.space_eq

theorem squareForms :
    unambSpace 4 2 2 = formSpan forms11 :=
  Square.unambSpace_four_two_two_eq

/-- Away from the two loops of Theorem A, quadratic vanishing forms are exactly the
zero-sum combinations of the link determinants in dimension two. -/
theorem nonexceptionalForms {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hmd : ¬ ((m = 3 ∧ d = 3) ∨ (m = 4 ∧ d = 2))) {v : Copies m d 2}
    (hv : v ∈ symSub m d 2) :
    (∀ g : Frames m d, ⟪v, tpow 2 (refState g)⟫_ℂ = 0) ↔
      ∃ c : Fin m → ℂ, (d ≠ 2 → c = 0) ∧ (∑ l, c l = 0) ∧
        ∀ x : Space m d, ⟪v, tpow 2 x⟫_ℂ = ∑ l, c l * (block x l).det := by
  constructor
  · intro href
    have hs : ((Real.sqrt (m * d) : ℂ)⁻¹) ≠ 0 := by
      apply inv_ne_zero
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hSU (U : Fin m → SU d) : formBilinear v (unpack U) (unpack U) = 0 := by
      have e := Count.inner_tpow_loopState_eq_zero hm hd hmd ((mem_unambSpace_iff v).mpr ⟨hv, href⟩) U
      change ⟪v, tpow 2 (((Real.sqrt (m * d) : ℂ)⁻¹) • unpack U)⟫_ℂ = 0 at e
      rw [tpow_smul, inner_smul_right] at e
      rw [formBilinear_diag]
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hs)
    let q (l : Fin m) := blockBilinear v l l
    have hsum (U : Fin m → SU d) : ∑ l, q l (U l : Mat d) (U l : Mat d) = 0 := by
      simpa [q, unpack] using (form_eq_sum_blocks hd hSU (unpack U)).symm.trans
        ((formBilinear_diag v (unpack U)).symm.trans (hSU U))
    let c (l : Fin m) := q l ((1 : SU d) : Mat d) ((1 : SU d) : Mat d)
    have hc0 : ∑ l, c l = 0 := hsum 1
    have hc (l : Fin m) (A : SU d) : q l A A = c l := by
      let U := Function.update (1 : Fin m → SU d) l A
      have e : ∑ j, (q j (U j : Mat d) (U j : Mat d) - c j) = 0 := by
        rw [Finset.sum_sub_distrib, hsum U, hc0, sub_self]
      rw [Finset.sum_eq_single l (fun j _ hj => by simp [U, c, hj])
        (fun h => (h (Finset.mem_univ l)).elim)] at e
      exact sub_eq_zero.mp (by simpa [U] using e)
    refine ⟨c, ?_, hc0, fun x => ?_⟩
    · intro hd2
      exact funext fun l => diag_constant_eq_zero (by omega) (q l) (c l) (hc l)
    · rw [form_eq_sum_blocks hd hSU]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hd2 : d = 2
      · subst d
        exact diag_eq_det (q l) (c l) (hc l) (block x l)
      · have hcl : c l = 0 := diag_constant_eq_zero (by omega) (q l) (c l) (hc l)
        rw [hcl, zero_mul]
        exact diag_eq_zero (q l) (fun A => (hc l A).trans hcl) (block x l)
  · rintro ⟨c, -, hc, h⟩ g
    rw [h]
    have hdet (l : Fin m) : (link g l).det = 1 :=
      (Matrix.mem_specialUnitaryGroup_iff.mp (link_mem_specialUnitaryGroup g l)).2
    simp only [refState, block_smul, block_ofBlocks, Matrix.det_smul, Fintype.card_fin, hdet,
      mul_one]
    rw [← Finset.sum_mul, hc, zero_mul]

end QuantumLoops.Routes
