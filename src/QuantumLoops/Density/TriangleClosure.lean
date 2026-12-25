/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.Density.TriangleInvertible
public import QuantumLoops.Density.ChartSpan
public import Mathlib.Topology.Algebra.Polynomial

/-! The triangle zero set is the closure of the rescaled special linear loops on the triangle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix InnerProductSpace Topology
open Filter Set Polynomial
open Challenge.EntangledLoops QuantumLoops.Waves QuantumLoops.Cubic QuantumLoops.Geometry
open QuantumLoops.Measure

namespace QuantumLoops.Density

private def polynomialPath (x y z : Space 3 3) (t : ℂ) : Space 3 3 :=
  x + t • y + t ^ 2 • z

private theorem continuous_polynomialPath (x y z : Space 3 3) :
    Continuous (polynomialPath x y z) := by
  unfold polynomialPath
  fun_prop

private theorem polynomialPath_at_zero (x y z : Space 3 3) : polynomialPath x y z 0 = x := by
  simp [polynomialPath]

private theorem affineChart_line (w v : Space 3 3) (t : ℂ) :
    affineChart (w + t • v) = polynomialPath (affineChart w) (v + chartPolar w v) (chartQuadratic v) t := by
  rw [polynomialPath, affineChart, affineChart, chartQuadratic_line]
  module

private theorem smul_polynomialPath (c : ℂ) (x y z : Space 3 3) (t : ℂ) :
    c • polynomialPath x y z t = polynomialPath (c • x) (c • y) (c • z) t := by
  unfold polynomialPath
  module

private theorem map_polynomialPath (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) (x y z : Space 3 3) (t : ℂ) :
    g (polynomialPath x y z t) = polynomialPath (g x) (g y) (g z) t := by
  simp [polynomialPath, map_add, map_smul]

private theorem eventually_eval_ne_zero {P : ℂ[X]} (hP : P ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), P.eval t ≠ 0 := by
  let S : Set ℂ := {t | P.IsRoot t} \ {0}
  have hS : S.Finite := (Polynomial.finite_setOfPred_isRoot hP).subset Set.sdiff_subset
  have h0 : (0 : ℂ) ∈ Sᶜ := by simp [S]
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ Sᶜ := hS.isClosed.isOpen_compl.mem_nhds h0
  have hn : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ Sᶜ := hnhds.filter_mono nhdsWithin_le_nhds
  filter_upwards [hn, self_mem_nhdsWithin] with t ht ht₀
  exact fun hz => ht ⟨hz, ht₀⟩

private def detPolynomial (x y z : Space 3 3) (j : Fin 3) : ℂ[X] :=
  (Matrix.of fun i k =>
    Polynomial.C (block x j i k) + Polynomial.X * Polynomial.C (block y j i k) +
      Polynomial.X ^ 2 * Polynomial.C (block z j i k)).det

private theorem eval_detPolynomial (x y z : Space 3 3) (j : Fin 3) (t : ℂ) :
    (detPolynomial x y z j).eval t = (block (polynomialPath x y z t) j).det := by
  change Polynomial.evalRingHom t (detPolynomial x y z j) = _
  rw [detPolynomial, RingHom.map_det]
  congr 1
  ext i k
  simp [polynomialPath, Core.block_add, Core.block_smul, Matrix.smul_apply, smul_eq_mul,
    RingHom.mapMatrix_apply]
  ring

private def scalarPolynomial (x y z : Space 3 3) : ℂ[X] :=
  Polynomial.C (alpha x 0) + Polynomial.X * Polynomial.C (alpha y 0) +
    Polynomial.X ^ 2 * Polynomial.C (alpha z 0)

private theorem eval_scalarPolynomial (x y z : Space 3 3) (t : ℂ) :
    (scalarPolynomial x y z).eval t = alpha (polynomialPath x y z t) 0 := by
  simp [scalarPolynomial, polynomialPath, alpha_add, alpha_smul]
  ring

private theorem polynomialPath_mem_closure (x y z : Space 3 3) {s : Set (Space 3 3)}
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), polynomialPath x y z t ∈ s) : x ∈ closure s := by
  have hc := (continuous_polynomialPath x y z).continuousWithinAt
    (s := ({0} : Set ℂ)ᶜ) (x := (0 : ℂ))
  change Tendsto (polynomialPath x y z) (𝓝[≠] (0 : ℂ)) (𝓝 (polynomialPath x y z 0)) at hc
  rw [polynomialPath_at_zero] at hc
  exact mem_closure_of_tendsto hc h

private theorem tangent_affine {w v : Space 3 3} (hw : Tangent w) (hv : Tangent v) (t : ℂ) :
    Tangent (w + t • v) := by
  obtain ⟨hα, hU⟩ := (tangent_iff w).1 hw
  obtain ⟨hvα, hvU⟩ := (tangent_iff v).1 hv
  apply (tangent_iff _).2
  exact ⟨fun s => by simp [alpha_add, alpha_smul, hα s, hvα s],
    by simp [U_add, U_smul, hU, hvU]⟩

private theorem affineChart_zero : affineChart 0 = pPhase 0 := by
  have h0 : chartQuadratic 0 = 0 := by simpa using chartQuadratic_smul 0 (0 : Space 3 3)
  simp [affineChart, h0]

private theorem pPhase_det (j : Fin 3) : (block (pPhase 0) j).det ≠ 0 := by
  simp only [block_pPhase, phase_zero_right, Matrix.det_smul, Matrix.det_one, mul_one]
  norm_num

private def firstChartZeros : Set (Space 3 3) := {x | qMap x = 0 ∧ alpha x 0 ≠ 0}

private theorem firstChartZeros_subset_closure : firstChartZeros ⊆ closure scaledTriangleLoops := by
  rintro x ⟨hx, hα⟩
  let c := alpha x 0
  have hc : c ≠ 0 := hα
  obtain ⟨hwα, hwQ⟩ := normalize_chart x hc
  obtain ⟨w, hw, he⟩ := exists_affineChart_of_qMap_eq_zero _ hwα (hwQ.1 hx)
  have hx' : c • affineChart w = x := by rw [he, smul_smul, mul_inv_cancel₀ hc, one_smul]
  let v := (-1 : ℂ) • w
  have hv : Tangent v := by simpa [v, zero_smul] using tangent_affine (w := (0 : Space 3 3)) (by simp [Tangent]) hw (-1)
  let Y := c • (v + chartPolar w v)
  let Z := c • chartQuadratic v
  have hpath (t : ℂ) : polynomialPath x Y Z t = c • affineChart (w + t • v) := by
    rw [affineChart_line, smul_polynomialPath, hx']
  have hDet (j : Fin 3) : detPolynomial x Y Z j ≠ 0 := by
    intro h
    have hEval := eval_detPolynomial x Y Z j 1
    rw [h, Polynomial.eval_zero, hpath, show w + (1 : ℂ) • v = 0 by simp [v],
      affineChart_zero, Core.block_smul, Matrix.det_smul] at hEval
    exact (mul_ne_zero (pow_ne_zero _ hc) (pPhase_det j)) hEval.symm
  apply polynomialPath_mem_closure x Y Z
  have hNear j := eventually_eval_ne_zero (hDet j)
  filter_upwards [hNear 0, hNear 1, hNear 2] with t ht0 ht1 ht2
  apply scaledTriangleLoops_of_zero_of_invertible
  · rw [hpath, Triangle.qMap_smul, affineChart_qMap_eq_zero _ (tangent_affine hw hv t), smul_zero]
  · intro j
    fin_cases j
    · change (block (polynomialPath x Y Z t) 0).det ≠ 0
      rwa [eval_detPolynomial] at ht0
    · change (block (polynomialPath x Y Z t) 1).det ≠ 0
      rwa [eval_detPolynomial] at ht1
    · change (block (polynomialPath x Y Z t) 2).det ≠ 0
      rwa [eval_detPolynomial] at ht2

private theorem exists_map_chart_nonzero_alpha (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3) :
    ∃ w, Tangent w ∧ alpha (g (affineChart w)) 0 ≠ 0 := by
  by_contra! h
  let L : Space 3 3 →ₗ[ℂ] ℂ := {
    toFun := fun x => alpha (g x) 0
    map_add' := fun x y => by simp [map_add, alpha_add]
    map_smul' := fun c x => by simp [map_smul, alpha_smul, smul_eq_mul] }
  have hle : Submodule.span ℂ {x | ∃ w, Tangent w ∧ affineChart w = x} ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro x ⟨w, hw, rfl⟩
    exact h w hw
  rw [span_affineChart_eq_top] at hle
  have hp : g.symm (pPhase 0) ∈ L.ker := hle (Submodule.mem_top : g.symm (pPhase 0) ∈ ⊤)
  change alpha (g (g.symm (pPhase 0))) 0 = 0 at hp
  rw [g.apply_symm_apply, alpha_chartBase] at hp
  exact one_ne_zero hp

private theorem pPhase_coherent : IsCoherent (pPhase 0) := by
  obtain ⟨g, hg⟩ := pPhase_closed 0
  rw [hg]
  exact (Triangle.isCoherent_iff _).2
    ⟨Core.norm_refState (by decide) (by decide) _, Triangle.qMap_refState _⟩

private theorem exists_scaled_map_pPhase {x : Space 3 3} (hx : qMap x = 0) (hx₀ : x ≠ 0) :
    ∃ (c : ℂ) (_ : c ≠ 0) (g : Space 3 3 ≃ₗᵢ[ℂ] Space 3 3), g ∈ compactE6 ∧ x = c • g (pPhase 0) := by
  let r : ℂ := (‖x‖ : ℝ)
  have hr : r ≠ 0 := by
    dsimp [r]
    exact_mod_cast norm_ne_zero_iff.mpr hx₀
  let u := r⁻¹ • x
  have hu : IsCoherent u := by
    apply (Triangle.isCoherent_iff _).2
    constructor
    · rw [show u = r⁻¹ • x by rfl, norm_smul, norm_inv]
      have h : ‖r‖ = ‖x‖ := by simp [r, Complex.norm_real]
      rw [h, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
    · rw [show u = r⁻¹ • x by rfl, Triangle.qMap_smul, hx, smul_zero]
  obtain ⟨ζ, hζ, g, hg, hgu⟩ := (Null.isCoherent_iff_orbit_E11 _).1 hu
  obtain ⟨η, hη, k, hk, hkp⟩ := (Null.isCoherent_iff_orbit_E11 _).1 pPhase_coherent
  have hη₀ : η ≠ 0 := by rintro rfl; simp at hη
  have hζ₀ : ζ ≠ 0 := by rintro rfl; simp at hζ
  refine ⟨r * ζ * η⁻¹, mul_ne_zero (mul_ne_zero hr hζ₀) (inv_ne_zero hη₀), k.symm.trans g,
    compactE6_trans (compactE6_symm hk) hg, ?_⟩
  have hh : r * ζ * η⁻¹ * η = r * ζ := by
    rw [mul_assoc, inv_mul_cancel₀ hη₀, mul_one]
  rw [hkp, LinearIsometryEquiv.trans_apply, map_smul, k.symm_apply_apply, map_smul, smul_smul,
    hh, ← smul_smul, ← hgu]
  exact (show r • u = x by rw [show u = r⁻¹ • x by rfl, smul_smul, mul_inv_cancel₀ hr, one_smul]).symm

private theorem mem_closure_firstChartZeros {x : Space 3 3} (hx : qMap x = 0) (hx₀ : x ≠ 0) :
    x ∈ closure firstChartZeros := by
  obtain ⟨c, hc, g, hg, hx'⟩ := exists_scaled_map_pPhase hx hx₀
  obtain ⟨w, hw, hα⟩ := exists_map_chart_nonzero_alpha g
  let Y := c • g w
  let Z := c • g (chartQuadratic w)
  have hpath (t : ℂ) : polynomialPath x Y Z t = c • g (affineChart (t • w)) := by
    rw [affineChart, chartQuadratic_smul, hx']
    simp [Y, Z, polynomialPath, map_smul]
    module
  have hP : scalarPolynomial x Y Z ≠ 0 := by
    intro h
    have hEval := eval_scalarPolynomial x Y Z 1
    rw [h, Polynomial.eval_zero, hpath, one_smul, alpha_smul] at hEval
    exact (mul_ne_zero hc hα) hEval.symm
  apply polynomialPath_mem_closure x Y Z
  filter_upwards [eventually_eval_ne_zero hP] with t ht
  refine ⟨?_, ?_⟩
  · rw [hpath, Triangle.qMap_smul]
    have hq : qMap (affineChart (t • w)) = 0 := by
      apply affineChart_qMap_eq_zero
      simpa using tangent_affine (w := (0 : Space 3 3)) (by simp [Tangent]) hw t
    have hqr : rDet (g (affineChart (t • w))) = 0 := by
      have hr := rDet_phase hg (show ‖(1 : ℂ)‖ = 1 by simp) (affineChart (t • w))
      simpa [one_smul, (rDet_eq_zero_iff _).2 hq] using hr
    rw [(rDet_eq_zero_iff _).1 hqr, smul_zero]
  · simpa only [← eval_scalarPolynomial] using ht

private theorem isClosed_qMap_zero : IsClosed {x : Space 3 3 | qMap x = 0} := by
  have he : {x : Space 3 3 | qMap x = 0} =
      ⋂ j : Idx 3 3, {x : Space 3 3 | qMap x j = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h j => by rw [h]; rfl, fun h => by ext j; exact h j⟩
  rw [he]
  apply isClosed_iInter
  intro j
  have hc (k : Idx 3 3) : Continuous (fun x : Space 3 3 => x k) := PiLp.continuous_apply 2 _ k
  apply isClosed_eq _ continuous_const
  simp only [Triangle.qMap_apply_eq_sum]
  exact continuous_finsetSum _ fun t _ => ((continuous_const.mul (hc _)).mul (hc _))

/-- The zero set of the triangle's test is the ordinary closure of the scalar multiples of special
    linear loops (prop:A3:closure, triangle). -/
theorem triangle_zero_set_eq_closure :
    {x : Space 3 3 | rDet x = 0} = closure scaledTriangleLoops := by
  have hzero : {x : Space 3 3 | rDet x = 0} = {x : Space 3 3 | qMap x = 0} := by
    ext x
    exact rDet_eq_zero_iff x
  rw [hzero]
  apply le_antisymm
  · intro x hx
    by_cases hx₀ : x = 0
    · subst hx₀
      apply subset_closure
      exact ⟨0, 1, 1, Matrix.det_one, Matrix.det_one, (zero_smul ℂ _).symm⟩
    · exact closure_minimal firstChartZeros_subset_closure isClosed_closure
        (mem_closure_firstChartZeros hx hx₀)
  · exact closure_minimal (fun _ hx => scaledTriangleLoops_zero hx) isClosed_qMap_zero

theorem isOpen_triangle_blocks_invertible :
    IsOpen {x : Space 3 3 | ∀ j : Fin 3, (block x j).det ≠ 0} := by
  have he : {x : Space 3 3 | ∀ j : Fin 3, (block x j).det ≠ 0} =
      ⋂ j : Fin 3, {x : Space 3 3 | (block x j).det ≠ 0} := by
    ext x
    simp
  rw [he]
  apply isOpen_iInter_of_finite
  intro j
  have hc : Continuous (fun x : Space 3 3 => block x j) := by
    apply continuous_matrix
    intro i k
    exact PiLp.continuous_apply 2 _ (j, i, k)
  exact isOpen_ne_fun hc.matrix_det continuous_const

/-- The invertible part, which is relatively open, is already dense in the triangle zero set. -/
theorem triangle_zero_set_eq_closure_invertible :
    {x : Space 3 3 | rDet x = 0} =
      closure {x : Space 3 3 | qMap x = 0 ∧ ∀ j : Fin 3, (block x j).det ≠ 0} := by
  let S : Set (Space 3 3) := {x | qMap x = 0 ∧ ∀ j : Fin 3, (block x j).det ≠ 0}
  change _ = closure S
  have hp : qMap (pPhase 0) = 0 := ((Triangle.isCoherent_iff _).1 pPhase_coherent).2
  have h0 : (0 : Space 3 3) ∈ closure S := by
    have hc : Continuous (fun t : ℂ => t • pPhase 0) := continuous_id.smul continuous_const
    have ht := hc.continuousWithinAt (s := ({0} : Set ℂ)ᶜ) (x := (0 : ℂ))
    change Tendsto _ (𝓝[≠] (0 : ℂ)) (𝓝 ((0 : ℂ) • pPhase 0)) at ht
    rw [zero_smul] at ht
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := ({0} : Set ℂ)ᶜ)] with t ht₀
    refine ⟨by rw [Triangle.qMap_smul, hp, smul_zero], fun j => ?_⟩
    rw [Core.block_smul, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ht₀) (pPhase_det j)
  rw [triangle_zero_set_eq_closure]
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    rintro x ⟨c, X, Y, hX, hY, rfl⟩
    by_cases hc : c = 0
    · simpa [hc] using h0
    · apply subset_closure
      have hXYZ := triangle_closed_iff.2 ⟨hX, hY, rfl⟩
      refine ⟨scaledTriangleLoops_zero ⟨c, X, Y, hX, hY, rfl⟩, fun j => ?_⟩
      rw [Core.block_smul, Matrix.det_smul]
      apply mul_ne_zero (pow_ne_zero _ hc)
      fin_cases j <;> simp [hX, hY, hXYZ.2.2.1]
  · exact closure_mono (fun _ hx => scaledTriangleLoops_of_zero_of_invertible hx.1 hx.2)

end QuantumLoops.Density
