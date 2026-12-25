/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuantumLoops.SquareClosure.Perturb

/-! Density of the rescaled special linear loops of the square in the common zero set of the ten
forms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Set QuantumLoops.Square Challenge.EntangledLoops
open scoped Topology

namespace QuantumLoops.SquareClosure

open Square.SqSpace (M2)

def spinorSynthesis (uv : OctC × OctC) : Space 4 2 :=
  ofBlocks ![uv.1.1, uv.2.1, (-Complex.I • uv.1.2).adjugate, Complex.I • uv.2.2]

@[simp] theorem spinorSynthesis_spinor (x : Space 4 2) :
    spinorSynthesis (spinorU x, spinorV x) = x := by
  ext ⟨l, i, j⟩
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [spinorSynthesis, spinorU, spinorV, ofBlocks, block, Matrix.adjugate_fin_two, ← mul_assoc]

@[simp] theorem spinor_spinorSynthesis (u v : OctC) :
    (spinorU (spinorSynthesis (u, v)), spinorV (spinorSynthesis (u, v))) = (u, v) := by
  obtain ⟨x, hx⟩ := spinor_bijective.surjective (u, v)
  rw [← hx]
  simp

@[fun_prop] theorem continuous_block_square (l : Fin 4) :
    Continuous (fun x : Space 4 2 => block x l) :=
  continuous_pi fun i => continuous_pi fun j =>
    PiLp.continuous_apply 2 (fun _ : Idx 4 2 => ℂ) (l, i, j)

@[fun_prop] theorem continuous_spinorSynthesis : Continuous spinorSynthesis := by
  unfold spinorSynthesis ofBlocks
  apply (PiLp.continuous_toLp 2 (fun _ : Idx 4 2 => ℂ)).comp
  apply continuous_pi
  rintro ⟨l, i, j⟩
  fin_cases l <;> fun_prop

theorem isClosed_tenZero : IsClosed tenZero := by
  have hp : Continuous pForm := by unfold pForm; fun_prop
  have hr : Continuous rForm := by unfold rForm; fun_prop
  have h1 : Continuous rho1 := by unfold rho1; fun_prop
  have h2 : Continuous rho2 := by unfold rho2; fun_prop
  exact (isClosed_eq hp continuous_const).inter
    ((isClosed_eq hr continuous_const).inter
      ((isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const)))

theorem tenZero_iff_spinor (x : Space 4 2) :
    x ∈ tenZero ↔ octCNorm (spinorU x) = 0 ∧ octCNorm (spinorV x) = 0 ∧
      octCMul (spinorU x) (spinorV x) = 0 := by
  rw [octCNorm_spinorU, octCNorm_spinorV, octCMul_spinor]
  constructor
  · rintro ⟨hp, hr, h1, h2⟩
    exact ⟨h1, h2, Prod.ext hp (by rw [hr, ← SqSpace.adj2_apply, map_zero, smul_zero]; rfl)⟩
  · rintro ⟨h1, h2, h⟩
    have hr := congrArg Prod.snd h
    change Complex.I • (rForm x).adjugate = 0 at hr
    have hAdj := (smul_eq_zero.mp hr).resolve_left Complex.I_ne_zero
    refine ⟨congrArg Prod.fst h, ?_, h1, h2⟩
    rw [← SqSpace.adjugate_adjugate_two (rForm x), hAdj]
    exact SqSpace.adj2.map_zero

private theorem tenZero_spinorSynthesis (u v : OctC) (hu : octCNorm u = 0)
    (hv : octCNorm v = 0) (hm : octCMul u v = 0) :
    spinorSynthesis (u, v) ∈ tenZero := by
  apply (tenZero_iff_spinor _).mpr
  have h := spinor_spinorSynthesis u v
  have hU : spinorU (spinorSynthesis (u, v)) = u := congrArg Prod.fst h
  have hV : spinorV (spinorSynthesis (u, v)) = v := congrArg Prod.snd h
  rw [hU, hV]
  exact ⟨hu, hv, hm⟩

private theorem good_spinorSynthesis (u v : OctC) (hu : octCNorm u = 0)
    (hv : octCNorm v = 0) (hm : octCMul u v = 0)
    (ha : u.1.det ≠ 0) (hb : v.1.det ≠ 0) :
    spinorSynthesis (u, v) ∈ rescaledLoopSet := by
  have hz := tenZero_spinorSynthesis u v hu hv hm
  apply mem_rescaledLoopSet_of_tenZero_of_det_ne_zero _ hz
  have hA : (block (spinorSynthesis (u, v)) 0).det ≠ 0 := ha
  have hB : (block (spinorSynthesis (u, v)) 1).det ≠ 0 := hb
  have hC := sub_eq_zero.mp hz.2.2.1
  have hD := sub_eq_zero.mp hz.2.2.2
  intro j
  fin_cases j
  · exact hA
  · exact hB
  · exact hC ▸ hA
  · exact hD ▸ hB

private theorem synth_mem_closure_of_curve (f : ℂ → OctC × OctC) (hc : Continuous f)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), spinorSynthesis (f t) ∈ closure rescaledLoopSet) :
    spinorSynthesis (f 0) ∈ closure rescaledLoopSet :=
  isClosed_closure.mem_of_tendsto
    (continuous_spinorSynthesis.comp hc).continuousAt.continuousWithinAt h

private theorem synth_mem_closure_of_det_u (u v : OctC) (hu : octCNorm u = 0)
    (hm : octCMul u v = 0) (hdet : u.1.det ≠ 0) :
    spinorSynthesis (u, v) ∈ closure rescaledLoopSet := by
  have hune : u ≠ 0 := by intro h; exact hdet (by simp [h])
  obtain ⟨w, hw⟩ := exists_octCMul_conjC_of_mul_eq_zero u v hune hm
  let f (t : ℂ) : OctC × OctC := (u, octCMul (conjC u) (w + t • ((1 : M2), 0)))
  have hf (t : ℂ) : (f t).2 = v + t • conjC u := by
    change octCMul (conjC u) (w + t • ((1 : M2), 0)) = v + t • conjC u
    rw [octCMul_add_right, octCMul_smul_right, octCMul_one_right, ← hw]
  have h0 : f 0 = (u, v) := Prod.ext rfl (by simp [hf])
  rw [← h0]
  apply synth_mem_closure_of_curve f (by unfold f; fun_prop)
  have hdet' : (conjC u).1.det ≠ 0 := by simpa [conjC, SqSpace.det_adjugate_two] using hdet
  filter_upwards [eventually_det_add_smul_ne_zero v.1 (conjC u).1 hdet'] with t ht
  apply subset_closure
  apply good_spinorSynthesis
  · exact hu
  · simp [octCNorm_mul, hu]
  · simp [octCMul_conjC_mul, hu]
  · exact hdet
  · change (f t).2.1.det ≠ 0
    rw [hf t]
    exact ht

private theorem synth_mem_closure_of_ne_zero_u (u v : OctC) (hu0 : u ≠ 0)
    (hu : octCNorm u = 0) (hm : octCMul u v = 0) :
    spinorSynthesis (u, v) ∈ closure rescaledLoopSet := by
  obtain ⟨w, hw⟩ := exists_octCMul_conjC_of_mul_eq_zero u v hu0 hm
  obtain ⟨f, hf, hf0, hfn, hfd⟩ := exists_null_curve u hu0 hu
  let g (t : ℂ) : OctC × OctC := (f t, octCMul (conjC (f t)) w)
  have h0 : g 0 = (u, v) := by simp [g, hf0, ← hw]
  rw [← h0]
  apply synth_mem_closure_of_curve g (by unfold g; fun_prop)
  filter_upwards [hfd] with t ht
  exact synth_mem_closure_of_det_u (f t) _ (hfn t) (by simp [octCMul_conjC_mul, hfn]) ht

private theorem synth_mem_closure (u v : OctC) (hu : octCNorm u = 0)
    (hv : octCNorm v = 0) (hm : octCMul u v = 0) :
    spinorSynthesis (u, v) ∈ closure rescaledLoopSet := by
  by_cases hu0 : u = 0
  · subst u
    by_cases hv0 : v = 0
    · subst v
      apply subset_closure
      refine ⟨0, 0, 1, 1, 1, 1, by simp [SqSpace.InLoop], ?_⟩
      simp [spinorSynthesis]
    · let g (t : ℂ) : OctC × OctC := (t • conjC v, v)
      have h0 : g 0 = (0, v) := by simp [g]
      rw [← h0]
      apply synth_mem_closure_of_curve g (by unfold g; fun_prop)
      have hbar : conjC v ≠ 0 := by
        intro h
        have he := congrArg conjC h
        apply hv0
        have hz : conjC (0 : OctC) = 0 := Prod.ext (SqSpace.adj2.map_zero) neg_zero
        rwa [conjC_conjC, hz] at he
      have hmul : octCMul (conjC v) v = 0 := by
        simpa [hv] using octCMul_conjC_left v ((1 : M2), 0)
      filter_upwards [self_mem_nhdsWithin (s := {0}ᶜ) (a := (0 : ℂ))] with t ht
      apply synth_mem_closure_of_ne_zero_u _ _ (smul_ne_zero ht hbar)
      · simp [hv]
      · simp [octCMul_smul_left, hmul]
  · exact synth_mem_closure_of_ne_zero_u u v hu0 hu hm

theorem closure_rescaledLoopSet : closure rescaledLoopSet = tenZero := by
  apply Set.Subset.antisymm (closure_minimal rescaledLoopSet_subset_tenZero isClosed_tenZero)
  intro x hx
  obtain ⟨hu, hv, hm⟩ := (tenZero_iff_spinor x).mp hx
  simpa using synth_mem_closure (spinorU x) (spinorV x) hu hv hm

end QuantumLoops.SquareClosure
