import TwoAxisHelicoid.PaperSpinPuncturedInfinityAtlas

set_option linter.style.haveILetI false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Metric Set Filter Function
open scoped Topology OnePoint ContDiff Manifold

/-- The exterior of the affine curve corresponds to a single punctured
disk, and its compact core is the preimage of an actual closed base disk. -/
theorem spinBranch_punctured_complex_end (S : Finset ℂ) (g : ℕ) (size : S.card=2*g+1) :
    letI := spinAffineComplexAtlas S
    ∃ E : PuncturedComplexEnd (SpinAffineSheet S),
      E.coord∈atlas ℂ (SpinAffineSheet S) ∧
      (∀ q,E.coord q=spinBranchInfinityRead S g q.val) ∧
      (∀ w,E.coord.symm w=spinBranchInfinityInverse S g size w) := by
  letI := spinAffineComplexAtlas S
  obtain ⟨r,c,B,rp,cp,src,tgt,read,inv,ws⟩ := spinBranch_infinity_atlas S g size
  let px := fun q : SpinAffineSheet S=>q.val.1
  have proj := spinAffine_projection_proper S
  have xlim : Tendsto px (cocompact (SpinAffineSheet S)) (cocompact ℂ) :=
    (isProperMap_iff_tendsto_cocompact.mp proj).2
  have core : IsCompact B.chart.sourceᶜ := by
    have eq : B.chart.sourceᶜ=px ⁻¹' closedBall 0 c := by
      ext q
      rw [src]
      exact (not_lt.trans mem_closedBall_zero_iff.symm)
    rw [eq]
    exact proj.isCompact_preimage (isCompact_closedBall _ _)
  have esc : ∀ᶠ q in cocompact (SpinAffineSheet S),q∈B.chart.source := by
    simpa using core.compl_mem_cocompact
  have to0 : Tendsto B.chart (cocompact (SpinAffineSheet S)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have xl := (spinBranch_inv_at_infinity.mono_right nhdsWithin_le_nhds).comp xlim
    have nl := Real.continuous_sqrt.continuousAt.tendsto.comp xl.norm
    rw [norm_zero,Real.sqrt_zero] at nl
    apply nl.congr'
    filter_upwards [esc] with q h
    have rel := congrArg norm (ws q h)
    rw [norm_pow] at rel
    change Real.sqrt ‖(px q)⁻¹‖=‖B.chart q‖
    rw [←rel,Real.sqrt_sq (norm_nonneg _)]
  have from0 : Tendsto B.chart.symm (𝓝[≠] (0:ℂ)) (cocompact (SpinAffineSheet S)) := by
    have power : Tendsto (fun w : ℂ=>w^2) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · have h := (show Tendsto (fun w : ℂ=>w) (𝓝[≠] (0:ℂ)) (𝓝 0) from tendsto_id.mono_right nhdsWithin_le_nhds).pow 2
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with w nw
        exact pow_ne_zero 2 nw
    have far : Tendsto (fun w : ℂ=>(w^2)⁻¹) (𝓝[≠] (0:ℂ)) (cocompact ℂ) := by
      rw [←Metric.cobounded_eq_cocompact]
      exact Filter.tendsto_inv₀_nhdsNE_zero.comp power
    apply Filter.hasBasis_cocompact.tendsto_right_iff.mpr
    intro K comp
    have out := far.eventually (comp.image proj.continuous).compl_mem_cocompact
    filter_upwards [out,self_mem_nhdsWithin] with w away nz
    intro bad
    apply away
    refine ⟨B.chart.symm w,bad,?_⟩
    change (B.chart.symm w).val.1=(w^2)⁻¹
    rw [inv,spinBranchInfinityInverse_val _ _ _ _ nz]
    rfl
  let E : PuncturedComplexEnd (SpinAffineSheet S) :=
    ⟨B.chart,r,rp,tgt,core,to0,from0⟩
  exact ⟨E,⟨B,rfl⟩,read,inv⟩

/-- A compact Riemann surface structure on the actual one-point
compactification of the branched double cover. The holomorphic coordinate
at its added point is explicitly the true parameter used in the divisor
section calculation. -/
theorem spinBranch_compact_riemann_surface (S : Finset ℂ) (g : ℕ) (size : S.card=2*g+1) :
    ∃ E : PuncturedComplexEnd (SpinAffineSheet S),
      (letI := spinAffineComplexAtlas S
       letI := compactifiedEndAtlas E
       IsManifold 𝓘(ℂ) ω (OnePoint (SpinAffineSheet S))) ∧
      E.filledChart (OnePoint.infty : OnePoint (SpinAffineSheet S))=0 ∧
      (∀ w,w≠0 → E.filledChart.symm w=(spinBranchInfinityInverse S g size w : OnePoint (SpinAffineSheet S))) := by
  letI := spinAffineComplexAtlas S
  letI := spinAffineComplexAtlas_isManifold S
  obtain ⟨E,hat,_,inv⟩ := spinBranch_punctured_complex_end S g size
  refine ⟨E,compactifiedEndAtlas_isManifold E (IsManifold.subset_maximalAtlas hat),rfl,?_⟩
  intro w nw
  change E.filledInverse w=_
  simp only [PuncturedComplexEnd.filledInverse,ite_eq_right nw,inv]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBranch_punctured_complex_end
#print axioms TwoAxisHelicoid.Paper.spinBranch_compact_riemann_surface

