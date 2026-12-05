import TwoAxisHelicoid.PaperEveryOrdinarySequenceOfTheSameOriginalShallowMaterialBarriersHasUniformLocalBoundsForAllRescaledCurvaturesOnItsEntireSignedClosedHalfspaceAwayFromZero
import TwoAxisHelicoid.PaperEveryFirstMergerSuppliesOneOrdinaryIntermediateOriginalSequenceWithCoherentShallowAnalyticBarriersOnAllGrowingProjectionDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Both estimates use the same original surface and ordinary magnifications.
Every compact window of the entire signed halfspace away from the core has
bounded curvature. In the inner unit slab the curvature actually tends to
zero and all original unoriented normals converge to the same line. -/
theorem FirstMergerRawBlowdown.one_ordinary_intermediate_sequence_controls_all_actual_curvature_on_the_entire_signed_halfspace_and_has_vanishing_curvature_and_parallel_normals_in_the_inner_slab
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(j:ℕ→ℕ)(b:ℕ→ℝ)(σ:ℝ)(p:ℕ→s.carrier),Tendsto j atTop atTop ∧ (∀i,0<b i) ∧ (σ=1 ∨ σ= -1) ∧
      Tendsto b atTop (𝓝 0) ∧ Tendsto (fun i=>a (j i)/b i) atTop (𝓝 0) ∧ (∀i,b i • X (p i)=σ • m) ∧
      (∀K:Set E3,IsCompact K→(0:E3)∉K→(∀v∈K,0≤σ*inner ℝ v m)→
        ∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,b i • X q∈K→surfaceCurvatureScale (fun w=>b i • s.position w) q≤B) ∧
      ∀{N:E3→E3},IsGeometricUnitNormalField s.image N→∀K:Set E3,IsCompact K→(0:E3)∉K→
      (∀v∈K,σ*inner ℝ v m∈Icc (0:ℝ) 1)→∀η>0,
      ∀ᶠ i in atTop,∀q:s.carrier,b i • X q∈K→surfaceCurvatureScale s.position q<η*b i ∧
      (‖N (X q)-m‖<η ∨ ‖N (X q)+m‖<η):=by
  intro X
  obtain ⟨j,b,σ,ψ,jlim,bp,sg,bz,ratio,anchor,bar⟩:=D.an_ordinary_intermediate_sequence_has_coherent_shallow_analytic_material_barriers_on_all_disks flat
  refine ⟨j,b,σ,fun i=>ψ i 0,jlim,bp,sg,bz,ratio,anchor,?_,?_⟩
  · intro K ck nk levels
    exact an_ordinary_coherent_material_barrier_sequence_has_locally_uniform_rescaled_curvature_on_the_entire_signed_halfspace_without_the_core s bp bz flat.1 sg ψ anchor (fun T tp ε hp=>(bar T tp ε hp).mono fun i row=>⟨row.1,row.2.1,row.2.2.1⟩) ck nk levels
  intro N normal K ck nk levels η ep
  by_contra no
  obtain ⟨f,inc,bad⟩:=extraction_of_frequently_atTop (not_eventually.mp no)
  have fz:=bz.comp inc.tendsto_atTop
  obtain ⟨k,S,L,l,ki,_,_,zero,_,fine,blow,reg,hits,off,⟨A⟩,_⟩:=
    paper_raw_blowdown_regular_atlas s (b ∘ f) (fun i=>bp _) fz
  have fk:=inc.tendsto_atTop.comp ki.tendsto_atTop
  obtain ⟨_,res⟩:=all_actual_raw_extractions_of_coherent_material_barriers_control_original_curvature_and_normals_across_the_whole_inner_slab s A fine (fz.comp ki.tendsto_atTop) blow reg hits off zero flat.1 sg (fun i=>ψ (f (k i))) (fun i=>anchor _) (by
    intro T tp ε hp
    filter_upwards [fk.eventually (bar T tp ε hp)] with i row
    exact ⟨row.1,row.2.1,row.2.2.1⟩)
  obtain ⟨i,all⟩:=(res normal K ck nk levels η ep).exists
  exact bad (k i) all
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.one_ordinary_intermediate_sequence_controls_all_actual_curvature_on_the_entire_signed_halfspace_and_has_vanishing_curvature_and_parallel_normals_in_the_inner_slab
