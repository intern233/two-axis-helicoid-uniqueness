import TwoAxisHelicoid.PaperEveryRawExtractionOfOneOrdinaryMaterialBarrierSequenceHasUniformlyVanishingCurvatureAndParallelUnorientedNormalsOnItsEntireSignedHalfspace
import TwoAxisHelicoid.PaperEveryFirstMergerSuppliesOneOrdinaryIntermediateOriginalSequenceWithCoherentShallowAnalyticBarriersOnAllGrowingProjectionDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- On a single ordinary sequence the actual sheet curvature tends uniformly to
zero and the unoriented normals converge to the prescribed line on every
compact window of the entire signed closed halfspace away from zero. The sequence is
independent of the normal field, compact set and tolerance. -/
theorem FirstMergerRawBlowdown.at_one_ordinary_intermediate_scale_every_original_curvature_vanishes_and_all_material_normal_lines_converge_across_the_entire_signed_closed_halfspace
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(j:ℕ→ℕ)(b:ℕ→ℝ)(σ:ℝ)(p:ℕ→s.carrier),Tendsto j atTop atTop ∧ (∀i,0<b i) ∧ (σ=1 ∨ σ= -1) ∧
      Tendsto b atTop (𝓝 0) ∧ Tendsto (fun i=>a (j i)/b i) atTop (𝓝 0) ∧ (∀i,b i • X (p i)=σ • m) ∧
      ∀{N:E3→E3},IsGeometricUnitNormalField s.image N→∀K:Set E3,IsCompact K→(0:E3)∉K→
      (∀v∈K,0≤σ*inner ℝ v m)→∀η>0,
      ∀ᶠ i in atTop,∀q:s.carrier,b i • X q∈K→surfaceCurvatureScale s.position q<η*b i ∧
      (‖N (X q)-m‖<η ∨ ‖N (X q)+m‖<η):=by
  intro X
  obtain ⟨j,b,σ,ψ,jlim,bp,sg,bz,ratio,anchor,bar⟩:=D.an_ordinary_intermediate_sequence_has_coherent_shallow_analytic_material_barriers_on_all_disks flat
  refine ⟨j,b,σ,fun i=>ψ i 0,jlim,bp,sg,bz,ratio,anchor,?_⟩
  intro N normal K ck nk levels η ep
  by_contra no
  obtain ⟨f,inc,bad⟩:=extraction_of_frequently_atTop (not_eventually.mp no)
  have fz:=bz.comp inc.tendsto_atTop
  obtain ⟨k,S,L,l,ki,_,_,_,_,fine,blow,reg,hits,off,⟨A⟩,_⟩:=
    paper_raw_blowdown_regular_atlas s (b ∘ f) (fun i=>bp _) fz
  have fk:=inc.tendsto_atTop.comp ki.tendsto_atTop
  have res:=every_raw_extraction_of_a_signed_material_barrier_sequence_has_vanishing_curvature_and_parallel_normal_lines_in_the_entire_signed_halfspace s A fine (fz.comp ki.tendsto_atTop) blow reg hits off core flat.1 sg (fun i=>ψ (f (k i))) (fun i=>anchor _) (by
    intro T tp ε hp
    filter_upwards [fk.eventually (bar T tp ε hp)] with i row
    exact ⟨row.1,row.2.1,row.2.2.1⟩) normal ck nk levels ep
  obtain ⟨i,all⟩:=res.exists
  exact bad (k i) all
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.at_one_ordinary_intermediate_scale_every_original_curvature_vanishes_and_all_material_normal_lines_converge_across_the_entire_signed_closed_halfspace
