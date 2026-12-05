import TwoAxisHelicoid.PaperEveryFirstMergerHasAnOrdinaryIntermediateOriginalSequenceSamplingItsEntireSignedUnitOffsetPlaneAndACommonGenuineSecondaryBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Selecting an actual geometric convergence atlas retains all ordinary compact
material samples and the signed anchor. In particular the complete offset plane
belongs to its closed physical support. -/
theorem FirstMergerRawBlowdown.the_intermediate_signed_normal_scale_has_a_genuine_secondary_atlas_containing_the_full_offset_plane
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(j:ℕ→ℕ)(d:ℕ→ℝ)(l:Ultrafilter ℕ)(S L:Set E3)(A:BlowdownRegularAtlas s d l S L)
      (σ:ℝ)(ψ:ℕ→ℂ→s.carrier),Tendsto j atTop atTop ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto (fun i=>a (j i)/d i) atTop (𝓝 0) ∧ (σ=1 ∨ σ= -1) ∧ (l:Filter ℕ)≤atTop ∧
      (∀i,d i • X (ψ i 0)=σ • m) ∧
      (∀K>0,∀ε>0,∀ᶠ i in atTop,∀z∈closedBall (0:ℂ) K,
        dist (d i • X (ψ i z)) (concentrationPlaneInclusion flat.1 z+σ • m)<ε) ∧
      (∀v:E3,inner ℝ v m=σ→v∈L) ∧ ∃n:E3,IsFlatBlowdownPlane A n 0:=by
  intro X
  obtain ⟨j,b,σ,ψ,jlim,bp,sign,bz,ratio,anchor,rows⟩:=D.an_ordinary_intermediate_sequence_samples_the_whole_unit_offset_plane flat
  obtain ⟨k,S,L,l,inc,_,_,_,_,fine,blow,reg,hits,off,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s b bp bz
  have sh:=bz.comp inc.tendsto_atTop
  obtain ⟨n,central,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s fine sh A blow reg hits off
  refine ⟨j ∘ k,b ∘ k,l,S,L,A,σ,fun i=>ψ (k i),jlim.comp inc.tendsto_atTop,sh,ratio.comp inc.tendsto_atTop,
    sign,fine,fun i=>anchor _,fun K kp ε ep=>inc.tendsto_atTop.eventually (rows K kp ε ep),?_,n,central⟩
  intro v level
  let z:=concentrationPlaneProjection flat.1 v
  have proj:concentrationPlaneInclusion flat.1 z=v-inner ℝ v m • m:=by
    change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply];rfl
  have heq:concentrationPlaneInclusion flat.1 z+σ • m=v:=by rw [proj,level,sub_add_cancel]
  have conv:Tendsto (fun i=>b (k i) • X (ψ (k i) z)) atTop (𝓝 v):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [inc.tendsto_atTop.eventually (rows (‖z‖+1) (by positivity) ε ep)] with i close
    rw [←heq];exact close z (mem_closedBall_zero_iff.mpr (by linarith))
  by_contra miss
  obtain ⟨V,hV,avoid⟩:=off v miss
  exact ((conv.eventually hV).and avoid).exists.elim fun i row=>row.2 _ row.1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.the_intermediate_signed_normal_scale_has_a_genuine_secondary_atlas_containing_the_full_offset_plane
