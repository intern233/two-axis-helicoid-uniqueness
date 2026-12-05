import TwoAxisHelicoid.PaperAFirstMergerForcesATrueSecondaryBlowdownWithAnEntireRegularUnitOffsetFlatLeafAndAnExpandingCurvatureControlledNeighborhoodOfThatLeaf
import TwoAxisHelicoid.PaperAnEntireSignedUnitHeightPlaneWithUniformRelativeCurvatureWindowsHasAGloballyExpandingSingularityFreeRegion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The same secondary blowdown has two genuine leaves at distinct heights and
a globally expanding open slab around the offset one free of all curvature
singularities. Its nonzero signed height is reached exactly on each original
dilation by an actual material point. -/
theorem FirstMergerRawBlowdown.one_intermediate_original_scale_has_two_genuine_parallel_planes_and_a_globally_expanding_singularity_free_slab
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0):
    ∃(j:ℕ→ℕ)(b:ℕ→ℝ)(l:Ultrafilter ℕ)(S L:Set E3)(A:BlowdownRegularAtlas s b l S L)
      (σ δ:ℝ)(p:ℕ→s.carrier),Tendsto j atTop atTop ∧ Tendsto b atTop (𝓝 0) ∧
      Tendsto (fun i=>a (j i)/b i) atTop (𝓝 0) ∧ (l:Filter ℕ)≤atTop ∧ (σ=1 ∨ σ= -1) ∧
      0<δ ∧ (∀i,b i • coordinateToEuclidean (s.position (p i))=σ • m) ∧ (0:E3)∈S ∧
      IsFlatBlowdownPlane A m 0 ∧ IsFlatBlowdownPlane A m σ ∧ (∀y:E3,inner ℝ y m=σ→y∈L\S) ∧
      ∀v∈S,δ*(1+‖v‖)≤|inner ℝ v m-σ|:=by
  obtain ⟨j,b,l,S,L,A,σ,ε,p,fj,fb,ratio,fine,sg,ep,el,anchor,zero,offset,central,regular,window⟩:=
    D.a_genuine_intermediate_secondary_blowdown_has_a_regular_parallel_unit_offset_leaf flat
  exact ⟨j,b,l,S,L,A,σ,ε/194,p,fj,fb,ratio,fine,sg,by positivity,anchor,zero,central,offset,regular,
    relative_balls_free_of_singularities_at_all_points_of_a_unit_offset_plane_exclude_a_global_expanding_slab flat.1 sg ep el (fun y lev r rp room=>(window y lev r rp room).1)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.one_intermediate_original_scale_has_two_genuine_parallel_planes_and_a_globally_expanding_singularity_free_slab
