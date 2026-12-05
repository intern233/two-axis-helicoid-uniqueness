import TwoAxisHelicoid.PaperInsideTheObservationBallEveryMaterialPointCloseToANonzeroCentralSingularityOfAnUnmarkedRawBlowdownBelongsToTheComponentOfEveryFixedCorePoint
import TwoAxisHelicoid.PaperCompactSurfaceSingleSheetNeighborhoods
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

private theorem detached_image_is_saturated_on_preconnected_pieces_inside_observation
    {M:Type*}[TopologicalSpace M]{Y:M→E3}(emb:Topology.IsEmbedding Y)(p:M)(b:ℝ)(U:Set E3)
    (con:IsPreconnected U)(room:U⊆ball 0 b)(img:U⊆range Y)
    (hit:(U∩Y '' (connectedComponentIn (Y ⁻¹' ball 0 b) p)ᶜ).Nonempty):
    U⊆Y '' (connectedComponentIn (Y ⁻¹' ball 0 b) p)ᶜ:=by
  obtain ⟨_,hq,q,qbad,rfl⟩:=hit
  have pre:IsPreconnected (Y ⁻¹' U):=emb.isInducing.isPreconnected_image.mp (by rwa [image_preimage_eq_of_subset img])
  rintro y hy
  obtain ⟨v,rfl⟩:=img hy
  refine ⟨v,fun good=>qbad ?_,rfl⟩
  have joined:q∈connectedComponentIn (Y ⁻¹' ball 0 b) v:=pre.subset_connectedComponentIn hy (fun _ h=>room h) hq
  exact (connectedComponentIn_eq good) ▸ joined

/-- An interior curvature point on the central plane connects *all* sheets near every
compact part of its punctured disk to the original core component. The radius can be any
number greater than the distance to that one singularity. -/
theorem one_nonzero_central_singularity_captures_every_original_sheet_near_each_compact_part_of_the_punctured_central_disk_into_the_same_core_component
    (s:PaperSurface)(core:s.carrier)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0)){S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V→
      surfaceCurvatureScale (fun p=>a i • s.position p) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {m:E3}(flat:IsFlatBlowdownPlane A m 0){b:ℝ}{z:E3}(zs:z∈S)(zn:z≠0)(zp:inner ℝ z m=0)(zb:‖z‖<b)
    {K:Set E3}(compact:IsCompact K)(region:∀x∈K,x≠0 ∧ inner ℝ x m=0 ∧ ‖x‖<b):
    let Y:=fun (i:ℕ)(q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃U:Set E3,IsOpen U ∧ K⊆U ∧ ∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,Y i q∈U →
      q∈connectedComponentIn ((Y i) ⁻¹' ball 0 b) core:=by
  classical
  intro Y
  let C:=fun i=>connectedComponentIn ((Y i) ⁻¹' ball 0 b) core
  let T:=fun i=>Y i '' (C i)ᶜ
  let B:=materialSetTrace l T
  have miss(x:E3)(xs:x∈S)(xn:x≠0)(xp:inner ℝ x m=0)(xb:‖x‖<b):x∉B:=by
    obtain ⟨r,rp,all⟩:=every_nearby_material_sample_at_a_nonzero_central_singularity_is_accessible_to_the_original_core_inside_each_strictly_larger_physical_ball
      s core finer sh A blow regular hits outside flat xs xn xp xb
    intro trace
    obtain ⟨i,only,_,⟨q,bad,rfl⟩,near⟩:=(all.and (trace (ball x r) (ball_mem_nhds _ rp))).exists
    exact bad (only q near)
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  have sat(i:ℕ):∀U,IsPreconnected U→U⊆ball 0 b→U⊆range (Y i)→(U∩T i).Nonempty→U⊆T i:=by
    have emb:Topology.IsEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
    have ze:Topology.IsEmbedding (Y i):=(Homeomorph.smul (Units.mk0 (a i) (A.positive i).ne')).isEmbedding.comp emb
    exact detached_image_is_saturated_on_preconnected_pieces_inside_observation ze core b
  have localData(x:E3):=a_material_class_saturated_inside_an_open_ball_has_relatively_open_trace_on_every_regular_central_flat_plane
    s normal finer A regular hits outside flat T (fun i=>image_subset_range _ _) sat (x:=x)
  obtain ⟨u,v,finite⟩:=every_flat_central_plane_in_an_arbitrary_original_blowdown_has_at_most_two_nonzero_genuine_singularities s finer sh A blow regular hits outside flat
  have bp:0<b:=(norm_nonneg z).trans_lt zb
  have dis:Disjoint B K:=Set.disjoint_left.mpr (by
    intro x trace xk
    obtain ⟨xn,xp,xb⟩:=region x xk
    by_cases xs:x∈S
    · exact miss x xs xn xp xb trace
    · have all:=a_closed_trace_with_one_regular_hit_and_local_continuation_contains_every_nonzero_point_of_the_closed_central_disk
        flat.1 bp (materialSetTrace_closed l T) finite xb xp xs trace (fun x h=>localData x h)
      exact miss z zs zn zp zb (all z zn zb.le zp))
  let H:=fun i (y:E3)=>∀q:s.carrier,Y i q=y → q∈C i
  obtain ⟨O,op,kO,capture⟩:=compact_eventual_physical_neighborhood compact H (by
    intro x xk
    have outsideTrace:x∉materialSetTrace l T:=fun h=>Set.disjoint_left.mp dis h xk
    change ¬∀U∈𝓝 x,∀ᶠ i in (l:Filter ℕ),(T i∩U).Nonempty at outsideTrace
    push Not at outsideTrace
    obtain ⟨V,vn,away⟩:=outsideTrace
    obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp vn
    refine ⟨r,rp,?_⟩
    filter_upwards [away] with i clear y yr q eq
    by_contra bad
    have there:y∈T i∩V:=⟨⟨q,bad,eq⟩,sub yr⟩
    rw [clear] at there
    exact there)
  exact ⟨O,op,kO,capture.mono fun i ok q near=>ok (Y i q) near q rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_nonzero_central_singularity_captures_every_original_sheet_near_each_compact_part_of_the_punctured_central_disk_into_the_same_core_component
