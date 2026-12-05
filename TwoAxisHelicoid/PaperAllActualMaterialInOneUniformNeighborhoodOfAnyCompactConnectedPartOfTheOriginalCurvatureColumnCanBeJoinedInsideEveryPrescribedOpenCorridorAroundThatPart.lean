import TwoAxisHelicoid.PaperAConnectedRegionOfTheTrueCurvatureSingularSetOfAnyUnmarkedOriginalEndBlowdownCanBeTrackedBetweenAnyTwoOfItsPointsByAllNearbyOriginalMaterialInsideAnyPrescribedOpenCorridor

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- There is one neighborhood of the entire compact portion of the singular
set, independent of the material index. All material over that neighborhood
belongs to one path component over the original prescribed corridor. -/
theorem RawEndLimit.all_original_material_in_one_uniform_open_neighborhood_of_a_compact_preconnected_part_of_the_curvature_column_can_be_joined_in_every_prescribed_open_corridor_around_it
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){K O:Set E3}(ck:IsCompact K)(connected:IsPreconnected K)
    (ks:K⊆D.P)(op:IsOpen O)(ko:K⊆O) :
    let Y:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃U:Set E3,IsOpen U ∧ K⊆U ∧ U⊆O ∧ ∀ᶠ i in (D.l:Filter ℕ),∀p q:s.carrier,Y i p∈U → Y i q∈U →
      JoinedIn ((Y i) ⁻¹' O) p q := by
  classical
  intro Y
  rcases K.eq_empty_or_nonempty with e|⟨x,xk⟩
  · exact ⟨∅,isOpen_empty,e ▸ Subset.rfl,empty_subset _,.of_forall (fun _ _ _ h=>h.elim)⟩
  choose r rp t tp get using fun y:K=>D.all_original_samples_near_any_two_points_of_a_preconnected_part_of_the_curvature_singular_set_can_be_joined_inside_every_open_spatial_corridor_containing_it connected ks op ko xk y.property
  obtain ⟨F,cover⟩:=ck.elim_finite_subcover (fun y:K=>ball y.val (t y)) (fun _=>isOpen_ball)
    (fun y hy=>mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (tp _)⟩)
  let U:Set E3:=O ∩ ⋃ z∈F,ball z.val (t z)
  have inside:K⊆U:=fun z zk=>⟨ko zk,cover zk⟩
  have openU:IsOpen U:=op.inter (isOpen_iUnion fun _=>isOpen_iUnion fun _=>isOpen_ball)
  have anchors:∀ᶠ i in (D.l:Filter ℕ),∀z∈F,∀w∈F,∃c:s.carrier,Y i c∈ball x (min (r z) (r w)) :=
    (eventually_all_finset F).mpr fun z _=>(eventually_all_finset F).mpr fun w _=>D.finer (D.hits x (D.inside (ks xk)) _ (ball_mem_nhds _ (lt_min (rp z) (rp w))))
  refine ⟨U,openU,inside,inter_subset_left,?_⟩
  filter_upwards [(eventually_all_finset F).mpr (fun z _=>get z),anchors] with i join anchor p q pu qu
  obtain ⟨z,hz⟩:=mem_iUnion.mp pu.2
  obtain ⟨zf,zp⟩:=mem_iUnion.mp hz
  obtain ⟨w,hw⟩:=mem_iUnion.mp qu.2
  obtain ⟨wf,wq⟩:=mem_iUnion.mp hw
  obtain ⟨c,ch⟩:=anchor z zf w wf
  exact (join z zf c p (ball_subset_ball (min_le_left _ _) ch) zp).symm.trans (join w wf c q (ball_subset_ball (min_le_right _ _) ch) wq)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.all_original_material_in_one_uniform_open_neighborhood_of_a_compact_preconnected_part_of_the_curvature_column_can_be_joined_in_every_prescribed_open_corridor_around_it
