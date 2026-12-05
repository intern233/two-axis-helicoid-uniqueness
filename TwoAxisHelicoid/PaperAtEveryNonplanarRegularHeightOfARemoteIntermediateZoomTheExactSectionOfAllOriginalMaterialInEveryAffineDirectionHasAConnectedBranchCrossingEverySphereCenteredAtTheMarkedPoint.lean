import TwoAxisHelicoid.PaperEveryRemoteSecondaryMagnificationSeparatesAllOriginalCompactCoresFromBoundedSpatialWindowsAndDetectsEveryCompactFrontierAtGenericPhysicalHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

private theorem every_point_of_the_spatial_trace_of_closed_original_images_selects_converging_material_marks
    {s:PaperSurface}(p:ℕ→s.carrier){b:ℕ→ℝ}(bp:∀i,0<b i)(l:Ultrafilter ℕ):
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) q)
    ∀{x:E3},x∈materialSetTrace l (fun i=>range (Z i))→∃v:ℕ→s.carrier,Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 x) := by
  classical
  intro Z x trace
  have emb(i:ℕ):IsClosedEmbedding (Z i):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (bp i))
  have pick(i:ℕ):∃v:s.carrier,infDist x (range (Z i))=dist x (Z i v):=by
    obtain ⟨y,⟨v,rfl⟩,eq⟩:=(emb i).isClosed_range.exists_infDist_eq_dist ⟨Z i (p i),p i,rfl⟩ x
    exact ⟨v,eq⟩
  choose v eq using pick
  refine ⟨v,Metric.tendsto_nhds.mpr ?_⟩
  intro ε ep
  filter_upwards [trace (ball x ε) (ball_mem_nhds x ep)] with i hit
  obtain ⟨z,zr,zm⟩:=hit
  rw [dist_comm,←eq]
  exact (infDist_le_dist_of_mem zr).trans_lt (by simpa only [dist_comm x z] using mem_ball.mp zm)

/-- No compact spatial neighborhood can separate the tested point from the
rest of its exact slice. Bad original heights are countable separately at
each index, and the actual critical parameter is allowed. -/
private theorem centered_nonconstant_affine_height_meets_every_compact_frontier
    {s:PaperSurface}{l:Ultrafilter ℕ}{p:ℕ→s.carrier}{a t:ℕ→ℝ}(ap:∀i,0<a i)(tp:∀i,0<t i)
    (az:Tendsto a (l:Filter ℕ) (𝓝 0))(tz:Tendsto t (l:Filter ℕ) (𝓝 0)){w:E3}(nz:w≠0):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) q)
    let L:=materialSetTrace l (fun i=>range (Z i))
    Tendsto o (l:Filter ℕ) (𝓝 w) → ∀(Q:CenteredOriginalLimitDisk s p b l){m:E3},‖m‖=1 →
    let H:=innerSL ℝ m
    let x:=coordinateToEuclidean (Q.position 0)
    (¬HasCenteredOriginalFlatGerm s p b l m (H x) x) → ∀{V:Set E3},IsCompact V→V∈𝓝 x →
      ∃y∈frontier V,y∈L ∧ H y=H x := by
  intro o b Z L here Q m mu H x nonflat V vc vx
  have cl:IsClosed L:=materialSetTrace_closed _ _
  have outside(y:E3)(hy:y∉L):∃W∈𝓝 y,∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,Z i q∉W:=by
    change ¬∀W∈𝓝 y,∀ᶠ i in (l:Filter ℕ),(range (Z i)∩W).Nonempty at hy
    simp only [not_forall] at hy
    obtain ⟨W,Wn,avoid⟩:=hy
    rcases l.em (fun i=>(range (Z i)∩W).Nonempty) with yes|no
    · exact (avoid yes).elim
    · exact ⟨W,Wn,no.mono (fun i miss q inside=>miss ⟨Z i q,mem_range_self q,inside⟩)⟩
  by_contra! missing
  obtain ⟨δ,dp,gap⟩:=raw_compact_frontier_without_level_has_uniform_original_gap Z cl (vc.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans_eq vc.isClosed.closure_eq)) outside H H.continuous missing
  obtain ⟨ε,ep,available⟩:=a_nonconstant_affine_height_germ_of_a_true_centered_limit_disk_fills_one_uniform_interval_of_exact_original_heights_in_every_spatial_neighborhood Q m nonflat vx
  have generic:=bounded_remote_secondary_windows_have_original_frontier_crossings_at_all_but_countably_many_exact_heights s ap tp az tz nz here mu vc
  obtain ⟨i,noBd,fill,B,count,cross⟩:=(gap.and (available.and generic)).exists
  obtain ⟨h,hfree,member⟩:=(count.dense_compl ℝ).exists_mem_open isOpen_ball (show (ball (H x) (min δ ε)).Nonempty from ⟨_,mem_ball_self (lt_min dp ep)⟩)
  have close:=mem_ball.mp member
  obtain ⟨v,inside,vh⟩:=fill h (mem_ball.mpr (close.trans_le (min_le_right _ _)))
  obtain ⟨q,qb,qh⟩:=cross h hfree v inside vh
  have far:=noBd q qb
  change H (Z i q)=h at qh
  rw [qh] at far
  exact far.not_ge (close.trans_le (min_le_left _ _)).le

/-- Every exact affine slice through any material point in a regular-height
gap has a connected branch from that point to each sphere of prescribed
radius. This is a conclusion about the full physical trace, and also about
its connected component inside each prescribed compact ball. -/
theorem the_connected_component_of_every_exact_affine_slice_through_a_material_point_in_a_regular_height_gap_of_a_first_merger_intermediate_zoom_reaches_every_sphere
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) q)
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let N:=fun y:E3=>inner ℝ n y
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → Tendsto (fun i=>t i*surfaceCurvatureScale (fun v=>a i • s.position v) (p i)) (D.l:Filter ℕ) atTop →
    ∀{x:E3},x∈L → N x∉N '' S → ∀{m:E3},‖m‖=1 →
    let T:=L∩{y:E3|inner ℝ m y=inner ℝ m x}
    ∀{V:Set E3},IsCompact V → ∀(xv:x∈V)(xs:x∈T),
      ∃y∈connectedComponent (⟨x,xs,xv⟩:↥(T∩V)),(y:E3)∈frontier V := by
  intro o b Z L S N here blow x xl gap m mu T V vc xv xs
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  obtain ⟨v,lim⟩:=every_point_of_the_spatial_trace_of_closed_original_images_selects_converging_material_marks p bp D.l xl
  have free:x∉S:=fun bad=>gap ⟨x,bad,rfl⟩
  obtain ⟨Q,atx,_⟩:=at_any_point_outside_the_true_secondary_curvature_set_every_convergent_marked_sequence_yields_a_centered_original_analytic_limit_disk_with_the_same_centers s p v D.l a t D.marks.positive tp free lim
  have absent:¬HasCenteredOriginalFlatGerm s p b D.l m (inner ℝ m x) x:=by
    intro germ
    obtain ⟨z,zs,eq⟩:=every_genuine_planar_germ_of_any_orientation_at_an_intermediate_first_merger_zoom_has_a_true_curvature_singularity_at_its_exact_primary_normal_height D nz wh flat normal p tp tz here blow mu germ
    exact gap ⟨z,zs,eq⟩
  have nonflat:¬HasCenteredOriginalFlatGerm s p b D.l m (inner ℝ m (coordinateToEuclidean (Q.position 0))) (coordinateToEuclidean (Q.position 0)):=by rwa [atx]
  have tc:IsClosed T:=(materialSetTrace_closed _ _).inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  apply compact_slice_component_reaches_frontier tc vc xs xv
  intro W wc _ Wn
  obtain ⟨y,bd,yl,level⟩:=centered_nonconstant_affine_height_meets_every_compact_frontier D.marks.positive tp (D.marks.shrinks.mono_left D.finer) tz nz here Q mu nonflat wc (atx.symm ▸ Wn)
  exact ⟨y,bd,yl,level.trans (congrArg (fun z=>inner ℝ m z) atx)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_connected_component_of_every_exact_affine_slice_through_a_material_point_in_a_regular_height_gap_of_a_first_merger_intermediate_zoom_reaches_every_sphere
