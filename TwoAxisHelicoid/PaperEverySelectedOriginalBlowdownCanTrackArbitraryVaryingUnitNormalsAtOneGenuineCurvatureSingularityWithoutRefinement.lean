import TwoAxisHelicoid.PaperEveryActualBlowdownCurvatureSingularityCarriesTheWholeOrientedNormalSphereAlongTheVerySameOriginalFilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- The normal directions are simultaneous. At every sufficiently late
selected index, the material in the prescribed spatial neighborhood is
angularly dense in the entire oriented unit sphere. -/
theorem all_oriented_normal_directions_are_uniformly_represented_in_each_spatial_neighborhood_of_a_true_blowdown_singularity
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    {ι:Type*} (l:Filter ι) (a:ι→ℝ) (ap:∀i,0<a i) (shrink:Tendsto a l (𝓝 0))
    (x:E3) (blowup:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in l,∃p:s.carrier,
      a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (V:Set E3) (vn:V∈𝓝 x) (ε:ℝ) (ep:0<ε):
    ∀ᶠ i in l,∀ n:E3,‖n‖=1 → ∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      dist (N (coordinateToEuclidean (s.position q))) n<ε:=by
  obtain ⟨T,sub,fin,covers⟩:=(isCompact_sphere (0:E3) 1).finite_cover_balls (half_pos ep)
  have all:=fin.eventually_all (l:=l) (p:=fun t i=>∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧ dist (N (coordinateToEuclidean (s.position q))) t<ε/2)
  filter_upwards [all.mpr (fun t ht=>the_entire_oriented_normal_sphere_is_seen_near_every_actual_curvature_singularity_on_the_original_selected_blowdown_filter
    s hs normal hS l a ap shrink x blowup t (mem_sphere_zero_iff_norm.mp (sub ht)) V vn (ε/2) (half_pos ep))] with i hit
  intro n unit
  obtain ⟨m,hm,angle⟩:=mem_iUnion₂.mp (covers (mem_sphere_zero_iff_norm.mpr unit))
  obtain ⟨q,space,close⟩:=hit m hm
  refine ⟨q,space,?_⟩
  have d:=mem_ball.mp angle
  linarith only [dist_triangle (N (coordinateToEuclidean (s.position q))) m n,dist_comm m n,d,close]

/-- On the original indexing filter, one can prescribe a different
oriented normal at every single scale while retaining the same limiting
singular point. The selected centers converge spatially and their measured
normal error tends to zero. -/
theorem every_varying_unit_normal_target_can_be_tracked_on_the_same_original_filter_at_one_actual_curvature_singularity
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    {ι:Type*} (l:Filter ι) (a:ι→ℝ) (ap:∀i,0<a i) (shrink:Tendsto a l (𝓝 0))
    (x:E3) (blowup:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in l,∃p:s.carrier,
      a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (n:ι→E3) (unit:∀i,‖n i‖=1):
    ∃q:ι→s.carrier,Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) l (𝓝 x) ∧
      Tendsto (fun i=>dist (N (coordinateToEuclidean (s.position (q i)))) (n i)) l (𝓝 0):=by
  classical
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨q0,_,_⟩:=arbitrarily_far_material_normals_of_every_unmarked_original_minimal_punctured_torus_approach_every_prescribed_unit_vector
    s hs normal hS e3 (by apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp;rw [e3,norm_coord_sq];norm_num) 0 1 zero_lt_one
  let D (i:ι) (q:s.carrier):ℝ:=dist (a i • X q) x+dist (N (X q)) (n i)
  have select(i:ι):∃q:s.carrier,∀p:s.carrier,D i q<D i p+a i:=by
    let T:=range (D i)
    have non:T.Nonempty:=⟨D i q0,q0,rfl⟩
    have bounded:BddBelow T:=⟨0,fun _ ⟨p,eq⟩=>eq ▸ (add_nonneg dist_nonneg dist_nonneg)⟩
    obtain ⟨_,⟨q,rfl⟩,low⟩:=exists_lt_of_csInf_lt non (lt_add_of_pos_right (sInf T) (ap i))
    exact ⟨q,fun p=>low.trans_le (add_le_add_left (csInf_le bounded (mem_range_self p)) _)⟩
  choose q least using select
  have cost(ε:ℝ)(ep:0<ε):∀ᶠ i in l,D i (q i)<ε:=by
    let d:=ε/4
    have dp:0<d:=by dsimp [d];positivity
    filter_upwards [all_oriented_normal_directions_are_uniformly_represented_in_each_spatial_neighborhood_of_a_true_blowdown_singularity
      s hs normal hS l a ap shrink x blowup (ball x d) (ball_mem_nhds _ dp) d dp,shrink.eventually (gt_mem_nhds dp)] with i all small
    obtain ⟨p,near,angle⟩:=all (n i) (unit i)
    have sp:dist (a i • X p) x<d:=mem_ball.mp near
    have step:=least i p
    change D i (q i)<dist (a i • X p) x+dist (N (X p)) (n i)+a i at step
    dsimp only [d] at sp angle small
    change dist (N (X p)) (n i)<ε/4 at angle
    linarith only [sp,angle,small,step,ep]
  refine ⟨q,Metric.tendsto_nhds.mpr fun ε ep=>?_,Metric.tendsto_nhds.mpr fun ε ep=>?_⟩
  · filter_upwards [cost ε ep] with i hi
    exact lt_of_le_of_lt (le_add_of_nonneg_right dist_nonneg) hi
  · filter_upwards [cost ε ep] with i hi
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    exact lt_of_le_of_lt (le_add_of_nonneg_left dist_nonneg) hi
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_oriented_normal_directions_are_uniformly_represented_in_each_spatial_neighborhood_of_a_true_blowdown_singularity
#print axioms TwoAxisHelicoid.Paper.every_varying_unit_normal_target_can_be_tracked_on_the_same_original_filter_at_one_actual_curvature_singularity
