import TwoAxisHelicoid.PaperAtArbitrarilySmallRadiiTheTrueCoreOfEveryFirstMergerReachesOneOpenFlatHeightGapWithNoInterveningFlatPlaneAndNoOtherSpatialSingularityNearby
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The central singular contact admits an actual open spatial half-ball
with no curvature concentration. Each closed strip at strictly positive
height therefore bounds the curvature of every original sheet. -/
theorem around_the_unit_singularity_of_each_first_merger_one_open_side_has_all_original_curvatures_uniformly_bounded_above_each_fixed_positive_height_inside_one_spatial_ball
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∃r>0,(∀y∈closedBall w r,0< inner ℝ y n→y∉D.P) ∧
      ∀b>0,∃B>0,∀ᶠ i in atTop,∀q:s.carrier,X i q∈closedBall w r→b≤ inner ℝ (X i q) n→κ i q≤B := by
  classical
  intro X κ
  obtain ⟨_,_,_,_,n,sg,cn,x,_,_,height,gap,_⟩:=in_every_small_neighborhood_of_the_spatially_isolated_origin_of_a_genuine_first_merger_the_true_core_reaches_a_one_sided_gap_abutting_its_central_plane D flat (η:=1) zero_lt_one
  obtain ⟨w,ws,wh,wu,_⟩:=the_origin_is_an_isolated_spatial_curvature_singularity_of_every_genuine_first_merger_and_all_remaining_singular_points_form_one_closed_global_lipschitz_graph D cn
  let r:=inner ℝ x n/2
  have rp:0<r:=half_pos height
  have empty(y:E3)(near:y∈closedBall w r)(pos:0< inner ℝ y n):y∉D.P:=by
    intro sy
    have nz:y≠0:=by rintro rfl;simp only [inner_zero_left,lt_self_iff_false] at pos
    have slab:=a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed cn y sy nz
    apply gap _ pos _ slab
    have est:=real_inner_le_norm (y-w) n
    rw [inner_sub_left,show inner ℝ w n=0 from wh,sub_zero,cn.1,mul_one,←dist_eq_norm] at est
    exact (est.trans (mem_closedBall.mp near)).trans_lt (half_lt_self height)
  refine ⟨n,sg,cn,w,ws.1,wh,wu,r,rp,empty,?_⟩
  intro b bp
  let K:=closedBall w r ∩ {y:E3|b≤ inner ℝ y n}
  have compact:IsCompact K:=(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have near(x:K):∃r>0,∃B:ℝ,∀ᶠ i in atTop,∀v:s.carrier,X i v∈ball (x:E3) r→κ i v≤B:=by
    obtain ⟨U,nb,B,bounds⟩:=D.regular x (empty x x.property.1 (bp.trans_le x.property.2))
    obtain ⟨r,rp,inc⟩:=Metric.mem_nhds_iff.mp nb
    exact ⟨r,rp,B,bounds.mono fun i yes v loc=>yes v (inc loc)⟩
  choose R Rs B bounds using near
  let O:=fun x:K=>ball (x:E3) (R x)
  obtain ⟨F,cover⟩:=compact.elim_finite_subcover O (fun _=>isOpen_ball) (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (Rs _)⟩)
  let C:=1+∑x∈F,|B x|
  have cp:0<C:=by dsimp only [C];positivity
  refine ⟨C,cp,?_⟩
  filter_upwards [F.eventually_all.mpr (fun x _=>bounds x)] with i ub v vi high
  obtain ⟨x,hx,mx⟩:=mem_iUnion₂.mp (cover (show X i v∈K from ⟨vi,high⟩))
  have one:|B x|≤∑y∈F,|B y|:=Finset.single_le_sum (f:=fun y:K=>|B y|) (fun y _=>abs_nonneg (B y)) hx
  exact (ub x hx v mx).trans ((le_abs_self _).trans (by dsimp only [C];linarith only [one]))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.around_the_unit_singularity_of_each_first_merger_one_open_side_has_all_original_curvatures_uniformly_bounded_above_each_fixed_positive_height_inside_one_spatial_ball
