import TwoAxisHelicoid.PaperAtEveryNonzeroCentralFlatSingularityEitherAllPositivePrimaryLeavesObeyOneQuadraticCurvatureBoundOrAConcentratingSecondaryCoreHasANewGenuineSingularityAtPositiveHeightOnItsUnitSphere
import TwoAxisHelicoid.PaperEveryFiniteHeightGapAboveANonzeroSingularEndpointContainsEntireOutwardLogarithmicSingleLeafSheets
import TwoAxisHelicoid.PaperEachNoncentralFlatLevelOfAnArbitraryOriginalBlowdownContainsAtMostOneGenuineCurvatureSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem the_whole_closed_positive_primary_support_over_a_regular_height_gap_is_leaf_saturated_and_every_actual_plaque_in_its_punctured_ball_at_a_nonzero_central_singularity_is_an_embedded_regular_minimal_plaque_of_this_support
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {H:ℝ}(hp:0<H)(free:∀x∈D.P,inner ℝ x n∉Ioo (0:ℝ) H):
    let U:=D.L∩{x:E3|0≤ inner ℝ x n}
    IsClosed U ∧ w∈U ∧ {x:E3|inner ℝ x n=0}⊆U ∧
    (∀x∈U\D.P,D.atlas.leaf x⊆U) ∧
    ∃r>0,(D.P∩U)∩ball w r={w} ∧
      let V:=ball w r\{w}
      (∀x∈U∩V,x∈D.L\D.P) ∧
      ∀x∈U∩V,∀Q:ActualRegularLimitPatch s a D.l D.L x,
        ∃d>0,d≤1/4096 ∧ InjOn Q.position (ball (0:ℂ) d) ∧
        ∀z∈ball (0:ℂ) d,coordinateToEuclidean (Q.position z)∈U∩V ∧
          coordinateMeanCurvature Q.position z=0 ∧ Injective (fderiv ℝ Q.position z):=by
  intro U
  have wc:w∈U:=⟨D.inside ws,wh.ge⟩
  have sat:∀x∈U\D.P,D.atlas.leaf x⊆U:=by
    intro x hx v vm
    have xr:x∈D.L\D.P:=⟨hx.1.1,hx.2⟩
    have vr:=D.atlas.leaf_subset_regular xr vm
    refine ⟨vr.1,?_⟩
    change 0≤ inner ℝ v n
    by_contra! below
    obtain pos|neg:=a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat vr below.ne
    · exact below.not_gt (pos v (D.atlas.mem_leaf_self _))
    have same:D.atlas.leaf v=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) vm
    exact (hx.1.2:0≤ inner ℝ x n).not_gt (neg x (same ▸ D.atlas.mem_leaf_self x))
  let r:=min H ‖w‖
  have rp:0<r:=lt_min hp (norm_pos_iff.mpr nz)
  have only(x:E3)(xs:x∈D.P)(pos:0≤ inner ℝ x n)(near:dist x w<r):x=w:=by
    by_contra ne
    have bound:inner ℝ x n≤dist x w:=by simpa only [inner_sub_left,wh,sub_zero,flat.1,mul_one,dist_eq_norm] using real_inner_le_norm (x-w) n
    have eq:inner ℝ x n=0:=by by_contra bad;exact free x xs ⟨lt_of_le_of_ne pos (Ne.symm bad),bound.trans_lt (near.trans_le (min_le_left _ _))⟩
    have seg:=distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat ws xs wh eq (Ne.symm ne)
    have dpos:=dist_pos.mpr ne
    have cap:= (convex_closedBall w (dist x w)).segment_subset (mem_closedBall_self dpos.le) (mem_closedBall.mpr (le_refl (dist x w)))
    have far:=mem_closedBall.mp (cap seg)
    rw [dist_zero_left] at far
    exact (near.trans_le (min_le_right _ _)).not_ge far
  have singular:(D.P∩U)∩ball w r={w}:=by
    ext x
    constructor
    · intro h;exact only x h.1.1 h.1.2.2 (mem_ball.mp h.2)
    · rintro rfl;exact ⟨⟨ws,wc⟩,mem_ball_self rp⟩
  let V:=ball w r\{w}
  have reg(x:E3)(xv:x∈U∩V):x∈D.L\D.P:=⟨xv.1.1,fun xs=>xv.2.2 (only x xs xv.1.2 (mem_ball.mp xv.2.1))⟩
  refine ⟨D.lClosed.inter (isClosed_le continuous_const (continuous_id.inner continuous_const)),wc,fun z hz=>⟨flat.2.1 hz,hz.ge⟩,sat,r,rp,singular,reg,?_⟩
  intro x xh Q
  have xr:=reg x xh
  obtain ⟨b,bp,br,inj,minimal⟩:=D.atlas.leaf_contains_patch_nbhd xr (D.atlas.mem_leaf_self _) Q
  have b0:(0:ℂ)∈ball 0 (1/4096:ℝ):=mem_ball_self (by norm_num)
  have con:ContinuousAt (coordinateToEuclidean ∘ Q.position) 0:=coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic 0 b0).continuousAt
  have vopen:IsOpen V:=isOpen_ball.sdiff isClosed_singleton
  have at0:(coordinateToEuclidean ∘ Q.position) 0∈V:=by change coordinateToEuclidean (Q.position 0)∈V;rw [Q.center];exact xh.2
  obtain ⟨c,cp,sub⟩:=Metric.mem_nhds_iff.mp (con (vopen.mem_nhds at0))
  refine ⟨min b c,lt_min bp cp,(min_le_left _ _).trans br,inj.mono (ball_subset_ball (min_le_left _ _)),?_⟩
  intro z zm
  have vb:=minimal z (ball_subset_ball (min_le_left _ _) zm)
  exact ⟨⟨sat x ⟨xh.1,xr.2⟩ vb.1,sub (ball_subset_ball (min_le_right _ _) zm)⟩,vb.2,Q.regular z (ball_subset_ball ((min_le_left _ _).trans br) zm)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_whole_closed_positive_primary_support_over_a_regular_height_gap_is_leaf_saturated_and_every_actual_plaque_in_its_punctured_ball_at_a_nonzero_central_singularity_is_an_embedded_regular_minimal_plaque_of_this_support
