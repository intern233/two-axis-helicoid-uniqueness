import TwoAxisHelicoid.PaperOnEveryCompactRegularPartOfTheCentralPlaneTheProjectionIsLocallyInjectiveOnTheWholePrimarySupportAtEverySufficientlyLowPositiveNonflatSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- A closed band separated from height zero on an exact normal fiber admits only finitely many low intersections. Both endpoints, the support and the projection are physical. -/
theorem FirstMergerRawBlowdown.each_exact_vertical_fiber_over_a_regular_central_face_point_has_finite_whole_support_intersection_with_every_closed_positive_band_of_sufficiently_small_nonflat_heights
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){w:E3}(reg:w∉D.P)(wl:inner ℝ n w=0):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    ∃r>0,∀b>0,b<r→(∀t∈Ioc (0:ℝ) b,¬IsFlatBlowdownPlane D.atlas n t)→∀α>0,
      ∃N:ℕ,∀k:ℕ,∀u:Fin k→E3,Injective u→(∀j,u j∈D.L ∧ P (u j)=P w ∧ α≤H (u j) ∧ H (u j)≤b)→k≤N:=by
  classical
  intro P H
  obtain ⟨r,rp,loc⟩:=D.over_every_compact_regular_central_face_piece_the_projection_is_locally_injective_on_the_whole_primary_support_at_every_sufficiently_low_positive_nonflat_seed flat (isCompact_singleton (x:=w)) (by rintro _ ⟨⟩;exact reg)
  refine ⟨r,rp,?_⟩
  intro b bp br gap α ap
  let K:=closedBall w b ∩ (H ⁻¹' Icc α b) ∩ D.L
  have hc:Continuous H:=continuous_const.inner continuous_id
  have compact:IsCompact K:=((isCompact_closedBall w b).inter_right (isClosed_Icc.preimage hc)).inter_right D.lClosed
  have windows(q:K):∃U∈𝓝 q.val,InjOn P (U∩D.L):=by
    have pos:0<H q.val:=ap.trans_le q.property.1.2.1
    have missing:¬IsFlatBlowdownPlane D.atlas n (inner ℝ q.val n):=by
      rw [real_inner_comm]
      exact gap _ ⟨pos,q.property.1.2.2⟩
    have ns:q.val∉D.P:=by
      intro qs
      by_cases zero:q.val=0
      · exact missing (by rw [zero,inner_zero_left];exact flat)
      · exact missing (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed flat q.val qs zero)
    exact loc w (mem_singleton w) q.val ⟨q.property.2,ns⟩ ((mem_closedBall.mp q.property.1.1).trans_lt br) pos (q.property.1.2.2.trans_lt br) (gap _ ⟨pos,q.property.1.2.2⟩)
  choose U nb inject using windows
  obtain ⟨J,cover⟩:=compact.elim_nhds_subcover' (fun q hq=>U ⟨q,hq⟩) (fun q hq=>nb ⟨q,hq⟩)
  refine ⟨J.card,?_⟩
  intro k u ui points
  have mem(j:Fin k):u j∈K:=by
    obtain ⟨support,projection,lower,upper⟩:=points j
    have metric:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (u j) w
    change _≤dist (P (u j)) (P w)+|H (u j)-inner ℝ n w| at metric
    rw [projection,dist_self,zero_add,wl,sub_zero,abs_of_pos (ap.trans_le lower)] at metric
    exact ⟨⟨mem_closedBall.mpr (metric.trans upper),lower,upper⟩,support⟩
  have point(j:Fin k):∃i:J,u j∈U i.val:=by
    obtain ⟨q,hq⟩:=mem_iUnion.mp (cover (mem j))
    obtain ⟨qi,atq⟩:=mem_iUnion.mp hq
    exact ⟨⟨q,qi⟩,atq⟩
  choose f belong using point
  have fi:Injective f:=by
    intro i j eq
    apply ui
    exact inject (f i).val ⟨belong i,(points i).1⟩ ⟨eq ▸ belong j,(points j).1⟩ ((points i).2.1.trans (points j).2.1.symm)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f fi
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.each_exact_vertical_fiber_over_a_regular_central_face_point_has_finite_whole_support_intersection_with_every_closed_positive_band_of_sufficiently_small_nonflat_heights

