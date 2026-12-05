import TwoAxisHelicoid.PaperTheActualSeparationOfAnyTwoSmallTangentPrimaryPlaquesSatisfiesATwoSidedQuantitativeHarnackBoundOnTheirInnerCommonProjectedDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace NNReal
theorem ordered_quarter_slope_actual_tangent_plaques_on_any_compact_transverse_fiber_define_a_true_closed_embedded_product_over_a_smaller_disk
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}{A:BlowdownRegularAtlas s a l S L}
    {n:E3}{un:‖n‖=1}{c:ℂ}{b:ℝ}(bp:0<b){K:Set E3}(compactK:IsCompact K)
    (G:∀y:K,ActualTangentGraphPlaque A n un (ball c b) y.val)
    (center:∀y:K,(G y).space ⟨c,mem_ball_self bp⟩=y.val)
    (slope:∀y:K,∀u v:ball c b,|inner ℝ n ((G y).space u)-inner ℝ n ((G y).space v)|≤(1/4)*dist u.val v.val):
    let E:=fun (v:closedBall c (b/8) × K)=>(G v.2).space ⟨v.1.val,closedBall_subset_ball (by linarith) v.1.property⟩
    IsClosedEmbedding E ∧ ∀u v:closedBall c (b/8) × K,
      dist (E u) (E v)≤(2+minimalGraphSeparationHarnackConstant)*dist u v:=by
  intro E
  let B:=ball c b
  let base:B:=⟨c,mem_ball_self bp⟩
  let i:closedBall c (b/8)→B:=fun z=>⟨z.val,closedBall_subset_ball (by linarith) z.property⟩
  let _:PreconnectedSpace B:=isPreconnected_iff_preconnectedSpace.mp (convex_ball c b).isPreconnected
  let H:=minimalGraphSeparationHarnackConstant
  have hp:0<H:=planarHarnackConstant_pos _ _
  have innerD:closedBall c (b/8)⊆ball c (b/2/2):=closedBall_subset_ball (by linarith)
  have shr:closedBall c (b/2)⊆ball c b:=closedBall_subset_ball (half_lt_self bp)
  have transport(y z:K)(p:closedBall c (b/8)):
      |inner ℝ n ((G y).space (i p))-inner ℝ n ((G z).space (i p))|≤H*dist y.val z.val:=by
    have hh:=(G z).physical_height_separation_harnack_on_a_common_inner_projected_disk (G y) isOpen_ball (slope z) (slope y) (half_pos bp) shr (innerD p.property) (mem_ball_self (by positivity))
    rw [(G y).height_on_base (i p).property,(G z).height_on_base (i p).property,(G y).height_on_base base.property,(G z).height_on_base base.property] at hh
    change _≤H*|inner ℝ n ((G y).space base)-inner ℝ n ((G z).space base)| at hh
    rw [center y,center z] at hh
    have diff:|inner ℝ n (y.val-z.val)|≤dist y.val z.val:=by
      simpa only [un,one_mul,dist_eq_norm] using abs_real_inner_le_norm n (y.val-z.val)
    rw [inner_sub_right] at diff
    exact hh.trans (mul_le_mul_of_nonneg_left diff hp.le)
  have bound(u v:closedBall c (b/8) × K):dist (E u) (E v)≤(2+H)*dist u v:=by
    have tri:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference un (E u) (E v)
    have pu:concentrationPlaneProjection un (E u)=u.1.val:=(G u.2).inverse _
    have pv:concentrationPlaneProjection un (E v)=v.1.val:=(G v.2).inverse _
    rw [pu,pv] at tri
    have hh:=abs_sub_le (inner ℝ n (E u)) (inner ℝ n ((G u.2).space (i v.1))) (inner ℝ n (E v))
    have s:=(slope u.2 (i u.1) (i v.1))
    have t:=transport u.2 v.2 v.1
    change |inner ℝ n (E u)-inner ℝ n ((G u.2).space (i v.1))|≤1/4*dist u.1.val v.1.val at s
    change |inner ℝ n ((G u.2).space (i v.1))-inner ℝ n (E v)|≤H*dist u.2.val v.2.val at t
    have d1:dist u.1.val v.1.val≤dist u v:=le_max_left _ _
    have d2:dist u.2.val v.2.val≤dist u v:=le_max_right _ _
    linarith only [tri,hh,s,t,d1,mul_le_mul_of_nonneg_left d2 hp.le,dist_nonneg (x:=u) (y:=v)]
  let C:ℝ≥0:=⟨2+H,by linarith only [hp]⟩
  have ct:Continuous E:=(show LipschitzWith C E from LipschitzWith.of_dist_le_mul bound).continuous
  have inj:Injective E:=by
    rintro ⟨u,y⟩ ⟨v,z⟩ same
    have proj:=congrArg (concentrationPlaneProjection un) same
    have eq:u=v:=Subtype.ext (((G y).inverse (i u)).symm.trans (proj.trans ((G z).inverse (i v))))
    subst v
    have hit: (G y).space (i u)=(G z).space (i u):=same
    have all:=(G y).equal_everywhere_of_contact (G z) hit base
    have yz:y=z:=Subtype.ext ((center y).symm.trans (all.trans (center z)))
    rw [yz]
  let _:CompactSpace K:=isCompact_iff_compactSpace.mp compactK
  let _:CompactSpace (closedBall c (b/8)):=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact ⟨ct.isClosedEmbedding inj,bound⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ordered_quarter_slope_actual_tangent_plaques_on_any_compact_transverse_fiber_define_a_true_closed_embedded_product_over_a_smaller_disk
