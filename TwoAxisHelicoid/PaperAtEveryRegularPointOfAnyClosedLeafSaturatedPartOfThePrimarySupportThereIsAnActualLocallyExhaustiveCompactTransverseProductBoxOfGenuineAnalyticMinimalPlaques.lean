import TwoAxisHelicoid.PaperOnEveryCompactTransverseFiberSmallActualPrimaryPlaquesDefineAnEmbeddedProductOnACommonInnerClosedDiskWithQuantitativeHeightTransport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace NNReal
def tangentPlaqueBoxMap {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}{A:BlowdownRegularAtlas s a l S L}
    {n:E3}{un:‖n‖=1}{c:ℂ}{b:ℝ}(bp:0<b){K:Set E3}
    (G:∀y:K,ActualTangentGraphPlaque A n un (ball c b) y.val)(v:closedBall c (b/8) × K):E3:=
  (G v.2).space ⟨v.1.val,closedBall_subset_ball (by linarith only [bp]) v.1.property⟩

def ActualPrimaryPlaqueProductBoxAt {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L)(U:Set E3)(x n:E3)(un:‖n‖=1):Prop:=
  ∃(b:ℝ)(bp:0<b)(K:Set E3),IsCompact K ∧ x∈K ∧ K⊆U ∧
    ∃G:∀y:K,ActualTangentGraphPlaque A n un (ball (concentrationPlaneProjection un x) b) y.val,
      (∀y:K,(G y).space ⟨concentrationPlaneProjection un x,mem_ball_self bp⟩=y.val) ∧
      (∀y:K,∀u,(G y).space u∈U) ∧
      (∀y:K,∀u v,|inner ℝ n ((G y).space u)-inner ℝ n ((G y).space v)|≤1/4*dist u.val v.val) ∧
      IsClosedEmbedding (tangentPlaqueBoxMap bp G) ∧
      (∀v w,dist (tangentPlaqueBoxMap bp G v) (tangentPlaqueBoxMap bp G w)≤(2+minimalGraphSeparationHarnackConstant)*dist v w) ∧
      ∃d>0,U∩ball x d⊆range (tangentPlaqueBoxMap bp G)

theorem every_regular_point_of_a_closed_leaf_saturated_part_of_the_primary_support_has_a_locally_exhaustive_embedded_tangent_product_box_of_genuine_analytic_minimal_plaques
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {U:Set E3}(cl:IsClosed U)(sub:U⊆D.L)(sat:∀p∈U\D.P,D.atlas.leaf p⊆U)
    {x:E3}(xu:x∈U)(ns:x∉D.P):
    let n:=euclideanUnitChartNormal (D.atlas.patches x ⟨sub xu,ns⟩).position 0
    ∃un:‖n‖=1,ActualPrimaryPlaqueProductBoxAt D.atlas U x n un:=by
  intro n
  have reg:x∈D.L\D.P:=⟨sub xu,ns⟩
  obtain ⟨un,η,ep,b₀,bp,graph⟩:=all_actual_regular_primary_leaves_near_every_regular_point_admit_true_plaque_graphs_over_its_one_tangent_plane_with_a_common_disk_radius_and_arbitrarily_small_height_lipschitz_constant D reg (k:=1/4) (by norm_num)
  let P:=concentrationPlaneProjection un
  let c:=P x
  let b:=b₀/2
  have bh:0<b:=half_pos bp
  have bl:b<b₀:=half_lt_self bp
  let B:=ball c b
  let base:B:=⟨c,mem_ball_self bh⟩
  let _:PreconnectedSpace B:=isPreconnected_iff_preconnectedSpace.mp (convex_ball c b).isPreconnected
  have contract(v w:E3):dist (P v) (P w)≤dist v w:=by
    simpa only [dist_eq_norm,←map_sub] using (show ‖P (v-w)‖≤‖v-w‖ from (concentrationPlaneProjection_properties un).2.2.1 _)
  obtain ⟨t,tp,off⟩:=Metric.mem_nhds_iff.mp (D.pClosed.isOpen_compl.mem_nhds ns)
  let h:=min η t/2
  have hp:0<h:=half_pos (lt_min ep tp)
  have he:h<η:=(half_lt_self (lt_min ep tp)).trans_le (min_le_left _ _)
  have ht:h<t:=(half_lt_self (lt_min ep tp)).trans_le (min_le_right _ _)
  let K:=closedBall x h∩(U∩{y:E3|P y=c})
  have compactK:IsCompact K:=(isCompact_closedBall x h).inter_right (cl.inter (isClosed_eq P.continuous continuous_const))
  have xc:x∈K:=⟨mem_closedBall_self hp.le,xu,rfl⟩
  have constrained(y:K):y.val∈U\D.P:=⟨y.property.2.1,off (mem_ball.mpr ((mem_closedBall.mp y.property.1).trans_lt ht))⟩
  have seeded(y:E3)(yl:y∈D.L)(yn:dist y x<η)(ps:B⊆ball (P y) b₀)(pc:P y∈B):
      ∃G:ActualTangentGraphPlaque D.atlas n un B y,G.space ⟨P y,pc⟩=y ∧
        ∀u v:B,|inner ℝ n (G.space u)-inner ℝ n (G.space v)|≤1/4*dist u.val v.val:=by
    obtain ⟨J,jc,js⟩:=graph y yl yn
    refine ⟨J.restrictTo ps,?_,fun u v=>js ⟨u.val,ps u.property⟩ ⟨v.val,ps v.property⟩⟩
    change coordinateToEuclidean (J.patch.position (J.sectionMap ⟨P y,_⟩))=y
    rw [jc];exact J.patch.center
  have atFiber(y:K):∃G:ActualTangentGraphPlaque D.atlas n un B y.val,G.space base=y.val ∧
      ∀u v:B,|inner ℝ n (G.space u)-inner ℝ n (G.space v)|≤1/4*dist u.val v.val:=by
    have eq:P y.val=c:=y.property.2.2
    have ss:B⊆ball (P y.val) b₀:=by rw [eq];exact ball_subset_ball bl.le
    have pc:P y.val∈B:=by rw [eq];exact mem_ball_self bh
    obtain ⟨J,center,slope⟩:=seeded y.val (sub y.property.2.1) ((mem_closedBall.mp y.property.1).trans_lt he) ss pc
    refine ⟨J,?_,slope⟩
    have centereq:base=(⟨P y.val,pc⟩:B):=Subtype.ext eq.symm
    exact (congrArg J.space centereq).trans center
  choose G center slope using atFiber
  let E:=tangentPlaqueBoxMap bh G
  obtain ⟨embed,distE⟩:=ordered_quarter_slope_actual_tangent_plaques_on_any_compact_transverse_fiber_define_a_true_closed_embedded_product_over_a_smaller_disk bh compactK G center slope
  refine ⟨un,b,bh,K,compactK,xc,fun _ hy=>hy.2.1,G,center,fun y u=>sat y.val (constrained y) ((G y).space_mem_leaf u),slope,embed,distE,?_⟩
  let d:=min (h/4) (b/16)
  have dp:0<d:=lt_min (by positivity) (by positivity)
  refine ⟨d,dp,?_⟩
  intro z zm
  have near:=mem_ball.mp zm.2
  have dh:d≤h/4:=min_le_left _ _
  have db:d≤b/16:=min_le_right _ _
  have hz:dist z x<h:=by linarith only [near,dh,hp]
  have pr:dist (P z) c≤dist z x:=contract z x
  have pc:P z∈B:=mem_ball.mpr (by linarith only [pr,near,db,bh])
  let q:B:=⟨P z,pc⟩
  have sB:B⊆ball (P z) b₀:=by
    intro u ub;apply mem_ball.mpr
    have du:dist u c<b:=mem_ball.mp ub
    have tri:=dist_triangle u c (P z)
    rw [dist_comm c (P z)] at tri
    linarith only [du,tri,pr,near,db,show b=b₀/2 from rfl,bp]
  obtain ⟨J,ctr,jlip⟩:=seeded z (sub zm.1) (hz.trans he) sB pc
  let w:=J.space base
  have wU:w∈U:=sat z ⟨zm.1,off (mem_ball.mpr (hz.trans ht))⟩ (J.space_mem_leaf base)
  have pw:P w=c:=J.inverse base
  have sw:|inner ℝ n w-inner ℝ n z|≤1/4*dist c (P z):=by
    have v:=jlip base q
    change |inner ℝ n w-inner ℝ n (J.space q)|≤1/4*dist c (P z) at v
    rwa [ctr] at v
  have wz:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference un w z
  change dist w z≤dist (P w) (P z)+_ at wz
  rw [pw,dist_comm c (P z)] at wz
  rw [dist_comm c (P z)] at sw
  have wx:dist w x≤h:=by linarith only [dist_triangle w z x,wz,sw,pr,near,dh,hp]
  let y:K:=⟨w,mem_closedBall.mpr wx,wU,pw⟩
  have same:(G y).space base=J.space base:=center y
  have equal:=(G y).equal_everywhere_of_contact J same q
  have psmall:P z∈closedBall c (b/8):=mem_closedBall.mpr (by linarith only [pr,near,db,bh])
  exact ⟨(⟨P z,psmall⟩,y),equal.trans ctr⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_regular_point_of_a_closed_leaf_saturated_part_of_the_primary_support_has_a_locally_exhaustive_embedded_tangent_product_box_of_genuine_analytic_minimal_plaques
