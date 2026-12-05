import TwoAxisHelicoid.PaperPositiveSheetsOfEveryActualPrimaryGapLeafAdmitUniformExactHorizontalGraphDisksWithTwoSidedMultiplicativeHeightControlAtAllRegularPointsOfTheCentralFlatFace
import TwoAxisHelicoid.PaperEveryRegularLeafOfAnUnmarkedOriginalBlowdownHasARegularSpatialContactWithAnActualFlatPlaneAtMostAsFarFromTheCoreAsItsStartingHeight
import TwoAxisHelicoid.PaperEveryLeafAboveAHighestCentralFlatPlaneOfAnyUnmarkedBlowdownIsProperSimplyConnectedAndAccumulatesOnTheEntirePlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- Even if no upper face exists, each fixed low gap leaf has positive intersections arbitrarily close to the bottom on every exact regular vertical fiber. -/
theorem FirstMergerRawBlowdown.every_positive_leaf_in_a_regular_central_gap_reaches_arbitrarily_low_points_of_each_exact_vertical_fiber_over_every_regular_point_of_its_whole_bottom_plane
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){x:E3}(xr:x∈D.L\D.P)
    (pos:0 < inner ℝ x n)(gap:∀v∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n v):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    ∀z:E3,z∉D.P→H z=0→∀ε>0,∃v∈D.atlas.leaf x,P v=P z ∧ 0<H v ∧ H v<ε:=by
  intro P H
  have swap(v:E3):H v=inner ℝ v n:=real_inner_comm v n
  have above:∀v∈D.atlas.leaf x,0 < inner ℝ v n:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr pos.ne').resolve_right (fun bad=>pos.asymm (bad x (D.atlas.mem_leaf_self _)))
  have cl:closure (D.atlas.leaf x)⊆{z:E3|0≤ inner ℝ z n}:=closure_minimal (fun z hz=>(above z hz).le) (isClosed_le continuous_const (continuous_id.inner continuous_const))
  obtain ⟨c,low,fc,q,qr,qh,contact⟩:=every_regular_leaf_of_any_unmarked_original_blowdown_has_a_regular_spatial_contact_with_a_genuine_plane_at_most_as_far_from_the_core_as_its_starting_height s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr
  have cn:0≤c:=qh ▸ cl contact
  have cle:c≤ inner ℝ x n:=low.elim (fun e=>by rw [abs_of_nonneg cn,abs_of_pos pos] at e;exact e.le) (fun e=>e.le)
  have c0:c=0:=le_antisymm (le_of_not_gt (fun cp=>gap c ⟨cp,cle⟩ fc)) cn
  have count:=flat_plane_singular_countable paper_unconditional_one_sided_disk_estimate s a D.marks.shrinks D.finer D.atlas D.singular D.regular D.hits D.outside flat
  have plane:=D.atlas.one_sided_leaf_closure_contains_supporting_plane D.finer D.regular D.hits D.outside xr flat.1 (fun v hv=>(above v hv).le) (by rwa [inter_comm]) ⟨q,contact,qr.2,qh.trans c0⟩
  intro z regular height ε ep
  have hit:z∈closure (D.atlas.leaf x):=plane ⟨(swap z).symm.trans height,regular⟩
  obtain ⟨η,ρ,δ,ηp,ρp,δp,charts⟩:=D.near_each_regular_central_face_point_every_sufficiently_low_positive_primary_leaf_seed_extends_to_a_uniform_horizontal_graph_with_two_sided_multiplicative_height_control flat regular
  let d:=min η (min ρ (min δ (ε/2)))
  have dp:0<d:=lt_min ηp (lt_min ρp (lt_min δp (half_pos ep)))
  obtain ⟨v,vin,vd⟩:=Metric.mem_closure_iff.mp hit d dp
  have near:dist v z<d:=by simpa only [dist_comm] using vd
  have vp:0<H v:=by rw [swap];exact above v vin
  have small:H v<d:=by
    have ih:=abs_real_inner_le_norm n (v-z)
    rw [inner_sub_right,flat.1,one_mul,←dist_eq_norm,show inner ℝ n z=0 from height,sub_zero,abs_of_pos vp] at ih
    exact ih.trans_lt near
  have dρ:d≤ρ:=(min_le_right _ _).trans (min_le_left _ _)
  have dδ:d≤δ:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have dε:d≤ε/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have close:P z∈ball (P v) ρ:=by
    apply mem_ball.mpr
    rw [dist_eq_norm,←map_sub]
    have lim:‖P (z-v)‖≤‖z-v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1 _
    exact lim.trans_lt ((show ‖z-v‖<d by rw [←dist_eq_norm,dist_comm];exact near).trans_le dρ)
  obtain ⟨G,_,law⟩:=charts v (D.atlas.leaf_subset_regular xr vin) (near.trans_le (min_le_left _ _)) vp (small.trans_le dδ)
  let t:ball (P v) ρ:=⟨P z,close⟩
  obtain ⟨inside,proj,_,hi⟩:=law t
  have same:D.atlas.leaf v=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint v x).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) vin
  have belongs:G t∈D.atlas.leaf x:=same ▸ inside
  exact ⟨G t,belongs,proj,by rw [swap];exact above _ belongs,by linarith only [hi,small,dε]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.every_positive_leaf_in_a_regular_central_gap_reaches_arbitrarily_low_points_of_each_exact_vertical_fiber_over_every_regular_point_of_its_whole_bottom_plane

