import TwoAxisHelicoid.PaperEveryNormalizedExteriorProjectionPathLiftsOnTheSamePositivePrimaryLeafWithOneMultiplicativeHeightBoundSimultaneouslyOnAllSufficientlyLargeCylinders
import TwoAxisHelicoid.PaperFarAboveTheProjectionCylinderTheEntireNonflatRegularFirstMergerSupportHasLocallyInjectiveProjectionAtAllPointsInABoundedHeightWindowWithoutBoundingAnyLeaf
import TwoAxisHelicoid.PaperInjectivityOnANeighborhoodInARealTwoDimensionalTopologicalPlaneProducesAnActualOpenPartialProjectionHomeomorphismAtTheMarkedPoint
import TwoAxisHelicoid.PaperOneRegularPhysicalLiftForcesUniquenessOnTheEntireConnectedParameterSet
import TwoAxisHelicoid.PaperArbitraryPointwiseChosenControlledLiftsGlueIntoOneOriginalMaterialFamily
set_option maxHeartbeats 1200000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- All independent path lifts on an exterior logarithmic rectangle can be
chosen jointly continuously, uniformly in the physical starting radius. -/
theorem every_time_equicontinuous_family_of_normalized_exterior_paths_has_one_jointly_continuous_family_of_actual_lifts_on_the_same_primary_gap_leaf_at_all_far_physical_radii
    {T:Type*}[TopologicalSpace T]{s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|){c:ℝ}(cp:0<c)
    (gap:∀h∈Ioo (0:ℝ) c,¬IsFlatBlowdownPlane D.atlas n h):
    ∃B>0,∃ρ>0,∀τ>0,∃A≥(1:ℝ),∃d>0,∀β:C(unitInterval×T,ℂ),
    (∀z,β (0,z)=1) → (∀t z,1≤‖β (t,z)‖) →
    (∀z,∀t u:unitInterval,dist t u<τ → dist (β (t,z)) (β (u,z))<ρ) →
    ∀y∈D.L\D.P,B<‖P y‖ → inner ℝ y n∈Ioo (0:ℝ) d →
    ∃G:C(unitInterval×T,E3),(∀z,G (0,z)=y) ∧ (∀z,(∀t,β (t,z)=1) → ∀t,G (t,z)=y) ∧ ∀t z,G (t,z)∈D.atlas.leaf y ∧
      P (G (t,z))=β (t,z)*P y ∧ inner ℝ (G (t,z)) n≤A*inner ℝ y n := by
  classical
  obtain ⟨R,rp,ρ,ρp,lifts⟩:=one_time_modulus_gives_the_same_multiplicative_height_control_for_all_normalized_exterior_paths_on_all_sufficiently_large_primary_cylinders D flat P pn split
  obtain ⟨S,_,localOne⟩:=far_enough_from_the_axis_the_horizontal_projection_is_injective_on_a_spatial_neighborhood_of_every_bounded_nonflat_height_point_of_a_first_merger_support D flat normal P pn split cp
  let B:=max R S
  refine ⟨B,rp.trans_le (le_max_left _ _),ρ,ρp,?_⟩
  intro τ τp
  obtain ⟨A,a1,δ,dp,lift⟩:=lifts τ τp
  have ap:0<A:=zero_lt_one.trans_le a1
  let d:=min (δ*R) (c/A)
  refine ⟨A,a1,d,lt_min (mul_pos dp rp) (div_pos cp ap),?_⟩
  intro β base exterior modulus y yr far yh
  let h:=fun v:E3=>inner ℝ v n
  have small:A*h y<c:=by simpa only [mul_comm A] using (lt_div_iff₀ ap).mp (yh.2.trans_le (min_le_right (δ*R) (c/A)))
  have below:h y<c:=((by simpa only [one_mul] using mul_le_mul_of_nonneg_right a1 yh.1.le : h y≤A*h y)).trans_lt small
  have nonflat:=gap (h y) ⟨yh.1,below⟩
  have positive:∀v∈D.atlas.leaf y,0<h v:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr yh.1.ne').resolve_right (fun bad=>yh.1.asymm (bad y (D.atlas.mem_leaf_self _)))
  obtain ⟨nc,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun p:s.carrier=>ν (coordinateToEuclidean (s.position p))
  obtain ⟨single,_,⟨F⟩⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat yr nonflat
  let L:=IntrinsicBlowdownLeaf D.atlas y
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeaf_hausdorff yr
  let X:=IntrinsicBlowdownLeaf.position (A:=D.atlas) (x:=y)
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer yr (fun v hv=>D.regular v hv.2) D.hits N nc nu no single
  have projC:Continuous (fun q:L=>P (X q)):=P.continuous.comp emb.continuous
  have hC:Continuous (fun q:L=>h (X q)):=emb.continuous.inner continuous_const
  let V:Set L:={q | S<‖P (X q)‖ ∧ h (X q)∈Ioo (0:ℝ) c}
  have op:IsOpen V:=(isOpen_lt continuous_const projC.norm).inter (hC.isOpen_preimage _ isOpen_Ioo)
  have loc:IsLocalHomeomorphOn (fun q:L=>P (X q)) V:=by
    apply IsLocalHomeomorphOn.mk
    intro q qv
    obtain ⟨U,un,inj⟩:=localOne (X q) (D.atlas.leaf_subset_regular yr q.mem_leaf) qv.1 (by change |h (X q)|≤c;rw [abs_of_pos qv.2.1];exact qv.2.2.le) (gap _ qv.2)
    apply neighborhood_injectivity_of_a_continuous_projection_on_a_topological_plane_supplies_its_genuine_local_inverse F _ projC q
    refine ⟨X ⁻¹' U,emb.continuous.continuousAt.preimage_mem_nhds un,?_⟩
    intro p pu v vu eq
    exact IntrinsicBlowdownLeaf.ext (inj ⟨pu,(D.atlas.leaf_subset_regular yr p.mem_leaf).1⟩ ⟨vu,(D.atlas.leaf_subset_regular yr v.mem_leaf).1⟩ eq)
  let b:C(unitInterval×T,ℂ):=⟨fun u=>β u*P y,β.continuous.mul continuous_const⟩
  let p:L:=⟨y,D.atlas.mem_leaf_self y⟩
  obtain ⟨G,start,all⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family (fun q:L=>P (X q)) op loc b (fun _=>p) continuous_const (fun _ _ q=>h (X q)≤A*h y) (by
    intro z
    let f:C(unitInterval,ℂ):=⟨fun t=>β (t,z),β.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have large:R<‖P y‖:=(le_max_left _ _).trans_lt far
    have low:h y<δ*‖P y‖:=(yh.2.trans_le (min_le_left _ _)).trans (mul_lt_mul_of_pos_left large dp)
    obtain ⟨g,g0,along⟩:=lift f (base z) (fun t=>exterior t z) (modulus z) y yr large ⟨yh.1,low⟩
    let g'(t:unitInterval):L:=⟨g t,(along t).1⟩
    have cg:Continuous g':=emb.continuous_iff.mpr g.continuous
    refine ⟨⟨g',cg⟩,IntrinsicBlowdownLeaf.ext g0,?_⟩
    intro t
    have wide:‖P y‖≤‖P (g t)‖:=by rw [(along t).2.1,norm_mul];simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1≤‖f t‖ from exterior t z) (norm_nonneg (P y))
    exact ⟨⟨((le_max_right _ _).trans_lt far).trans_le wide,positive _ (along t).1,(along t).2.2.trans_lt small⟩,(along t).2.1,(along t).2.2⟩)
  refine ⟨⟨fun u=>X (G u),emb.continuous.comp G.continuous⟩,fun z=>congrArg X (start z),?_,fun t z=>⟨(G (t,z)).mem_leaf,(all t z).2.1,(all t z).2.2⟩⟩
  intro z still t
  let curve:C(unitInterval,L):=⟨fun i=>G (i,z),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have eq:=one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space (fun q:L=>P (X q)) loc curve (ContinuousMap.const _ p) (fun i=>(all i z).1) (fun i=>by change P (X (G (i,z)))=P y;rw [(all i z).2.1];change β (i,z)*P y=P y;rw [still,one_mul]) 0 (start z)
  exact congrArg X (eq t)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_time_equicontinuous_family_of_normalized_exterior_paths_has_one_jointly_continuous_family_of_actual_lifts_on_the_same_primary_gap_leaf_at_all_far_physical_radii
