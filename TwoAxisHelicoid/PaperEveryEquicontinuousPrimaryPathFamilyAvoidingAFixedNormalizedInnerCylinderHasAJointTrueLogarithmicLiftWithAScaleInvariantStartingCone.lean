import TwoAxisHelicoid.PaperAllExteriorPathLiftsRemainOnTheSameTruePrimaryLeafWhenTheNormalizedPathIsAllowedAnyFixedAmountOfInwardRadialTravel
import TwoAxisHelicoid.PaperTheTrueTangentPlanesOfEverySufficientlyShallowExteriorPrimaryLeafOnAnActualFirstMergerHaveQuarterTiltRelativeToTheActualFlatLevel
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
theorem every_equicontinuous_family_of_primary_paths_above_a_fixed_normalized_inner_radius_lifts_jointly_from_a_scale_invariant_cone
    {T:Type*}[TopologicalSpace T]{s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|){σ:ℝ}(sp:0<σ):
    ∃B>0,∃ρ>0,∀τ>0,∃A≥(1:ℝ),∃d>0,∀β:C(unitInterval×T,ℂ),
    (∀z,β (0,z)=1) → (∀t z,σ≤‖β (t,z)‖) →
    (∀z,∀t u:unitInterval,dist t u<τ → dist (β (t,z)) (β (u,z))<ρ) →
    ∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) → inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
    ∃G:C(unitInterval×T,E3),(∀z,G (0,z)=y) ∧ (∀z,(∀t,β (t,z)=1) → ∀t,G (t,z)=y) ∧ ∀t z,G (t,z)∈D.atlas.leaf y ∧
      P (G (t,z))=β (t,z)*P y ∧ inner ℝ (G (t,z)) n≤A*inner ℝ y n := by
  classical
  obtain ⟨R,rp,ρ,ρp,lifts⟩:=one_time_modulus_controls_the_multiplicative_height_of_normalized_primary_path_lifts_above_any_fixed_positive_inner_radius D flat P pn split sp
  obtain ⟨S,_,κ,κp,quarter⟩:=in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level D flat
  let B:=max R (S/σ)
  refine ⟨B,rp.trans_le (le_max_left _ _),ρ,ρp,?_⟩
  intro τ τp
  obtain ⟨A,a1,δ,dp,lift⟩:=lifts τ τp
  have ap:0<A:=zero_lt_one.trans_le a1
  let d:=min δ ((κ*σ)/A)
  refine ⟨A,a1,d,lt_min dp (div_pos (mul_pos κp sp) ap),?_⟩
  intro β base exterior modulus y yr far nonflat yh
  let h:=fun v:E3=>inner ℝ v n
  have small:A*h y<κ*(σ*‖P y‖):=by
    have low:=yh.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right δ ((κ*σ)/A)) (norm_nonneg (P y)))
    have swap:((κ*σ)/A)*‖P y‖=κ*(σ*‖P y‖)/A:=by ring
    rw [swap] at low
    simpa only [mul_comm A] using (lt_div_iff₀ ap).mp low
  have positive:∀v∈D.atlas.leaf y,0<h v:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr yh.1.ne').resolve_right (fun bad=>yh.1.asymm (bad y (D.atlas.mem_leaf_self _)))
  obtain ⟨nc,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun p:s.carrier=>ν (coordinateToEuclidean (s.position p))
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat yr nonflat
  let L:=IntrinsicBlowdownLeaf D.atlas y
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeaf_hausdorff yr
  let X:=IntrinsicBlowdownLeaf.position (A:=D.atlas) (x:=y)
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer yr (fun v hv=>D.regular v hv.2) D.hits N nc nu no single
  have projC:Continuous (fun q:L=>P (X q)):=P.continuous.comp emb.continuous
  have hC:Continuous (fun q:L=>h (X q)):=emb.continuous.inner continuous_const
  let V:Set L:={q | S<‖P (X q)‖ ∧ 0<h (X q) ∧ h (X q)<κ*‖P (X q)‖}
  have op:IsOpen V:=(isOpen_lt continuous_const projC.norm).inter ((isOpen_lt continuous_const hC).inter (isOpen_lt hC (continuous_const.mul projC.norm)))
  have loc:IsLocalHomeomorphOn (fun q:L=>P (X q)) V:=by
    apply D.atlas.intrinsic_transverse_projection_locally_homeomorphic yr
    intro q qv v vt kill
    let u:=coordinateToEuclidean v
    have lo:‖u‖≤|inner ℝ u n|:=by simpa only [show P u=0 from kill,norm_zero,zero_add] using split u
    have hi:=quarter (X q) (D.atlas.leaf_subset_regular yr q.mem_leaf) (qv.1.trans_le (pn _)) (by
      change |h (X q)|<_
      rw [abs_of_pos qv.2.1]
      exact qv.2.2.trans_le (mul_le_mul_of_nonneg_left (pn _) κp.le)) v vt
    have uz:‖u‖=0:=by linarith only [lo,show |inner ℝ u n|≤‖u‖/4 from hi,norm_nonneg u]
    simpa only [u,surfaceCartesian_toEuclidean,map_zero] using congrArg surfaceCartesianEquiv (norm_eq_zero.mp uz)
  let b:C(unitInterval×T,ℂ):=⟨fun u=>β u*P y,β.continuous.mul continuous_const⟩
  let p:L:=⟨y,D.atlas.mem_leaf_self y⟩
  obtain ⟨G,start,all⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family (fun q:L=>P (X q)) op loc b (fun _=>p) continuous_const (fun _ _ q=>h (X q)≤A*h y) (by
    intro z
    let f:C(unitInterval,ℂ):=⟨fun t=>β (t,z),β.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have large:R<‖P y‖:=(le_max_left _ _).trans_lt far
    have low:h y<δ*‖P y‖:=yh.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
    obtain ⟨g,g0,along⟩:=lift f (base z) (fun t=>exterior t z) (modulus z) y yr large ⟨yh.1,low⟩
    let g'(t:unitInterval):L:=⟨g t,(along t).1⟩
    have cg:Continuous g':=emb.continuous_iff.mpr g.continuous
    refine ⟨⟨g',cg⟩,IntrinsicBlowdownLeaf.ext g0,?_⟩
    intro t
    have wide:σ*‖P y‖≤‖P (g t)‖:=by rw [(along t).2.1,norm_mul];exact mul_le_mul_of_nonneg_right (show σ≤‖f t‖ from exterior t z) (norm_nonneg _)
    have far':S<σ*‖P y‖:=by simpa only [mul_comm σ] using (div_lt_iff₀ sp).mp ((le_max_right _ _).trans_lt far)
    exact ⟨⟨far'.trans_le wide,positive _ (along t).1,((along t).2.2.trans_lt small).trans_le (mul_le_mul_of_nonneg_left wide κp.le)⟩,(along t).2.1,(along t).2.2⟩)
  refine ⟨⟨fun u=>X (G u),emb.continuous.comp G.continuous⟩,fun z=>congrArg X (start z),?_,fun t z=>⟨(G (t,z)).mem_leaf,(all t z).2.1,(all t z).2.2⟩⟩
  intro z still t
  let curve:C(unitInterval,L):=⟨fun i=>G (i,z),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have eq:=one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space (fun q:L=>P (X q)) loc curve (ContinuousMap.const _ p) (fun i=>(all i z).1) (fun i=>by change P (X (G (i,z)))=P y;rw [(all i z).2.1];change β (i,z)*P y=P y;rw [still,one_mul]) 0 (start z)
  exact congrArg X (eq t)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_equicontinuous_family_of_primary_paths_above_a_fixed_normalized_inner_radius_lifts_jointly_from_a_scale_invariant_cone
