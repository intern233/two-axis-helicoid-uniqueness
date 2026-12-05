import TwoAxisHelicoid.PaperAllNormalizedExteriorPathFamiliesLiftJointlyThroughEverySufficientlyShallowPositiveNonflatPrimarySeedWithAHeightThresholdProportionalToItsExactStartingRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone
    {T:Type*}[TopologicalSpace T][PreconnectedSpace T]{s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (P:E3→L[ℝ]ℂ)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|):
    ∃B>0,∃d>0,∀y∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) → ∀f g:C(T,E3),
      (∀t,f t∈D.atlas.leaf y) → (∀t,g t∈D.atlas.leaf y) →
      (∀t,B<‖f t‖ ∧ |inner ℝ (f t) n|<d*‖f t‖) →
      (∀t,P (f t)=P (g t)) → ∀t₀,f t₀=g t₀ → ∀t,f t=g t := by
  obtain ⟨B,bp,d,dp,quarter⟩:=in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level D flat
  refine ⟨B,bp,d,dp,?_⟩
  intro y yr nf f g fl gl shallow proj t₀ start
  obtain ⟨nc,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun p:s.carrier=>ν (coordinateToEuclidean (s.position p))
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat yr nf
  let M:=IntrinsicBlowdownLeaf D.atlas y
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeaf_hausdorff yr
  let X:=IntrinsicBlowdownLeaf.position (A:=D.atlas) (x:=y)
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer yr (fun q hq=>D.regular q hq.2) D.hits N nc nu no single
  let V:Set M:={q | B<‖X q‖ ∧ |inner ℝ (X q) n|<d*‖X q‖}
  have loc:IsLocalHomeomorphOn (fun q:M=>P (X q)) V:=by
    apply D.atlas.intrinsic_transverse_projection_locally_homeomorphic yr
    intro q qv v vt kill
    let u:=coordinateToEuclidean v
    have lo:‖u‖≤|inner ℝ u n|:=by simpa only [show P u=0 from kill,norm_zero,zero_add] using split u
    have hi:=quarter (X q) (D.atlas.leaf_subset_regular yr q.mem_leaf) qv.1 qv.2 v vt
    have uz:‖u‖=0:=by linarith only [lo,show |inner ℝ u n|≤‖u‖/4 from hi,norm_nonneg u]
    simpa only [u,surfaceCartesian_toEuclidean,map_zero] using congrArg surfaceCartesianEquiv (norm_eq_zero.mp uz)
  let f':C(T,M):=⟨fun t=>⟨f t,fl t⟩,emb.continuous_iff.mpr f.continuous⟩
  let g':C(T,M):=⟨fun t=>⟨g t,gl t⟩,emb.continuous_iff.mpr g.continuous⟩
  exact fun t=>congrArg X (one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space _ loc f' g' shallow proj t₀ (IntrinsicBlowdownLeaf.ext start) t)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone
