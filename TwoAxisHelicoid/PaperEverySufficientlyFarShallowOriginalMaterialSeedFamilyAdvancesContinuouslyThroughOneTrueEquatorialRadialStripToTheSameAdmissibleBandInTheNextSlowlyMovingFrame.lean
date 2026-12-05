import TwoAxisHelicoid.PaperUniformProjectedEquatorialGraphDisksThroughAllOriginalSeedsInAFixedSphericalShellCarryArbitrarilySmallHeightsOnOneScaleIndependentRadius
import TwoAxisHelicoid.PaperJointRadialTransportOnOneEntirePhysicalShellOfTheOriginalSurfaceReachesAPrescribedLargerProjectedCylinderAndKeepsTheSeedAdmissibleInTheNextNearbyPlaneFrame
import TwoAxisHelicoid.PaperOnAnUnmarkedOriginalSurfaceEveryChoiceOfPhysicallySampledCentralPlaneNormalsVariesArbitrarilyLittleAcrossEveryUniformlyBoundedRatioOfSufficientlyLargeSpatialScales

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- One and the same macroscopic radial increment transports a whole continuous
family of seeds.  Both endpoint admission inequalities hold for the next actual
observation scale, including the change of unoriented plane. -/
theorem every_sufficiently_far_continuous_family_of_original_equatorial_seeds_has_an_actual_joint_outward_radial_transport_which_can_be_restarted_in_the_next_sampled_plane_frame
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3}(choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    {T:Type*}[TopologicalSpace T]:
    let X:=coordinateToEuclidean ∘ s.position
    ∃d>0,d≤1/64 ∧ ∃δ>0,∀a∈Ioo (0:ℝ) δ,∀base:C(T,s.carrier),
      let h:=d/32
      let k:=1+d/8
      let Y:=fun p:s.carrier=>a • X p
      let P:=concentrationPlaneProjection (choice.1 a)
      let v:=fun y:T=>P (Y (base y))
      (∀y,‖Y (base y)‖∈Icc 1 (1+h) ∧ |inner ℝ (Y (base y)) (u a)|≤h) →
      ∃G:C(unitInterval×T,s.carrier),(∀y,G (0,y)=base y) ∧
        (∀(t:unitInterval)(y:T),P (Y (G (t,y)))=AffineMap.lineMap (v y) ((k/‖v y‖) • v y) (t:ℝ) ∧
          G (t,y)∈OriginalProjectionChartRegion (P ∘ Y) ∧ dist (Y (G (t,y))) (Y (base y))<5*d ∧
          |inner ℝ (Y (G (t,y))) (u a)-inner ℝ (Y (base y)) (u a)|≤(h/32)*d) ∧
        ∀y,(‖(a/k) • X (G (1,y))‖∈Icc 1 (1+h)) ∧
          |inner ℝ ((a/k) • X (G (1,y))) (u (a/k))|≤h := by
  intro X
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  obtain ⟨d,dp,ds,disks⟩:=all_far_original_material_seeds_in_one_fixed_spherical_shell_and_equatorial_cone_carry_true_continuous_graph_disks_of_one_fixed_relative_radius_with_arbitrarily_small_lipschitz_height s normal choice
  let h:=d/32
  let k:=1+d/8
  have hp:0<h:=by dsimp [h];positivity
  have kp:0<k:=by dsimp [k];positivity
  have k1:1<k:=by dsimp [k];linarith
  have k2:k≤2:=by dsimp [k];linarith
  obtain ⟨δ,δp,graphs⟩:=disks (h/32) (by positivity)
  obtain ⟨δ',δp',slow⟩:=any_two_real_material_central_plane_normal_choices_are_uniformly_close_up_to_sign_across_every_compact_ratio_band_at_all_sufficiently_large_observation_scales s normal choice choice (lo:=1/2) (hi:=1) (ε:=h*d/32) (by norm_num) (by positivity)
  refine ⟨d,dp,ds,min δ δ',lt_min δp δp',?_⟩
  intro a ab base _ _ Y P v seeds
  have ap:0<a:=ab.1
  have ratio:(a/k)/a=k⁻¹:=by field_simp
  have lower:1/2≤k⁻¹:=by rw [←one_div,le_div_iff₀ kp];linarith
  have upper:k⁻¹≤1:=by rw [←one_div,div_le_iff₀ kp];linarith
  have near:=slow a ⟨ap,ab.2.trans_le (min_le_right _ _)⟩ (a/k) (div_pos ap kp) (ratio ▸ ⟨lower,upper⟩)
  have yc:Continuous Y:=(continuous_const (y:=a)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  obtain ⟨G,start,law,last⟩:=one_joint_radial_transport_of_a_whole_family_of_shallow_material_disks_returns_every_endpoint_to_the_same_normalized_spherical_shell_and_angular_band_for_the_next_nearby_frame Y yc (choice.1 a) base base.continuous dp ds near seeds (fun y=>graphs a ⟨ap,ab.2.trans_le (min_le_left _ _)⟩ (base y) ⟨(seeds y).1.1,(seeds y).1.2.trans (by change 1+d/32≤(3/2:ℝ);linarith)⟩ ((seeds y).2.trans (by change d/32≤d;linarith)))
  refine ⟨G,start,law,?_⟩
  intro y
  have re:(a/k) • X (G (1,y))=k⁻¹ • Y (G (1,y)):=by
    change (a/k) • X (G (1,y))=k⁻¹ • (a • X (G (1,y)));rw [smul_smul,div_eq_inv_mul]
  rw [re]
  exact last y

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_far_continuous_family_of_original_equatorial_seeds_has_an_actual_joint_outward_radial_transport_which_can_be_restarted_in_the_next_sampled_plane_frame
