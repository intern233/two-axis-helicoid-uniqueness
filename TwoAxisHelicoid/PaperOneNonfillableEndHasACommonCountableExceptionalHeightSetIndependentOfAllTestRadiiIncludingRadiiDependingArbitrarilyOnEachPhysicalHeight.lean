import TwoAxisHelicoid.PaperAllDirectionalComplexHeightsOfOneActualNonfillableCollarVaryUniformlyOnCompactsAndTheirWholeHighRegularPlaneLevelsAreProperWithOneRealConjugateCoordinate
import TwoAxisHelicoid.PaperAllPhysicalHeightDirectionsShareOneNonfillableCollarWhereArbitrarilyLargeExactConjugatesReturnInfinitelyOftenOutsideEverySpatialBall
import TwoAxisHelicoid.PaperEveryClosedOuterMaterialShellOfTheCommonPhysicalHeightCollarIsCompactAndOneFiniteConjugateBoundWorksForAllDirectionsOnItsInnerSphere
import TwoAxisHelicoid.PaperACommonConjugateValueAboveTheInnerPhysicalSphereForcesEveryMarkedRegularHeightComponentToCrossTheOuterSphereEvenWhenTheEntirePlaneMeetsTheCore
import TwoAxisHelicoid.PaperAChosenOpenPhysicalExteriorWindowRetainsArbitrarilyManyBoundedDistinctExactConjugateWitnessesUnderDirectionalPerturbationsWithoutBeingConnected
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace
namespace OriginalSphereCountingCollar
theorem outside_one_common_countable_height_set_nonfillable_sphere_multiplicity_diverges_for_every_cofinal_sequence_of_radii_selected_separately_at_each_height
    {M:Set E3}(B:OriginalSphereCountingCollar M)(deep:∀m:E3,‖m‖=1 → ∀c Q D:ℝ,∃y>Q,
      {z:ℂ|z∈B.region ∧ D < ‖B.X z‖ ∧ directionalComplexHeightOnOriginalCollar B.W m z=(c:ℂ)+I*(y:ℂ)}.Infinite)
    (closed:IsClosed M)(m:ℕ→E3)(mu:∀i,‖m i‖=1)
    (d:E3)(du:‖d‖=1)(mv:Tendsto m atTop (𝓝 d)):
    ∃A:Set ℝ,A.Countable ∧ ∀c∉A,∀(R:ℕ→ℝ),Tendsto R atTop atTop → ∀n:ℕ,∀ᶠ i in atTop,
      c∈physicalLevelsWithManyCrossings (fun p:E3=>inner ℝ p (m i)) (M∩sphere 0 (R i)) n:=by
  classical
  let F:=directionalComplexHeightOnOriginalCollar B.W
  have fields(i:ℕ):=B.each_unit_direction_in_one_actual_nonfillable_collar_has_only_countably_many_exceptional_real_fibers_and_each_entire_high_plane_level_is_physically_proper closed (m i) (mu i)
  choose A ac regular using fun i=>(fields i).1
  refine ⟨⋃i,A i,countable_iUnion ac,?_⟩
  intro c outside R far n
  have get(t:ℝ):∃z∈B.region,(F d z).re=t:=by
    obtain ⟨v,inf⟩:=B.exact_fibers d du t
    obtain ⟨z,hz,eq⟩:=inf.nonempty
    exact ⟨z,hz,by change (directionalComplexHeightOnOriginalCollar B.W d z).re=t;rw [eq];simp⟩
  obtain ⟨x,hx,h0⟩:=get 0
  obtain ⟨w,hw,h1⟩:=get 1
  have ne:F d x≠F d w:=fun eq=>(by have e:=congrArg re eq;rw [h0,h1] at e;norm_num at e)
  let T:=B.bound+1
  have bd:B.bound<T:=lt_add_one _
  obtain ⟨Q,uniform⟩:=B.all_unit_normal_directions_share_one_finite_bound_for_their_true_conjugates_on_each_fixed_outer_spatial_sphere_of_the_same_collar closed bd
  obtain ⟨y,high,inf⟩:=deep d du c Q T
  have cs:ContinuousOn (fun z=>‖B.X z‖) B.region:=continuousOn_iff_continuous_domRestrict.mpr B.embedding.continuous.norm
  let O:=B.region∩{z:ℂ|T<‖B.X z‖}
  have opO:IsOpen O:=cs.isOpen_inter_preimage B.open_region isOpen_Ioi
  have infO:{z:ℂ|z∈O ∧ F d z=(c:ℂ)+I*(y:ℂ)}.Infinite:=inf.mono fun z hz=>⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩
  obtain ⟨D,occ⟩:=a_prescribed_open_window_inside_one_connected_holomorphic_collar_retains_all_finite_exact_fiber_multiplicities_with_uniformly_bounded_true_witnesses atTop B.region B.open_region B.connected_region (F d) (B.analytic_height d) O opO inter_subset_left ⟨x,hx,w,hw,ne⟩ ((c:ℂ)+I*(y:ℂ)) infO (fun i=>F (m i)) (.of_forall (fun i=>B.analytic_height (m i))) (B.directional_height_is_locally_uniform atTop m d mv) _ cs n
  filter_upwards [occ,far.eventually_gt_atTop D] with i cert large
  obtain ⟨p,ip,hit⟩:=cert
  let u:B.region→ℝ:=fun z=>(F (m i) z).re
  let v:B.region→ℝ:=fun z=>(F (m i) z).im
  have realp(j:Fin n):u ⟨p j,(hit j).1.1⟩=c:=by change (F (m i) (p j)).re=c;rw [(hit j).2.2];simp
  let q(j:Fin n):u ⁻¹' {c}:=⟨⟨p j,(hit j).1.1⟩,realp j⟩
  have iq:Injective q:=fun j k eq=>ip (congrArg (fun t:u ⁻¹' {c}=>(t.val:ℂ)) eq)
  have cu:Continuous u:=Complex.continuous_re.comp (continuousOn_iff_continuous_domRestrict.mp (B.analytic_height (m i)).continuousOn)
  apply distinct_equal_complex_height_witnesses_above_the_whole_inner_sphere_conjugate_budget_force_true_outer_sphere_crossings_even_for_levels_through_the_core (fun z:B.region=>B.X z.val) B.embedding.continuous B.embedding.injective (fun z=>B.inside _ z.property) (fun a:E3=>inner ℝ a (m i)) u v cu (fun z=>B.physical (m i) _ z.property) c T (R i) y (B.outer_physical_shell_compact closed bd (R i)) (fun z eq=>(uniform (m i) (mu i) z eq).trans_lt high) (regular i c (fun a=>outside (mem_iUnion.mpr ⟨i,a⟩))) q iq _ (fun j=>⟨(hit j).1.2,(hit j).2.1.trans large⟩)
  intro j
  change (F (m i) (p j)).im=y
  rw [(hit j).2.2];simp
end OriginalSphereCountingCollar
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.OriginalSphereCountingCollar.outside_one_common_countable_height_set_nonfillable_sphere_multiplicity_diverges_for_every_cofinal_sequence_of_radii_selected_separately_at_each_height
