import TwoAxisHelicoid.PaperAllDirectionalComplexHeightsOfOneActualNonfillableCollarVaryUniformlyOnCompactsAndTheirWholeHighRegularPlaneLevelsAreProperWithOneRealConjugateCoordinate
import TwoAxisHelicoid.PaperOnOneProperRegularPlaneSectionDistinctBoundedWitnessesWithACommonTrueConjugateValueForceDistinctMaterialCrossingsOfEverySphereBeyondThem
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace
namespace OriginalSphereCountingCollar
theorem convergence_of_the_physical_directions_with_no_rate_suffices_for_diverging_actual_sphere_multiplicity_at_each_generic_high_level_of_one_nonfillable_collar
    {M:Set E3}(B:OriginalSphereCountingCollar M)(closed:IsClosed M)(m:ℕ→E3)(mu:∀i,‖m i‖=1)
    (d:E3)(du:‖d‖=1)(mv:Tendsto m atTop (𝓝 d))(R:ℕ→ℝ)(far:Tendsto R atTop atTop):
    ∃A:Set ℝ,A.Countable ∧ ∀c∉A,B.bound < c → ∀n:ℕ,∀ᶠ i in atTop,
      c∈physicalLevelsWithManyCrossings (fun p:E3=>inner ℝ p (m i)) (M∩sphere 0 (R i)) n:=by
  classical
  let F:=directionalComplexHeightOnOriginalCollar B.W
  have fields(i:ℕ):=B.each_unit_direction_in_one_actual_nonfillable_collar_has_only_countably_many_exceptional_real_fibers_and_each_entire_high_plane_level_is_physically_proper closed (m i) (mu i)
  choose A ac regular using fun i=>(fields i).1
  refine ⟨⋃i,A i,countable_iUnion ac,?_⟩
  intro c outside high n
  have get(t:ℝ):∃z∈B.region,(F d z).re=t:=by
    obtain ⟨v,inf⟩:=B.exact_fibers d du t
    obtain ⟨z,hz,eq⟩:=inf.nonempty
    exact ⟨z,hz,by change (directionalComplexHeightOnOriginalCollar B.W d z).re=t;rw [eq];simp⟩
  obtain ⟨x,hx,h0⟩:=get 0
  obtain ⟨w,hw,h1⟩:=get 1
  have ne:F d x≠F d w:=fun eq=>(by have e:=congrArg re eq;rw [h0,h1] at e;norm_num at e)
  obtain ⟨y,inf⟩:=B.exact_fibers d du c
  have cs:ContinuousOn (fun z=>‖B.X z‖) B.region:=continuousOn_iff_continuous_domRestrict.mpr B.embedding.continuous.norm
  obtain ⟨D,occ⟩:=a_holomorphic_exact_fiber_of_infinite_multiplicity_forces_eventually_arbitrarily_many_distinct_bounded_material_witnesses_under_locally_uniform_perturbations atTop B.region B.open_region B.connected_region (F d) (B.analytic_height d) ⟨x,hx,w,hw,ne⟩ ((c:ℂ)+I*(y:ℂ)) inf (fun i=>F (m i)) (.of_forall (fun i=>B.analytic_height (m i))) (B.directional_height_is_locally_uniform atTop m d mv) _ cs n
  filter_upwards [occ,far.eventually_gt_atTop D] with i cert large
  obtain ⟨p,ip,hit⟩:=cert
  let u:B.region→ℝ:=fun z=>(F (m i) z).re
  let v:B.region→ℝ:=fun z=>(F (m i) z).im
  have realp(j:Fin n):u ⟨p j,(hit j).1⟩=c:=by change (F (m i) (p j)).re=c;rw [(hit j).2.2];simp
  let q(j:Fin n):u ⁻¹' {c}:=⟨⟨p j,(hit j).1⟩,realp j⟩
  have iq:Injective q:=fun j k eq=>ip (congrArg (fun t:u ⁻¹' {c}=>(t.val:ℂ)) eq)
  apply distinct_material_witnesses_at_one_regular_complex_height_in_a_proper_whole_plane_level_force_distinct_actual_sphere_crossings_at_every_radius_larger_than_the_witnesses (fun z:B.region=>B.X z.val) B.embedding.injective (fun z=>B.inside _ z.property) (fun a:E3=>inner ℝ a (m i)) u v (fun z=>B.physical (m i) _ z.property) c ((fields i).2 c high) (regular i c (fun a=>outside (mem_iUnion.mpr ⟨i,a⟩))) q iq y (R i) _ (fun j=>(hit j).2.1.trans large)
  intro j
  change (F (m i) (p j)).im=y
  rw [(hit j).2.2];simp
end OriginalSphereCountingCollar
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.OriginalSphereCountingCollar.convergence_of_the_physical_directions_with_no_rate_suffices_for_diverging_actual_sphere_multiplicity_at_each_generic_high_level_of_one_nonfillable_collar
