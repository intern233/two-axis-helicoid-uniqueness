import TwoAxisHelicoid.PaperInfinitelyManyDistinctComponentsOfOneRegularPhysicalHeightLevelWithWitnessesOutsideAnOuterSphereForceAnActualLocalMinimumOfRadiusStrictlyBeyondThatSphere
import TwoAxisHelicoid.PaperEveryClosedOuterMaterialShellOfTheCommonPhysicalHeightCollarIsCompactAndOneFiniteConjugateBoundWorksForAllDirectionsOnItsInnerSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace
namespace OriginalSphereCountingCollar
theorem every_generic_level_of_a_nonfillable_original_height_collar_has_a_true_material_radius_minimum_arbitrarily_far_out_on_its_whole_height_level
    {M:Set E3}(B:OriginalSphereCountingCollar M)(closed:IsClosed M)(m:E3)(unit:‖m‖=1)
    (deep:∀c D:ℝ,∃y:ℝ,{z:ℂ|z∈B.region ∧ D<‖B.X z‖ ∧ directionalComplexHeightOnOriginalCollar B.W m z=(c:ℂ)+I*(y:ℂ)}.Infinite):
    ∃A:Set ℝ,A.Countable ∧ ∀c∉A,∀T:ℝ,∃p∈M,T<‖p‖ ∧ inner ℝ p m=c ∧
      ∃ε>0,∀w∈M,inner ℝ w m=c → dist w p<ε → ‖p‖≤‖w‖:=by
  classical
  let F:=directionalComplexHeightOnOriginalCollar B.W m
  let u(z:B.region):ℝ:=(F z.val).re
  let v(z:B.region):ℝ:=(F z.val).im
  have cu:Continuous u:=Complex.continuous_re.comp (continuousOn_iff_continuous_domRestrict.mp (B.analytic_height m).continuousOn)
  obtain ⟨A,ac,reg⟩:=(B.each_unit_direction_in_one_actual_nonfillable_collar_has_only_countably_many_exceptional_real_fibers_and_each_entire_high_plane_level_is_physically_proper closed m unit).1
  refine ⟨A,ac,?_⟩
  intro c good T
  let L:=u ⁻¹' {c}
  let X(p:L):=B.X p.val.val
  let r(p:L):=‖X p‖
  let D:=max T B.bound+1
  have bd:B.bound<D:=lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have td:T<D:=lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have ex:IsEmbedding X:=B.embedding.comp IsEmbedding.subtypeVal
  have cr:Continuous r:=ex.continuous.norm
  have shell(R:ℝ):IsCompact {p:L|D≤r p ∧ r p≤R}:=(isClosed_singleton.preimage cu).isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (B.outer_physical_shell_compact closed bd R)
  have op(p:L):IsOpen (connectedComponent p):=by
    apply (regular_component_locally_path_connected p ?_).1
    intro z _
    obtain ⟨e,es,_⟩:=pair_coordinates_restrict_to_level u v z (reg c good z)
    exact ⟨e,es⟩
  obtain ⟨y,inf⟩:=deep c D
  let E:={z:ℂ|z∈B.region ∧ D<‖B.X z‖ ∧ F z=(c:ℂ)+I*(y:ℂ)}
  let j(z:E):L:=⟨⟨z.val,z.property.1⟩,by change (F z.val).re=c;rw [z.property.2.2];simp⟩
  have ij:Injective j:=fun _ _ eq=>Subtype.ext (congrArg (fun z:L=>(z.val.val:ℂ)) eq)
  have im:(range j).Infinite:=by
    let _ :Infinite E:=Set.infinite_coe_iff.mpr inf
    exact Set.infinite_range_of_injective ij
  have same(z:E):v (j z).val=y:=by change (F z.val).im=y;rw [z.property.2.2];simp
  have sep:Set.InjOn connectedComponent (range j):=by
    rintro _ ⟨x,rfl⟩ _ ⟨z,rfl⟩ eq
    have mem:j z∈connectedComponent (j x):=eq ▸ mem_connectedComponent
    have coord:=(real_conjugate_embeds_regular_component u v (j x) (fun q _=>reg c good q)).1
    have both:(⟨j x,mem_connectedComponent⟩:connectedComponent (j x))=⟨j z,mem⟩:=coord.injective ((same x).trans (same z).symm)
    exact congrArg Subtype.val both
  obtain ⟨q,far,mn⟩:=infinitely_many_distinct_components_of_a_regular_material_level_represented_outside_a_compact_sphere_force_a_local_minimum_of_the_true_radius_strictly_outside_that_sphere r cr D shell op (range j) im (by rintro _ ⟨z,rfl⟩;exact z.property.2.1) sep
  have phys(p:L):inner ℝ (X p) m=c:=(B.physical m _ p.val.property).symm.trans p.property
  have near:{z:L|r q≤r z}∈𝓝 q:=mn
  rw [ex.isInducing.nhds_eq_comap] at near
  obtain ⟨O,nb,agree⟩:=Filter.mem_comap.mp near
  have extnb:{w:E3|B.bound<‖w‖}∈𝓝 (X q):=(isOpen_lt continuous_const continuous_norm).mem_nhds (bd.trans far)
  obtain ⟨ε,ep,inside⟩:=Metric.mem_nhds_iff.mp (inter_mem nb extnb)
  refine ⟨X q,B.inside _ q.val.property,td.trans far,phys q,ε,ep,?_⟩
  intro w wm wc dist
  have wo:=inside (mem_ball.mpr dist)
  obtain ⟨z,iz,eq⟩:=B.outer w wm wo.2
  have realz:u ⟨z,iz⟩=c:=by change (F z).re=c;exact (B.physical m z iz).trans (eq ▸ wc)
  let k:L:=⟨⟨z,iz⟩,realz⟩
  have xk:X k=w:=eq
  have kg:k∈X ⁻¹' O:=by change X k∈O;rw [xk];exact wo.1
  have le:‖X q‖≤‖X k‖:=agree kg
  rwa [xk] at le
end OriginalSphereCountingCollar
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.OriginalSphereCountingCollar.every_generic_level_of_a_nonfillable_original_height_collar_has_a_true_material_radius_minimum_arbitrarily_far_out_on_its_whole_height_level
