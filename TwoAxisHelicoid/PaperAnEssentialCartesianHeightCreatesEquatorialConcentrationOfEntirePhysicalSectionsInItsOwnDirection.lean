import TwoAxisHelicoid.PaperCountingWholeLevelComponentsInPhysicalSetsIsInvariantUnderSpaceIsometries
import TwoAxisHelicoid.PaperAnEssentialTrueHeightHasUnboundedHorizontalComponentMultiplicityAtOneEquatorialPointOfEveryActualBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- Every essential Cartesian height produces unbounded counts of distinct
global components of its own physical level at one point of its own unit
equator, on every specified blowdown and its original filter. -/
theorem an_essential_actual_cartesian_height_forces_unbounded_component_multiplicity_on_its_own_equator_at_all_scales
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(k:Fin 3):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    (¬MeromorphicAt (fun z=>immersionComplexCoefficient Y z k) 0)→
    ∃B:Set ℝ,B.Countable ∧ ∃D:ℝ,∀c:ℝ,D < |c|→c∉B→
    let L:={p:M|(p:E3) k=c}
    ∀(a:ℕ→ℝ), (∀i,0<a i)→Tendsto a atTop (𝓝 0)→∀l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop→
    ∃x:E3,‖x‖=1 ∧ x k=0 ∧ ∀U∈𝓝 x,
    Tendsto (fun i=>(connectedComponent '' {p:L|‖(p.val:E3)‖=(a i)⁻¹ ∧ a i • (p.val:E3)∈U}).ncard) (l:Filter ℕ) atTop:=by
  let _:=S
  intro E he Y essential
  obtain ⟨R,slot⟩:=every_real_cartesian_coordinate_is_exactly_vertical_after_a_linear_isometry k
  let P:=R '' M
  obtain ⟨hp,N',T,n',t',D,hD,space⟩:=any_orthogonal_change_of_spatial_coordinates_carries_the_given_induced_puncture_with_its_actual_parametrization raw normal hS R E he
  let _:=T
  let Z:=(fun x:P=>WithLp.ofLp (x:E3)) ∘ D.coord.symm
  have same:(fun z:ℂ=>Z z 2)=(fun z=>Y z k):=by
    funext z
    exact (congrArg (fun x:E3=>x 2) (space z)).trans (slot _)
  have ne:¬MeromorphicAt (fun z=>immersionComplexCoefficient Z z 2) 0:=by
    change ¬MeromorphicAt (scalarComplexCoefficient (fun z=>Z z 2)) 0
    rw [same]
    exact essential
  obtain ⟨F,fct,b,high⟩:=an_essential_actual_height_has_a_single_equatorial_point_of_unbounded_distinct_component_count_on_every_original_blowdown hp n' t' D hD ne
  refine ⟨F,fct,b,?_⟩
  intro c large outside L a ap shr l finer
  let L':={p:P|(p:E3) 2=c}
  obtain ⟨e,ep⟩:=the_original_directional_level_and_the_normalized_horizontal_level_are_actual_homeomorphic_spaces M R k slot c
  obtain ⟨y,yn,zy,seen⟩:=high c large outside a ap shr l finer
  let x:=R.symm y
  have xy:R x=y:=R.apply_symm_apply y
  refine ⟨x,(R.symm.norm_map y).trans yn,(slot x).symm.trans ((congrArg (fun v:E3=>v 2) xy).trans zy),?_⟩
  intro U hu
  let V:=R.symm ⁻¹' U
  have near:V∈𝓝 y:=R.symm.continuous.continuousAt hu
  have changeSamples(i:ℕ):
      {v:L'|‖(v.val:E3)‖=(a i)⁻¹ ∧ a i • (v.val:E3)∈V} =
      e '' {p:L|‖(p.val:E3)‖=(a i)⁻¹ ∧ a i • (p.val:E3)∈U}:=by
    ext v
    obtain ⟨q,rfl⟩:=e.surjective v
    rw [e.injective.mem_set_image]
    change (‖((e q).val:E3)‖=_ ∧ R.symm (a i • ((e q).val:E3))∈U) ↔ _
    rw [ep q,R.norm_map,map_smul,R.symm_apply_apply]
    rfl
  have equal: (fun i=>(connectedComponent '' {v:L'|‖(v.val:E3)‖=(a i)⁻¹ ∧ a i • (v.val:E3)∈V}).ncard) =
      (fun i=>(connectedComponent '' {p:L|‖(p.val:E3)‖=(a i)⁻¹ ∧ a i • (p.val:E3)∈U}).ncard):=by
    funext i
    rw [changeSamples,a_homeomorphism_preserves_the_number_of_distinct_global_components_seen_in_a_set]
  exact equal ▸ seen V near
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_essential_actual_cartesian_height_forces_unbounded_component_multiplicity_on_its_own_equator_at_all_scales
