import TwoAxisHelicoid.PaperAUniformTimeSubdivisionGluesLocalHeightControlledLiftsForArbitraryIndexedPhysicalPaths
import TwoAxisHelicoid.PaperEveryContinuousMaterialSectionOfAPlanarProjectionOnAnOpenDomainIsAnOpenEmbeddingAndItsEntireImageIsATrueLocalHomeomorphismRegionForTheProjection
import TwoAxisHelicoid.PaperArbitraryPointwiseChosenControlledLiftsGlueIntoOneOriginalMaterialFamily
import TwoAxisHelicoid.PaperOneRegularPhysicalLiftForcesUniquenessOnTheEntireConnectedParameterSet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

theorem uniform_local_right_inverses_through_all_admissible_points_over_a_fixed_window_lift_every_continuous_family_of_paths_in_that_window_from_the_same_seed
    {M T:Type*}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M][TopologicalSpace T]
    (P:M→ℂ){B:Set M}{K:Set ℂ}{r:ℝ}(rp:0<r)
    (charts:∀q∈B,P q∈K → ∃F:C(ball (P q) r,M),(∀b,P (F b)=b.val) ∧
      (∀b,b.val=P q → F b=q) ∧ ∀b,b.val∈K → F b∈B)
    (β:C(unitInterval×T,ℂ))(p:M)(pin:p∈B)(start:∀z,β (0,z)=P p)(inside:∀t z,β (t,z)∈K):
    ∃G:C(unitInterval×T,M),(∀z,G (0,z)=p) ∧
      (∀z,(∀t,β (t,z)=P p) → ∀t,G (t,z)=p) ∧ ∀t z,G (t,z)∈B ∧ P (G (t,z))=β (t,z):=by
  classical
  let S:={q:M|q∈B ∧ P q∈K}
  choose F inv base stay using fun q:S=>charts q.val q.property.1 q.property.2
  let Ω:=⋃q:S,range (F q)
  have cover(q:S):=every_continuous_material_right_inverse_on_a_nonempty_open_plane_domain_is_an_open_chart_for_the_original_projection_on_its_entire_image isOpen_ball (nonempty_ball.mpr rp) P (F q) (F q).continuous (inv q)
  have op:IsOpen Ω:=isOpen_iUnion fun q=>(cover q).1.isOpen_range
  have loc:IsLocalHomeomorphOn P Ω:=by
    apply IsLocalHomeomorphOn.mk
    intro v hv
    obtain ⟨q,hq⟩:=mem_iUnion.mp hv
    obtain ⟨e,src,_,eq,_⟩:=(cover q).2
    exact ⟨e,src ▸ hq,eq⟩
  have good(q:M)(qb:q∈B)(qk:P q∈K):q∈Ω:=by
    let j:S:=⟨q,qb,qk⟩
    exact mem_iUnion.mpr ⟨j,⟨⟨P q,mem_ball_self rp⟩,base j _ rfl⟩⟩
  obtain ⟨G,at0,all⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family P op loc β (fun _=>p) continuous_const (fun _ _ q=>q∈B) (by
    intro z
    let b:C(unitInterval,ℂ):=⟨fun t=>β (t,z),β.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let rel:=fun (t:unitInterval) q=>q∈B ∧ P q=b t
    obtain ⟨N,_,glue⟩:=a_fixed_subdivision_of_time_glues_controlled_local_lifts_of_any_continuous_family_of_paths b rp
    have init:rel 0 p:=⟨pin,(start z).symm⟩
    obtain ⟨γ,g0,law⟩:=glue rel (fun _=>0) p (le_refl (0:ℝ)) init (by
      intro t q rq _
      have qk:P q∈K:=rq.2 ▸ inside t z
      let j:S:=⟨q,rq.1,qk⟩
      let U:=b ⁻¹' ball (b t) r
      let i(s:U):ball (P q) r:=⟨b s.val,rq.2 ▸ s.property⟩
      let f(s:unitInterval):M:=if h:s∈U then F j (i ⟨s,h⟩) else q
      have ci:Continuous i:=Continuous.subtype_mk (b.continuous.comp continuous_subtype_val) _
      have cf:ContinuousOn f U:=by
        rw [continuousOn_iff_continuous_domRestrict]
        exact ((F j).continuous.comp ci).congr fun s=>by simp [f,s.property]
      have tU:t∈U:=mem_ball_self rp
      refine ⟨f,cf,?_,?_⟩
      · rw [show f t=F j (i ⟨t,tU⟩) from dite_eq_left tU];exact base _ _ rq.2.symm
      · intro s close
        have su:s∈U:=close
        rw [show f s=F j (i ⟨s,su⟩) from dite_eq_left su]
        exact ⟨⟨stay _ _ (inside s z),inv _ _⟩,by norm_num⟩)
    refine ⟨γ,g0,?_⟩
    intro t
    have v:=(law t).1
    exact ⟨good _ v.1 (v.2 ▸ inside t z),v.2,v.1⟩)
  refine ⟨G,at0,?_,fun t z=>⟨(all t z).2.2,(all t z).2.1⟩⟩
  intro z const t
  let path:C(unitInterval,M):=⟨fun u=>G (u,z),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
  exact one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space P loc path (ContinuousMap.const _ p) (fun u=>(all u z).1) (fun u=>(all u z).2.1.trans (const u)) 0 (at0 z) t
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_local_right_inverses_through_all_admissible_points_over_a_fixed_window_lift_every_continuous_family_of_paths_in_that_window_from_the_same_seed
