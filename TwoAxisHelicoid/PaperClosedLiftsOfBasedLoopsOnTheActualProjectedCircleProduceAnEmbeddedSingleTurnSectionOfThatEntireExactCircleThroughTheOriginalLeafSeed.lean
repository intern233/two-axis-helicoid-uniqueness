import TwoAxisHelicoid.LoopOrientationCircle
import TwoAxisHelicoid.PlaneOrientationRay
import TwoAxisHelicoid.PaperEitherAPositivePrimaryFirstMergerLeafMeetsThePrescribedHeightOnItsFarCylinderOrEveryLoopOnThatCircleHasAClosedSingleTurnLiftThroughEveryLowSeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem actual_closed_lifts_of_circular_loops_give_a_genuine_continuous_one_turn_section_over_the_whole_exact_projected_circle
    {M:Type*}[TopologicalSpace M](P:M→ℂ)(L:Set M)(y:M)(nz:P y≠0)
    (lift:∀β:C(unitInterval,ℂ),β 0=P y → β 1=β 0 → (∀t,‖β t‖=‖P y‖) →
      ∃γ:C(unitInterval,M),γ 0=y ∧ γ 1=y ∧ ∀t,γ t∈L ∧ P (γ t)=β t):
    ∃σ:C(Circle,M),σ 1=y ∧ Injective σ ∧ ∀u:Circle,σ u∈L ∧ P (σ u)=(u:ℂ)*P y := by
  classical
  let E:=orientationCircleHomeomorph
  let θ:unitInterval→OrientationCircle:=fun t=>(t.val:OrientationCircle)
  have θc:Continuous θ:=(AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val
  have θ0:θ 0=0:=rfl
  have θ1:θ 1=0:=by change ((1:ℝ):OrientationCircle)=0;simp
  have ez:E 0=1:=by simp [E,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply]
  let β:C(unitInterval,ℂ):=⟨fun t=>(E (θ t):ℂ)*P y,(continuous_subtype_val.comp (E.continuous.comp θc)).mul continuous_const⟩
  have base:β 0=P y:=by change (E (θ 0):ℂ)*P y=P y;rw [θ0,ez];simp
  obtain ⟨γ,g0,g1,proj⟩:=lift β base (by change (E (θ 1):ℂ)*P y=(E (θ 0):ℂ)*P y;rw [θ0,θ1]) (fun t=>by change ‖(E (θ t):ℂ)*P y‖=‖P y‖;rw [norm_mul,Circle.norm_coe,one_mul])
  let path:Path y y:=⟨γ,g0,g1⟩
  obtain ⟨g,along,_⟩:=loop_as_orientation_circle path
  let σ:C(Circle,M):=g.comp E.symm
  have val(t:unitInterval):σ (E (θ t))=γ t:=by change g (E.symm (E (θ t)))=path t;rw [E.symm_apply_apply];exact along t
  have onto(u:Circle):∃t:unitInterval,E (θ t)=u:=by
    let v:=AddCircle.equivIco (1:ℝ) 0 (E.symm u)
    let t:unitInterval:=⟨v.val,v.property.1,by simpa only [zero_add] using v.property.2.le⟩
    have tw:θ t=E.symm u:=by change ((v.val:ℝ):OrientationCircle)=E.symm u;exact AddCircle.coe_equivIco
    exact ⟨t,tw ▸ E.apply_symm_apply u⟩
  have spec(u:Circle):σ u∈L ∧ P (σ u)=(u:ℂ)*P y:=by
    obtain ⟨t,rfl⟩:=onto u
    rw [val];exact proj t
  refine ⟨σ,?_,?_,spec⟩
  · have start:=val 0
    rw [θ0,ez,g0] at start
    exact start
  · intro u v eq
    exact Subtype.ext (mul_right_cancel₀ nz ((spec u).2.symm.trans ((congrArg P eq).trans (spec v).2)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_closed_lifts_of_circular_loops_give_a_genuine_continuous_one_turn_section_over_the_whole_exact_projected_circle
