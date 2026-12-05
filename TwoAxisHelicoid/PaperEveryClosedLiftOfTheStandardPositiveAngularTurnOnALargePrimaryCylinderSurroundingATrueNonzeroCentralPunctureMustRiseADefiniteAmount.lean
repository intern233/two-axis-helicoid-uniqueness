import TwoAxisHelicoid.PaperAnyTrueSingleTurnOnAnExteriorCylinderOfAnyPositivePrimaryGapLeafSurroundingANonzeroCentralSingularityMustReachAUniformPositiveHeight
import TwoAxisHelicoid.PaperClosedLiftsOfBasedLoopsOnTheActualProjectedCircleProduceAnEmbeddedSingleTurnSectionOfThatEntireExactCircleThroughTheOriginalLeafSeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The base ray and linear coordinates can be freely prescribed on a
complete angular lift. The height threshold depends only on the test radius. -/
theorem a_closed_lift_of_the_actual_once_traversed_angular_path_on_a_far_primary_cylinder_reaches_a_uniform_positive_height_around_a_nonzero_central_singularity :
    ∃ε>0,∀{s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){w n:E3},
    w∈D.P → w≠0 → inner ℝ w n=0 → IsFlatBlowdownPlane D.atlas n 0 →
    ∀(P:E3→L[ℝ]ℂ),(∀v,‖P v‖≤‖v‖) → (∀v,‖v‖≤‖P v‖+|inner ℝ v n|) →
    ∀r>0,r≤‖w‖/2 → ∀y∈D.L\D.P,r+‖P w‖<‖P y‖ → 0< inner ℝ y n →
    ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
    ∀γ:C(unitInterval,E3),γ 0=y → γ 1=y →
    (∀t,γ t∈D.atlas.leaf y ∧ P (γ t)=orientationRay (t.val:OrientationCircle)*P y) →
      ∃t,ε*r≤ inner ℝ (γ t) n := by
  classical
  obtain ⟨ε,ep,turn⟩:=every_actual_closed_round_projected_turn_on_any_positive_primary_gap_leaf_which_surrounds_a_nonzero_central_singularity_reaches_a_uniform_positive_height
  refine ⟨ε,ep,?_⟩
  intro s o a D w n ws nz wh flat P pn split r rp far y yr rad pos gap γ g0 g1 proj
  let E:=orientationCircleHomeomorph
  let θ:unitInterval→OrientationCircle:=fun t=>(t.val:OrientationCircle)
  let path:Path y y:=⟨γ,g0,g1⟩
  obtain ⟨g,along,_⟩:=loop_as_orientation_circle path
  let σ:C(Circle,E3):=g.comp E.symm
  have val(t:unitInterval):σ (E (θ t))=γ t:=by change g (E.symm (E (θ t)))=path t;rw [E.symm_apply_apply];exact along t
  have onto(u:Circle):∃t:unitInterval,E (θ t)=u:=by
    let v:=AddCircle.equivIco (1:ℝ) 0 (E.symm u)
    let t:unitInterval:=⟨v.val,v.property.1,by simpa only [zero_add] using v.property.2.le⟩
    have tw:θ t=E.symm u:=by change ((v.val:ℝ):OrientationCircle)=E.symm u;exact AddCircle.coe_equivIco
    exact ⟨t,tw ▸ E.apply_symm_apply u⟩
  let R:=‖P y‖
  have Rp:0<R:=(add_pos_of_pos_of_nonneg rp (norm_nonneg _)).trans rad
  have yn:P y≠0:=norm_pos_iff.mp Rp
  let α:ℂ:=(R:ℂ)/P y
  have an:‖α‖=1:=by dsimp only [α];rw [norm_div,Complex.norm_real,Real.norm_of_nonneg Rp.le];exact div_self (ne_of_gt Rp)
  have ay:α*P y=(R:ℂ):=div_mul_cancel₀ _ yn
  let Q:=α • P
  have size(v:E3):‖Q v‖=‖P v‖:=by change ‖α*P v‖=‖P v‖;rw [norm_mul,an,one_mul]
  let circle:sphere (0:ℂ) 1→Circle:=fun u=>⟨u.val,u.property⟩
  have cc:Continuous circle:=continuous_subtype_val.subtype_mk _
  have member(t:sphere (0:ℂ) 1):σ (circle t)∈D.atlas.leaf y:=by
    obtain ⟨v,ev⟩:=onto (circle t);rw [←ev,val];exact (proj v).1
  have project(t:sphere (0:ℂ) 1):Q (σ (circle t))=0+R • (t:ℂ):=by
    obtain ⟨v,ev⟩:=onto (circle t)
    change α*P (σ (circle t))=_
    rw [←ev,val,(proj v).2,zero_add,Complex.real_smul]
    have ray:orientationRay (v.val:OrientationCircle)=(t:ℂ):=congrArg (fun u:Circle=>(u:ℂ)) ev
    rw [ray,mul_left_comm,ay,mul_comm]
  obtain ⟨t,large⟩:=turn D ws nz wh flat Q (fun v=>size v ▸ pn v) (fun v=>size v ▸ split v) rp far (by rw [sub_zero,size];exact rad : r+‖Q w-0‖<R) yr pos gap (fun t=>σ (circle t)) (σ.continuous.comp cc) member project
  obtain ⟨j,eq⟩:=onto (circle t)
  exact ⟨j,by rwa [←eq,val] at large⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_closed_lift_of_the_actual_once_traversed_angular_path_on_a_far_primary_cylinder_reaches_a_uniform_positive_height_around_a_nonzero_central_singularity
