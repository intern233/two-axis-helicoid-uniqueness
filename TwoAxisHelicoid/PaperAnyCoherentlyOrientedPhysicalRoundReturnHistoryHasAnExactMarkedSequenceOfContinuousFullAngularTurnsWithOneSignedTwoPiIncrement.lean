import TwoAxisHelicoid.PaperAllLowPositiveSheetsOfTheWholePrimarySupportOverAnyRegularClosedFacePathHaveBidirectionalTrueLeafReturnsWithOneCommonThresholdAndStrictTransportOfTheirEntireHeightOrder
import TwoAxisHelicoid.PlaneOrientationRay
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped RealInnerProductSpace Topology
theorem any_coherently_oriented_round_return_history_on_one_true_leaf_has_marked_continuous_full_turns_with_one_fixed_signed_angular_increment
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n x:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){R η:ℝ}(β:C(unitInterval,E3))(y:ℕ→E3)
    (mem:∀i,y i∈D.atlas.leaf x)
    (proj:∀t:unitInterval,concentrationPlaneProjection flat.1 (β t)=R • orientationRay (t.val:OrientationCircle))
    (hist:(∀i,D.positiveFacePathReturn flat β η (y i) (y (i+1))) ∨ (∀i,D.positiveFacePathReturn flat β η (y (i+1)) (y i))):
    ∃k:ℝ,|k|=2*Real.pi ∧ ∃γ:ℕ→C(unitInterval,E3),∀i,γ i 0=y i ∧ γ i 1=y (i+1) ∧
      ∀t,γ i t∈D.atlas.leaf x ∧ concentrationPlaneProjection flat.1 (γ i t)=Complex.exp (((k*t.val:ℝ):ℂ)*I)*(R:ℂ):=by
  let P:=concentrationPlaneProjection flat.1
  have leaf(i:ℕ):D.atlas.leaf (y i)=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun d=>Set.disjoint_left.mp d (D.atlas.mem_leaf_self _) (mem i)
  have ray(t:ℝ):R • orientationRay (t:OrientationCircle)=Complex.exp ((((2*Real.pi)*t:ℝ):ℂ)*I)*(R:ℂ):=by
    simp only [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_one,Complex.real_smul]
    rw [mul_comm (R:ℂ)]
  have rev(t:unitInterval):P (β (unitInterval.symm t))=Complex.exp ((((-(2*Real.pi))*t.val:ℝ):ℂ)*I)*(R:ℂ):=by
    rw [show P (β (unitInterval.symm t))=_ from proj _]
    change R • orientationRay ((1-t.val:ℝ):OrientationCircle)=_
    rw [AddCircle.coe_sub,AddCircle.coe_period,zero_sub,←AddCircle.coe_neg,ray]
    congr 2
    push_cast
    ring
  rcases hist with h|h
  · choose γ start finish path using h
    exact ⟨2*Real.pi,abs_of_pos (by positivity),γ,fun i=>⟨start i,finish i,fun t=>⟨leaf i ▸ (path i t).2.1,(path i t).2.2.1.trans ((proj t).trans (ray t.val))⟩⟩⟩
  · choose γ start finish path using h
    let δ(i:ℕ):C(unitInterval,E3):=⟨(γ i) ∘ unitInterval.symm,(γ i).continuous.comp unitInterval.continuous_symm⟩
    refine ⟨-(2*Real.pi),by rw [abs_neg,abs_of_pos (by positivity)],δ,?_⟩
    intro i
    refine ⟨by simpa [δ] using finish i,by simpa [δ] using start i,?_⟩
    intro t
    exact ⟨leaf (i+1) ▸ (path i (unitInterval.symm t)).2.1,(path i (unitInterval.symm t)).2.2.1.trans (rev t)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_coherently_oriented_round_return_history_on_one_true_leaf_has_marked_continuous_full_turns_with_one_fixed_signed_angular_increment
