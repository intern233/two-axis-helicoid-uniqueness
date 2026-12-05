import TwoAxisHelicoid.PaperTheTruePlanarProjectionOfAWholeAlignedOriginalMacroscopicCMSpiralTurnStaysWithinOneEighthOfItsFramedRoundCircleAtEveryActualPhase
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology unitInterval
theorem any_continuous_trace_uniformly_within_one_eighth_of_a_closed_round_turn_with_its_straight_return_has_an_explicit_free_homotopy_to_the_round_turn_with_all_points_in_the_same_punctured_annulus
    (γ β:C(unitInterval,ℂ)){r:ℝ}(rp:0<r)(loop:β 1=β 0)(size:∀t,‖β t‖=r)
    (near:∀t,dist (γ t) (β t)≤r/8):
    ∃F G:C(unitInterval×unitInterval,ℂ),
      (∀t:unitInterval,F (0,t)=γ t ∧ F (1,t)=β t ∧ G (0,t)=γ 1+t.val • (γ 0-γ 1) ∧ G (1,t)=β 0) ∧
      (∀s:unitInterval,G (s,0)=F (s,1) ∧ G (s,1)=F (s,0)) ∧
      ∀s t:unitInterval,dist (F (s,t)) (β t)≤r/8 ∧ dist (G (s,t)) (β 0)≤r/8 ∧
        3*r/4<‖F (s,t)‖ ∧ ‖F (s,t)‖<5*r/4 ∧ 3*r/4<‖G (s,t)‖ ∧ ‖G (s,t)‖<5*r/4:=by
  let F:C(unitInterval×unitInterval,ℂ):=⟨fun p=>γ p.2+p.1.val • (β p.2-γ p.2),by fun_prop⟩
  let G:C(unitInterval×unitInterval,ℂ):=⟨fun p=>F (p.1,1)+p.2.val • (F (p.1,0)-F (p.1,1)),by fun_prop⟩
  have first(t:unitInterval):F (0,t)=γ t:=by simp [F]
  have last(t:unitInterval):F (1,t)=β t:=by simp [F]
  have linear(z a b:ℂ)(t:unitInterval)(ha:dist a z≤r/8)(hb:dist b z≤r/8):dist (a+t.val • (b-a)) z≤r/8:=by
    have combo:=(convex_closedBall z (r/8)) (mem_closedBall.mpr ha) (mem_closedBall.mpr hb) (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 t.val)
    have eq:(1-t.val) • a+t.val • b=a+t.val • (b-a):=by module
    rwa [eq,mem_closedBall] at combo
  have nF(s t:unitInterval):dist (F (s,t)) (β t)≤r/8:=linear _ _ _ s (near t) (by rw [dist_self];positivity)
  have nG(s t:unitInterval):dist (G (s,t)) (β 0)≤r/8:=linear _ _ _ t (loop ▸ nF s 1) (nF s 0)
  have ann(z k:ℂ)(norm:‖k‖=r)(d:dist z k≤r/8):3*r/4<‖z‖ ∧ ‖z‖<5*r/4:=by
    have lo:=norm_sub_norm_le k z
    have hi:=norm_sub_norm_le z k
    rw [←dist_eq_norm,dist_comm,norm] at lo
    rw [←dist_eq_norm,norm] at hi
    constructor <;> linarith only [rp,lo,hi,d]
  refine ⟨F,G,?_,?_,?_⟩
  · intro t
    exact ⟨first t,last t,by simp only [G,ContinuousMap.coe_mk,first],by simp only [G,ContinuousMap.coe_mk,last,loop,sub_self,smul_zero,add_zero]⟩
  · intro s
    constructor <;> simp [G]
  · intro s t
    exact ⟨nF s t,nG s t,(ann _ _ (size t) (nF s t)).1,(ann _ _ (size t) (nF s t)).2,ann _ _ (size 0) (nG s t)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_continuous_trace_uniformly_within_one_eighth_of_a_closed_round_turn_with_its_straight_return_has_an_explicit_free_homotopy_to_the_round_turn_with_all_points_in_the_same_punctured_annulus
