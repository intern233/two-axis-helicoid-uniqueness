import TwoAxisHelicoid.PaperGenuineNormalFiberHeightsOfAnArbitraryOriginalMaterialSectorAreInEquivalenceWithItsActualMaterialPointsAndAnyGloballyStrictOrderedFiniteLabelArrayPreservesTheirExactOpenRanks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace
def materialOrientedFullTurnPhase (s:Bool)(y t:unitInterval):Icc (0:ℝ) (1+1):=
  ⟨if s then y.val+t.val else y.val+1-t.val,by
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte] <;> constructor <;> linarith only [y.property.1,y.property.2,t.property.1,t.property.2]⟩
theorem every_ordered_two_turn_original_spiral_supplies_the_same_handed_positive_material_traversal_at_every_radius_and_phase_whose_open_fiber_is_exactly_the_interturn_fiber_of_its_original_rectangle
    {M:Type*}[TopologicalSpace M](H:M→ℝ)(P:M→ℂ)(F:C(Ici (1:ℝ) × Icc (0:ℝ) (1+1),M)){ε:ℝ}
    (field:∀r y,P (F (r,y))=r.val • orientationRay (y.val:OrientationCircle) ∧ |H (F (r,y))|≤8*ε*r.val)
    (order:((∀r y z,z.val=y.val+1→H (F (r,y))<H (F (r,z))) ∨ (∀r y z,z.val=y.val+1→H (F (r,z))<H (F (r,y))))):
    let T:=Icc (0:ℝ) (1+1)
    let L(y:unitInterval):T:=⟨y.val,y.property.1,by linarith only [y.property.2]⟩
    let U(y:unitInterval):T:=⟨y.val+1,by linarith only [y.property.1],by linarith only [y.property.2]⟩
    ∃s:Bool,∀(r:Ici (1:ℝ))(y:unitInterval),
      let γ(t:unitInterval):=r.val • orientationRay ((materialOrientedFullTurnPhase s y t).val:OrientationCircle)
      let B:=Ioo (min (H (F (r,L y))) (H (F (r,U y)))) (max (H (F (r,L y))) (H (F (r,U y))))
      Continuous γ ∧ γ 1=γ 0 ∧ γ 0=r.val • orientationRay (y.val:OrientationCircle) ∧ (∀t,‖γ t‖=r.val) ∧
      ∃f:C(unitInterval,M),(∀t,P (f t)=γ t ∧ |H (f t)|≤8*ε*r.val) ∧ H (f 0)<H (f 1) ∧ Ioo (H (f 0)) (H (f 1))=B:=by
  intro T L U
  have doIt(s:Bool)(sg:∀r y z,z.val=y.val+1 → if s then H (F (r,y))<H (F (r,z)) else H (F (r,z))<H (F (r,y))):
      ∀(r:Ici (1:ℝ))(y:unitInterval),
      let γ(t:unitInterval):=r.val • orientationRay ((materialOrientedFullTurnPhase s y t).val:OrientationCircle)
      let B:=Ioo (min (H (F (r,L y))) (H (F (r,U y)))) (max (H (F (r,L y))) (H (F (r,U y))))
      Continuous γ ∧ γ 1=γ 0 ∧ γ 0=r.val • orientationRay (y.val:OrientationCircle) ∧ (∀t,‖γ t‖=r.val) ∧
      ∃f:C(unitInterval,M),(∀t,P (f t)=γ t ∧ |H (f t)|≤8*ε*r.val) ∧ H (f 0)<H (f 1) ∧ Ioo (H (f 0)) (H (f 1))=B:=by
    intro r y γ B
    let α:=materialOrientedFullTurnPhase s y
    have ca:Continuous α:=by
      cases s
      · apply Continuous.subtype_mk
        exact continuous_const.sub continuous_subtype_val
      · apply Continuous.subtype_mk
        exact continuous_const.add continuous_subtype_val
    have cq:Continuous (fun t:unitInterval=>(α t).val):=continuous_subtype_val.comp ca
    have ct:Continuous (fun t:unitInterval=>((α t).val:OrientationCircle)):=by fun_prop
    have cg:Continuous γ:=(orientationRay_continuous.comp ct).const_smul r.val
    let f:C(unitInterval,M):=⟨fun t=>F (r,α t),F.continuous.comp (continuous_const.prodMk ca)⟩
    have hF(t:unitInterval):P (f t)=γ t ∧ |H (f t)|≤8*ε*r.val:=field r (α t)
    have lens(t:unitInterval):‖γ t‖=r.val:=by change ‖r.val • orientationRay _‖=r.val;rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans r.property),orientationRay_norm,mul_one]
    have turn:((U y).val:OrientationCircle)=((L y).val:OrientationCircle):=AddCircle.coe_add_period (1:ℝ) y.val
    have sgn:=sg r (L y) (U y) rfl
    cases s
    · have a0:α 0=U y:=by apply Subtype.ext;change y.val+1-0=y.val+1;ring
      have a1:α 1=L y:=by apply Subtype.ext;change y.val+1-1=y.val;ring
      change H (F (r,U y))<H (F (r,L y)) at sgn
      have e0:γ 0=r.val • orientationRay ((U y).val:OrientationCircle):=by change r.val • orientationRay ((α 0).val:OrientationCircle)=_;rw [a0]
      have e1:γ 1=r.val • orientationRay ((L y).val:OrientationCircle):=by change r.val • orientationRay ((α 1).val:OrientationCircle)=_;rw [a1]
      refine ⟨cg,by rw [e0,e1,turn],by simpa only [turn] using e0,lens,f,hF,?_,?_⟩
      · change H (F (r,α 0))<H (F (r,α 1));rwa [a0,a1]
      · change Ioo (H (F (r,α 0))) (H (F (r,α 1)))=_
        dsimp only [B]
        rw [a0,a1,min_eq_right sgn.le,max_eq_left sgn.le]
    · have a0:α 0=L y:=by apply Subtype.ext;change y.val+0=y.val;ring
      have a1:α 1=U y:=by apply Subtype.ext;change y.val+1=y.val+1;rfl
      change H (F (r,L y))<H (F (r,U y)) at sgn
      have e0:γ 0=r.val • orientationRay ((L y).val:OrientationCircle):=by change r.val • orientationRay ((α 0).val:OrientationCircle)=_;rw [a0]
      have e1:γ 1=r.val • orientationRay ((U y).val:OrientationCircle):=by change r.val • orientationRay ((α 1).val:OrientationCircle)=_;rw [a1]
      refine ⟨cg,by rw [e0,e1,turn],e0,lens,f,hF,?_,?_⟩
      · change H (F (r,α 0))<H (F (r,α 1));rwa [a0,a1]
      · change Ioo (H (F (r,α 0))) (H (F (r,α 1)))=_
        dsimp only [B]
        rw [a0,a1,min_eq_left sgn.le,max_eq_right sgn.le]
  rcases order with pos|neg
  · exact ⟨true,doIt true (by simpa only [↓reduceIte] using pos)⟩
  · exact ⟨false,doIt false (by simpa only [Bool.false_eq_true,↓reduceIte] using neg)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_ordered_two_turn_original_spiral_supplies_the_same_handed_positive_material_traversal_at_every_radius_and_phase_whose_open_fiber_is_exactly_the_interturn_fiber_of_its_original_rectangle
