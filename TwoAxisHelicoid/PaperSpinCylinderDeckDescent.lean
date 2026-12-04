import TwoAxisHelicoid.PaperSpinCircleLiftRegularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology

abbrev SpinPhysicalCylinder:=OrientationCircle × ℝ
def spinCylinderProjection (p:ℝ×ℝ):SpinPhysicalCylinder:=((p.1:OrientationCircle),p.2)
def spinCylinderTranslate (k:ℤ) (p:ℝ×ℝ):ℝ×ℝ:=(p.1+k,p.2)

theorem spinCylinder_quotientMap:IsOpenQuotientMap spinCylinderProjection:=
  (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap ((↑):ℝ→OrientationCircle)).prodMap
    (Homeomorph.refl ℝ).isOpenQuotientMap

theorem spinCylinder_projection_eq_iff (p q:ℝ×ℝ):spinCylinderProjection p=spinCylinderProjection q ↔
    ∃ k:ℤ,p=spinCylinderTranslate k q := by
  constructor
  · intro e
    have h:(p.1:OrientationCircle)=(q.1:OrientationCircle):=congrArg Prod.fst e
    have hz:((p.1-q.1:ℝ):OrientationCircle)=0:=by rw [AddCircle.coe_sub,h,sub_self]
    obtain ⟨k,hk⟩:=(AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
    have dif:(k:ℝ)=p.1-q.1:=by simpa using hk
    have snd:p.2=q.2:=congrArg (fun z:SpinPhysicalCylinder=>z.2) e
    exact ⟨k,Prod.ext (by change p.1=q.1+k;linarith) snd⟩
  · rintro ⟨k,rfl⟩
    refine Prod.ext ?_ (by rfl)
    change ((q.1+k:ℝ):OrientationCircle)=(q.1:OrientationCircle)
    rw [AddCircle.coe_add,orientationCircle_int_zero,add_zero]

def spinCylinderRep (p:SpinPhysicalCylinder):ℝ×ℝ:=(spinCylinder_quotientMap.surjective p).choose

theorem spinCylinderRep_spec (p:SpinPhysicalCylinder):spinCylinderProjection (spinCylinderRep p)=p:=
  (spinCylinder_quotientMap.surjective p).choose_spec

def spinCylinderDescend (f:(ℝ×ℝ)→(ℝ×ℝ)) (p:SpinPhysicalCylinder):SpinPhysicalCylinder:=
  spinCylinderProjection (f (spinCylinderRep p))

theorem spinCylinder_descend_projection (f:(ℝ×ℝ)→(ℝ×ℝ))
    (deck:∀ k p,f (spinCylinderTranslate k p)=spinCylinderTranslate k (f p))
    (p:ℝ×ℝ):spinCylinderDescend f (spinCylinderProjection p)=spinCylinderProjection (f p) := by
  obtain ⟨k,h⟩:=(spinCylinder_projection_eq_iff _ p).mp (spinCylinderRep_spec _)
  apply (spinCylinder_projection_eq_iff _ _).mpr
  exact ⟨k,(congrArg f h).trans (deck k p)⟩

theorem spinCylinder_descend_continuous (f:(ℝ×ℝ)→(ℝ×ℝ)) (cf:Continuous f)
    (deck:∀ k p,f (spinCylinderTranslate k p)=spinCylinderTranslate k (f p)):
    Continuous (spinCylinderDescend f) := by
  apply spinCylinder_quotientMap.continuous_comp_iff.mp
  exact (spinCylinder_quotientMap.continuous.comp cf).congr (fun p=>(spinCylinder_descend_projection f deck p).symm)

theorem spinCylinder_inverse_deck (f:(ℝ×ℝ)≃ₜ(ℝ×ℝ))
    (deck:∀ k p,f (spinCylinderTranslate k p)=spinCylinderTranslate k (f p)) (k:ℤ) (p:ℝ×ℝ):
    f.symm (spinCylinderTranslate k p)=spinCylinderTranslate k (f.symm p) := by
  apply f.injective
  rw [f.apply_symm_apply,deck,f.apply_symm_apply]

def spinCylinderDescendHomeomorph (f:(ℝ×ℝ)≃ₜ(ℝ×ℝ))
    (deck:∀ k p,f (spinCylinderTranslate k p)=spinCylinderTranslate k (f p)):SpinPhysicalCylinder≃ₜSpinPhysicalCylinder where
  toFun:=spinCylinderDescend f
  invFun:=spinCylinderDescend f.symm
  left_inv p:=by
    obtain ⟨q,rfl⟩:=spinCylinder_quotientMap.surjective p
    rw [spinCylinder_descend_projection f deck,spinCylinder_descend_projection f.symm (spinCylinder_inverse_deck f deck),f.symm_apply_apply]
  right_inv p:=by
    obtain ⟨q,rfl⟩:=spinCylinder_quotientMap.surjective p
    rw [spinCylinder_descend_projection f.symm (spinCylinder_inverse_deck f deck),spinCylinder_descend_projection f deck,f.apply_symm_apply]
  continuous_toFun:=spinCylinder_descend_continuous _ f.continuous deck
  continuous_invFun:=spinCylinder_descend_continuous _ f.symm.continuous (spinCylinder_inverse_deck f deck)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCylinderDescendHomeomorph
