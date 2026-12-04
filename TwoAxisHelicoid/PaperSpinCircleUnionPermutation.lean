import TwoAxisHelicoid.PaperSpinMorseLevelCircleParameters

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function

def spinCircleUnionIndex {I J:Type} (F:(Σ _:I,OrientationCircle)→Σ _:J,OrientationCircle) (i:I):J:=(F ⟨i,0⟩).1

theorem spinCircleUnionIndex_constant {I J:Type} {F:(Σ _:I,OrientationCircle)→Σ _:J,OrientationCircle} (cf:Continuous F) (i:I) (q:OrientationCircle) :
    (F ⟨i,q⟩).1=spinCircleUnionIndex F i := by
  let : TopologicalSpace J:=⊥
  have : DiscreteTopology J:=⟨rfl⟩
  have pr:Continuous (Sigma.fst:(Σ _:J,OrientationCircle)→J):=continuous_sigma_iff.mpr (fun _=>continuous_const)
  have c:Continuous (fun p:OrientationCircle=>(F ⟨i,p⟩).1):=pr.comp (cf.comp continuous_sigmaMk)
  exact ((IsLocallyConstant.iff_continuous _).mpr c).apply_eq_of_preconnectedSpace q 0

def spinCircleUnionPermutation {I J:Type} (F:(Σ _:I,OrientationCircle) ≃ₜ Σ _:J,OrientationCircle) : I ≃ J where
  toFun:=spinCircleUnionIndex F
  invFun:=spinCircleUnionIndex F.symm
  left_inv i:=by
    let y:=F ⟨i,0⟩
    have h:=spinCircleUnionIndex_constant F.symm.continuous y.1 y.2
    exact h.symm.trans (congrArg Sigma.fst (F.symm_apply_apply (⟨i,0⟩:Σ _:I,OrientationCircle)))
  right_inv j:=by
    let y:=F.symm ⟨j,0⟩
    have h:=spinCircleUnionIndex_constant F.continuous y.1 y.2
    exact h.symm.trans (congrArg Sigma.fst (F.apply_symm_apply (⟨j,0⟩:Σ _:J,OrientationCircle)))

def spinCircleUnionComponent {I J:Type} (F:(Σ _:I,OrientationCircle) ≃ₜ Σ _:J,OrientationCircle) (i:I) : OrientationCircle ≃ₜ OrientationCircle where
  toFun x:=(F ⟨i,x⟩).2
  invFun x:=(F.symm ⟨spinCircleUnionPermutation F i,x⟩).2
  left_inv x:=by
    have eq: (⟨spinCircleUnionPermutation F i,(F ⟨i,x⟩).2⟩:Σ _:J,OrientationCircle)=F ⟨i,x⟩:=
      Sigma.ext (spinCircleUnionIndex_constant F.continuous i x).symm (heq_of_eq rfl)
    exact congrArg Sigma.snd ((congrArg F.symm eq).trans (F.symm_apply_apply (⟨i,x⟩:Σ _:I,OrientationCircle)))
  right_inv x:=by
    let j:=spinCircleUnionPermutation F i
    let y:=F.symm ⟨j,x⟩
    have yi:y.1=i:= (spinCircleUnionIndex_constant F.symm.continuous j x).trans ((spinCircleUnionPermutation F).symm_apply_apply i)
    have eq: (⟨i,y.2⟩:Σ _:I,OrientationCircle)=y:=Sigma.ext yi.symm (heq_of_eq rfl)
    exact congrArg Sigma.snd ((congrArg F eq).trans (F.apply_symm_apply (⟨j,x⟩:Σ _:J,OrientationCircle)))
  continuous_toFun:=(continuous_sigma_iff.mpr (fun _=>continuous_id) : Continuous (Sigma.snd:(Σ _:J,OrientationCircle)→OrientationCircle)).comp (F.continuous.comp continuous_sigmaMk)
  continuous_invFun:=(continuous_sigma_iff.mpr (fun _=>continuous_id) : Continuous (Sigma.snd:(Σ _:I,OrientationCircle)→OrientationCircle)).comp (F.symm.continuous.comp continuous_sigmaMk)

theorem spinCircleUnionComponent_eq {I J:Type} (F:(Σ _:I,OrientationCircle) ≃ₜ Σ _:J,OrientationCircle) (i:I) (q:OrientationCircle) :
    F ⟨i,q⟩=⟨spinCircleUnionPermutation F i,spinCircleUnionComponent F i q⟩:=
  Sigma.ext (spinCircleUnionIndex_constant F.continuous i q) (heq_of_eq rfl)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCircleUnionComponent_eq
