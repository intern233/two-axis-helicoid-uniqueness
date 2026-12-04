import TwoAxisHelicoid.PaperSingleCurveOppositeResolution
import TwoAxisHelicoid.PaperSingleCurveParameterPartition

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def SingleCurveResolutionVisits (u w : C(OrientationCircle,Y)) {s:ℝ} {U:Set Y}
    (R:SurfaceCrossingResolution (circleRealParameter u) (fun t=>circleRealParameter u (s-t)) U) : Prop :=
  let δ:=R.scale
  let A:=selfCrossingExteriorDuration δ s
  let B:=selfCrossingExteriorDuration δ (1-s)
  let T:=((A+3)+B)+3
  (∀t∈Icc 0 A,w ((t/T:ℝ):OrientationCircle)=circleRealParameter u (δ*(t+2))) ∧
  (∀t∈Icc (0:ℝ) 3,w (((A+t)/T:ℝ):OrientationCircle)=R.first (2-t)) ∧
  (∀t∈Icc 0 B,w ((((A+3)+t)/T:ℝ):OrientationCircle)=circleRealParameter u (-δ*(t+2))) ∧
  (∀t∈Icc (0:ℝ) 3,w ((((A+3+B)+t)/T:ℝ):OrientationCircle)=R.second (t-1))

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem single_curve_resolution_fiber_parameters (u w:C(OrientationCircle,Y)) {s:ℝ} {U:Set Y}
    (R:SurfaceCrossingResolution (circleRealParameter u) (fun t=>circleRealParameter u (s-t)) U)
    (small₁:8*R.scale<s) (small₂:8*R.scale<1-s) (travel:SingleCurveResolutionVisits u w R) :
    SpinFiberParam (⇑w) (spinResolvedMap (⇑u) (spinCutExterior spinCircleParameter (surgeryReverseMark s) R.scale) R.first R.second) :=by
  let δ:=R.scale
  let J:=Icc (2*δ) (s-2*δ)
  let L:=Icc (2*δ) (1-s-2*δ)
  let K:=Ioo (-1:ℝ) 2
  let A:=selfCrossingExteriorDuration δ s
  let B:=selfCrossingExteriorDuration δ (1-s)
  let H:=selfCrossingCurveDuration δ s
  let G:=selfCrossingCurveDuration δ (1-s)
  let T:=((A+3)+B)+3
  have hp:0<H:=selfCrossingCurveDuration_pos R.scale_pos small₁
  have gp:0<G:=selfCrossingCurveDuration_pos R.scale_pos small₂
  have hA:H=A+3:=rfl
  have gB:G=B+3:=rfl
  have teq:H+G=T:=by rw [hA,gB];dsimp [T];ring
  obtain ⟨c,ce,ci⟩:=spin_cut_interval_equiv R.scale_pos small₁
  obtain ⟨d,de,di⟩:=spin_cut_interval_equiv R.scale_pos small₂
  obtain ⟨b,ex₁,ex₂⟩:=selfCrossing_exterior_parameter_equivalence R.scale_pos small₂ small₁
  obtain ⟨z,zl,zr⟩:=surgery_circle_two_intervals hp gp
  let pair:((J⊕K)⊕(L⊕K)) ≃ OrientationCircle:=(Equiv.sumCongr c d).trans z
  let ext:J⊕L ≃ spinCutExterior spinCircleParameter (spinShiftedParameter s) δ:=
    (Equiv.sumCongr (Equiv.refl J) (surgeryClosedArcReverse δ (1-s))).trans ((Equiv.sumComm J L).trans b)
  let pack:= (Equiv.sumSumSumComm J K L K).trans (Equiv.sumCongr ext (Equiv.sumCongr surgeryOpenArmReverse (Equiv.refl K)))
  rw [surgery_reverse_cut]
  refine ⟨pair.symm.trans pack,?_⟩
  intro q
  obtain ⟨v,rfl⟩:=pair.surjective q
  change w (pair v)=spinResolvedMap _ _ _ _ (pack (pair.symm (pair v)))
  rw [Equiv.symm_apply_apply]
  obtain ⟨p,j,f,k⟩:=travel
  rcases v with (t|t)|(t|t)
  · change w (z (Sum.inl (c (Sum.inl t))))=u (b (Sum.inr t)).val
    obtain ⟨mem,ev⟩:=ce t
    rw [zl,teq,ex₂,p _ mem,ev]
    rfl
  · change w (z (Sum.inl (c (Sum.inr t))))=R.first (1-t.val)
    obtain ⟨mem,ev⟩:=ci t
    let a:=(c (Sum.inr t)).val
    change a∈Ioo A H at mem
    change a-A-1=t.val at ev
    have v:a=A+(a-A):=by ring
    rw [zl,teq]
    change w ((a/T:ℝ):OrientationCircle)=_
    rw [v,j _ ⟨by linarith [mem.1],by linarith [mem.2]⟩]
    congr 1;linarith
  · let r:=(surgeryClosedArcReverse δ (1-s)) t
    change w (z (Sum.inr (d (Sum.inl t))))=u (b (Sum.inl r)).val
    obtain ⟨mem,ev⟩:=de t
    rw [zr,teq,ex₁]
    let a:=(d (Sum.inl t)).val
    change δ*(a+2)=t.val at ev
    change w (((a+H)/T:ℝ):OrientationCircle)=_
    rw [show a+H=A+3+a by rw [hA];ring,f _ mem]
    have period:=circleRealParameter_periodic u (-(t.val))
    change circleRealParameter u (-δ*(a+2))=circleRealParameter u ((1-s-t.val)+s)
    rw [neg_mul,ev,show 1-s-t.val+s= -t.val+1 by ring,period]
  · change w (z (Sum.inr (d (Sum.inr t))))=R.second t.val
    obtain ⟨mem,ev⟩:=di t
    let a:=(d (Sum.inr t)).val
    change a∈Ioo B G at mem
    change a-B-1=t.val at ev
    rw [zr,teq]
    change w (((a+H)/T:ℝ):OrientationCircle)=_
    rw [show a+H=(A+3+B)+(a-B) by rw [hA];ring,k _ ⟨by linarith [mem.1],by linarith [mem.2]⟩,ev]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.single_curve_resolution_fiber_parameters
