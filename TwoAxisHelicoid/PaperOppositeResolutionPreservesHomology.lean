import TwoAxisHelicoid.PaperSingleCurveResolutionParameters
import TwoAxisHelicoid.PaperSingleCurveResolutionHomologyCuts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function CategoryTheory
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem single_curve_opposite_resolution_homology (u w:C(OrientationCircle,Y)) {s:ℝ} {U:Set Y}
    (R:SurfaceCrossingResolution (circleRealParameter u) (fun t=>circleRealParameter u (s-t)) U)
    (simple:IsSimplyConnected U) (small₁:8*R.scale<s) (small₂:8*R.scale<1-s)
    (old₁:∀t ∈ Icc (-2*R.scale) (2*R.scale),circleRealParameter u t∈U)
    (old₂:∀t ∈ Icc (-2*R.scale) (2*R.scale),circleRealParameter u (s+t)∈U)
    (travel:SingleCurveResolutionVisits u w R) :
    geometricCircleHomologyClass w=geometricCircleHomologyClass u :=by
  let δ:=R.scale
  let A:=selfCrossingExteriorDuration δ s
  let B:=selfCrossingExteriorDuration δ (1-s)
  let T:=((A+3)+B)+3
  have pos:0<δ:=R.scale_pos
  have la:δ*(A+4)=s:=by dsimp [A,selfCrossingExteriorDuration];field_simp;ring
  have lb:δ*(B+4)=1-s:=by dsimp [B,selfCrossingExteriorDuration];field_simp;ring
  have a:0<A:=by by_contra! h;nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le h]
  have b:0<B:=by by_contra! h;nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le h]
  have Tpos:0<T:=by dsimp [T];linarith
  obtain ⟨p,j,q,k⟩:=travel
  let f:=circleRealParameter u
  let g:=circleRealParameter w
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex Y).homologyι 1)).mp inferInstance
  rw [geometricCircleHomologyClass_edge,geometricCircleHomologyClass_edge]
  apply single_curve_reversal_local_homology f g (circleRealParameter_periodic u) (circleRealParameter_periodic w)
    (2*δ) (s-2*δ) (s+2*δ) (1-2*δ) (A/T) ((A+3)/T) ((A+3+B)/T) _ _ simple
  · rintro _ ⟨t,rfl⟩
    rw [affineCurveSegment_apply]
    let v:=(1-t.val)*(s-2*δ)+t.val*(s+2*δ)-s
    rw [show (1-t.val)*(s-2*δ)+t.val*(s+2*δ)=s+v by dsimp [v];ring]
    exact old₂ v ⟨by dsimp [v];nlinarith [mul_nonneg pos.le t.property.1],by dsimp [v];nlinarith [mul_nonneg pos.le (sub_nonneg.mpr t.property.2)]⟩
  · rintro _ ⟨t,rfl⟩
    rw [affineCurveSegment_apply]
    let v:=(1-t.val)*(2*δ+1)+t.val*(1-2*δ)-1
    rw [show (1-t.val)*(2*δ+1)+t.val*(1-2*δ)=v+1 by dsimp [v];ring,circleRealParameter_periodic]
    exact old₁ v ⟨by dsimp [v];nlinarith [mul_nonneg pos.le (sub_nonneg.mpr t.property.2)],by dsimp [v];nlinarith [mul_nonneg pos.le t.property.1]⟩
  · rintro _ ⟨t,rfl⟩
    rw [affineCurveSegment_apply]
    have h:3*t.val∈Icc (0:ℝ) 3:=⟨by nlinarith [t.property.1],by nlinarith [t.property.2]⟩
    change w (((1-t.val)*(A/T)+t.val*((A+3)/T):ℝ):OrientationCircle)∈U
    rw [show (1-t.val)*(A/T)+t.val*((A+3)/T)=(A+3*t.val)/T by ring,j _ h]
    exact R.first_in _ ⟨by linarith [h.2],by linarith [h.1]⟩
  · rintro _ ⟨t,rfl⟩
    rw [affineCurveSegment_apply]
    let v:=3*(1-t.val)
    have h:v∈Icc (0:ℝ) 3:=⟨by dsimp [v];linarith [t.property.2],by dsimp [v];linarith [t.property.1]⟩
    change w (((1-t.val)*1+t.val*((A+3+B)/T):ℝ):OrientationCircle)∈U
    rw [show (1-t.val)*1+t.val*((A+3+B)/T)=(A+3+B+v)/T by field_simp [Tpos.ne'];dsimp [T,v];ring,k _ h]
    exact R.second_in _ ⟨by linarith [h.1],by linarith [h.2]⟩
  · intro t
    rw [affineCurveSegment_apply,affineCurveSegment_apply]
    have h:t.val*A∈Icc (0:ℝ) A:=⟨mul_nonneg t.property.1 a.le,by nlinarith [mul_nonneg a.le (sub_nonneg.mpr t.property.2)]⟩
    change w (((1-t.val)*0+t.val*(A/T):ℝ):OrientationCircle)=_
    rw [show (1-t.val)*0+t.val*(A/T)=(t.val*A)/T by ring,p _ h]
    apply congrArg f
    linear_combination t.val*la
  · intro t
    rw [affineCurveSegment_apply,affineCurveSegment_apply]
    have h:t.val*B∈Icc (0:ℝ) B:=⟨mul_nonneg t.property.1 b.le,by nlinarith [mul_nonneg b.le (sub_nonneg.mpr t.property.2)]⟩
    change w (((1-t.val)*((A+3)/T)+t.val*((A+3+B)/T):ℝ):OrientationCircle)=_
    rw [show (1-t.val)*((A+3)/T)+t.val*((A+3+B)/T)=(A+3+t.val*B)/T by ring,q _ h]
    have e:(1-t.val)*(1-2*δ)+t.val*(s+2*δ) = -δ*(t.val*B+2)+1:=by linear_combination t.val*lb
    rw [e]
    exact (circleRealParameter_periodic u _).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.single_curve_opposite_resolution_homology
