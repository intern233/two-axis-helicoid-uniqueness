import TwoAxisHelicoid.PaperSingleCurveSurgeryArcs
import TwoAxisHelicoid.PaperSingleCurveFourSegments

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Paired reconnections of a transverse self-intersection which produce
one closed curve: the second retained part of the original curve is travelled
backwards. All four pieces are given with their actual time parameters. -/
theorem single_curve_opposite_resolution {f:ℝ→Y} {s:ℝ} {U:Set Y}
    (R:SurfaceCrossingResolution f (fun t=>f (s-t)) U) (rf:∀t,SmoothRegularSurfaceGerm f t)
    (per:Periodic f 1) (small₁:8*R.scale<s) (small₂:8*R.scale<1-s):
    let δ:=R.scale
    let A:=selfCrossingExteriorDuration δ s
    let B:=selfCrossingExteriorDuration δ (1-s)
    let T:=((A+3)+B)+3
    ∃w:RegularSpinCurve Y,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map) ∧
      (∀t∈Icc 0 A,w.map ((t/T:ℝ):OrientationCircle)=f (δ*(t+2))) ∧
      (∀t∈Icc (0:ℝ) 3,w.map (((A+t)/T:ℝ):OrientationCircle)=R.first (2-t)) ∧
      (∀t∈Icc 0 B,w.map ((((A+3)+t)/T:ℝ):OrientationCircle)=f (-δ*(t+2))) ∧
      (∀t∈Icc (0:ℝ) 3,w.map ((((A+3+B)+t)/T:ℝ):OrientationCircle)=R.second (t-1)) :=by
  intro δ A B T
  let g (t:ℝ):=f (s-t)
  have rg:∀t,SmoothRegularSurfaceGerm g t:=by
    intro t
    simpa only [neg_one_mul,neg_add_eq_sub] using surgery_affine_regular rf (-1) s (by norm_num) t
  have pos:0<δ:=R.scale_pos
  have la:δ*(A+4)=s:=by dsimp [A,selfCrossingExteriorDuration];field_simp;ring
  have lb:δ*(B+4)=1-s:=by dsimp [B,selfCrossingExteriorDuration];field_simp;ring
  have ap:0<A:=by by_contra! h;nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le h]
  have bp:0<B:=by by_contra! h;nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le h]
  let P:SpinSmoothSegment Y:=⟨A,ap,fun t=>f (δ*(t+2)),fun t _=>surgery_scaled_shift_regular rf δ 2 pos.ne' t⟩
  let Q:SpinSmoothSegment Y:=⟨B,bp,fun t=>f (-δ*(t+2)),fun t _=>surgery_scaled_shift_regular rf (-δ) 2 (neg_ne_zero.mpr pos.ne') t⟩
  let J:SpinSmoothSegment Y:={
    duration:=3, positive:=by norm_num
    path:=fun t=>surgeryFirstArm R (2-t)
    regular:=by
      intro t ht
      apply (surgery_first_arm_regular R rf rg _ ⟨by linarith [ht.2],by linarith [ht.1]⟩).reparam (g:=fun q:ℝ=>2-q) (by fun_prop)
      simp }
  let K:SpinSmoothSegment Y:={
    duration:=3, positive:=by norm_num
    path:=fun t=>surgerySecondArm R (t-1)
    regular:=by
      intro t ht
      apply (surgery_second_arm_regular R rf rg _ ⟨by linarith [ht.1],by linarith [ht.2]⟩).reparam (g:=fun q:ℝ=>q-1) (by fun_prop)
      simp }
  have m₁:P.Matches J:=by
    have tnd:Tendsto (fun t:ℝ=>2-t) (𝓝 0) (𝓝 2):=by simpa [ContinuousAt] using (continuous_const.sub continuous_id).continuousAt (f:=fun t:ℝ=>2-t) (x:=0)
    filter_upwards [((surgeryExtendArm_germs _ R.first _).2.comp_tendsto tnd:
        ∀ᶠ t in 𝓝 (0:ℝ),surgeryFirstArm R (2-t)=f (s-δ*(2-t)))] with t ht
    change surgeryFirstArm R (2-t)=f (s-δ*(2-t)) at ht
    change f (δ*(A+t+2))=surgeryFirstArm R (2-t)
    rw [ht];congr 1;nlinarith only [la]
  have m₂:J.Matches Q:=by
    have tnd:Tendsto (fun t:ℝ=>2-(3+t)) (𝓝 0) (𝓝 (-1)):=
      by rw [show (-1:ℝ)=2-(3+0) by norm_num];exact (continuous_const.sub (continuous_const.add continuous_id)).continuousAt (f:=fun t:ℝ=>2-(3+t)) (x:=0)
    filter_upwards [((surgeryExtendArm_germs _ R.first _).1.comp_tendsto tnd:
        ∀ᶠ t in 𝓝 (0:ℝ),surgeryFirstArm R (2-(3+t))=f (δ*((2-(3+t))-1)))] with t ht
    change surgeryFirstArm R (2-(3+t))=f (δ*((2-(3+t))-1)) at ht
    change surgeryFirstArm R (2-(3+t))=f (-δ*(t+2))
    rw [ht];congr 1;ring
  have m₃:Q.Matches K:=by
    have tnd:Tendsto (fun t:ℝ=>t-1) (𝓝 0) (𝓝 (-1)):=by simpa [ContinuousAt] using (continuous_id.sub continuous_const).continuousAt (f:=fun t:ℝ=>t-1) (x:=0)
    filter_upwards [((surgeryExtendArm_germs _ R.second _).1.comp_tendsto tnd:
        ∀ᶠ t in 𝓝 (0:ℝ),surgerySecondArm R (t-1)=f (s-δ*((t-1)-1)))] with t ht
    change surgerySecondArm R (t-1)=f (s-δ*((t-1)-1)) at ht
    change f (-δ*(B+t+2))=surgerySecondArm R (t-1)
    rw [ht,show s-δ*((t-1)-1)= -δ*(B+t+2)+1 by nlinarith only [lb],per]
  have m₄:K.Matches P:=by
    have tnd:Tendsto (fun t:ℝ=>3+t-1) (𝓝 0) (𝓝 2):=by rw [show (2:ℝ)=3+0-1 by norm_num];exact ((continuous_const.add continuous_id).sub continuous_const).continuousAt (f:=fun t:ℝ=>3+t-1) (x:=0)
    filter_upwards [((surgeryExtendArm_germs _ R.second _).2.comp_tendsto tnd:
        ∀ᶠ t in 𝓝 (0:ℝ),surgerySecondArm R (3+t-1)=f (δ*(3+t-1)))] with t ht
    change surgerySecondArm R (3+t-1)=f (δ*(3+t-1)) at ht
    change surgerySecondArm R (3+t-1)=f (δ*(t+2))
    rw [ht];congr 1;ring
  obtain ⟨w,sm,p,j,q,k⟩:=SpinSmoothSegment.close_four_visits P J Q K m₁ m₂ m₃ m₄
  refine ⟨w,sm,p,?_,q,?_⟩
  · intro t ht
    apply (j t ht).trans
    exact surgeryExtendArm_agrees _ R.first _ R.first_left R.first_right _ ⟨by linarith [ht.2],by linarith [ht.1]⟩
  · intro t ht
    apply (k t ht).trans
    exact surgeryExtendArm_agrees _ R.second _ R.second_left R.second_right _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.single_curve_opposite_resolution
