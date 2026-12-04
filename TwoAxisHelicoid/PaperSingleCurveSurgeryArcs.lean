import TwoAxisHelicoid.PaperGeneralSpinHomologyClauses

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Extend a resolving arc by the adjacent germs, so the joins have matching
germs on both sides of their endpoints. On the closed [-1,2] its map agrees
with the given resolving arc. -/
def surgeryExtendArm {X : Type*} (l k r : ℝ → X) (t : ℝ) : X :=
  if t < -(1/2:ℝ) then l t else if 3/2 < t then r t else k t

theorem surgeryExtendArm_agrees {X : Type*} (l k r : ℝ → X)
    (left : ∀t∈Icc (-1:ℝ) 0,k t=l t) (right : ∀t∈Icc (1:ℝ) 2,k t=r t) :
    ∀t∈Icc (-1:ℝ) 2,surgeryExtendArm l k r t=k t :=by
  intro t ht
  unfold surgeryExtendArm
  split_ifs with a b
  · exact (left t ⟨ht.1,by linarith⟩).symm
  · exact (right t ⟨by linarith,ht.2⟩).symm
  · rfl

theorem surgeryExtendArm_germs {X : Type*} (l k r : ℝ → X) :
    surgeryExtendArm l k r =ᶠ[𝓝 (-1:ℝ)] l ∧ surgeryExtendArm l k r =ᶠ[𝓝 (2:ℝ)] r :=by
  constructor
  · filter_upwards [gt_mem_nhds (show (-1:ℝ)< -(1/2:ℝ) by norm_num)] with t a
    simp only [surgeryExtendArm,ite_eq_left a]
  · filter_upwards [lt_mem_nhds (show (3/2:ℝ)<2 by norm_num)] with t b
    simp only [surgeryExtendArm,ite_eq_right (show ¬t< -(1/2:ℝ) by linarith),ite_eq_left b]

theorem surgeryExtendArm_regular (l k r : ℝ → Y)
    (rl:∀t,SmoothRegularSurfaceGerm l t) (rr:∀t,SmoothRegularSurfaceGerm r t)
    (rk:∀t∈Icc (-1:ℝ) 2,SmoothRegularSurfaceGerm k t)
    (left : ∀t∈Icc (-1:ℝ) 0,k t=l t) (right : ∀t∈Icc (1:ℝ) 2,k t=r t) :
    ∀t∈Icc (-1:ℝ) 2,SmoothRegularSurfaceGerm (surgeryExtendArm l k r) t :=by
  intro t ht
  rcases ht.1.eq_or_lt with eq|a
  · rw [←eq];exact (rl _).congr (surgeryExtendArm_germs l k r).1
  rcases ht.2.eq_or_lt with eq|b
  · rw [eq];exact (rr _).congr (surgeryExtendArm_germs l k r).2
  apply (rk t ht).congr
  filter_upwards [Icc_mem_nhds a b] with u hu
  exact surgeryExtendArm_agrees l k r left right u hu

theorem surgery_affine_regular {f : ℝ→Y} (regular : ∀t,SmoothRegularSurfaceGerm f t)
    (a b:ℝ) (nz:a≠0) (t:ℝ) : SmoothRegularSurfaceGerm (fun z=>f (a*z+b)) t :=by
  apply (regular (a*t+b)).reparam (g:=fun z:ℝ=>a*z+b) (by fun_prop)
  have h:=((hasDerivAt_id' t).const_mul a).add_const b
  rw [h.deriv,mul_one];exact nz

theorem surgery_scaled_shift_regular {f : ℝ→Y} (regular : ∀t,SmoothRegularSurfaceGerm f t)
    (a b:ℝ) (nz:a≠0) (t:ℝ) : SmoothRegularSurfaceGerm (fun z=>f (a*(z+b))) t :=by
  simpa only [mul_add] using surgery_affine_regular regular a (a*b) nz t

/-- Smooth opposite-direction traversal of the first local reconnection. -/
def surgeryFirstArm {f g : ℝ→Y} {U:Set Y} (R:SurfaceCrossingResolution f g U) :=
  surgeryExtendArm (fun t=>f (R.scale*(t-1))) R.first (fun t=>g (R.scale*t))

def surgerySecondArm {f g : ℝ→Y} {U:Set Y} (R:SurfaceCrossingResolution f g U) :=
  surgeryExtendArm (fun t=>g (R.scale*(t-1))) R.second (fun t=>f (R.scale*t))

theorem surgery_first_arm_regular {f g : ℝ→Y} {U:Set Y} (R:SurfaceCrossingResolution f g U)
    (rf:∀t,SmoothRegularSurfaceGerm f t) (rg:∀t,SmoothRegularSurfaceGerm g t) :
    ∀t∈Icc (-1:ℝ) 2,SmoothRegularSurfaceGerm (surgeryFirstArm R) t :=by
  apply surgeryExtendArm_regular _ _ _ (surgery_scaled_shift_regular rf R.scale (-1) R.scale_pos.ne')
    (by simpa using surgery_scaled_shift_regular rg R.scale 0 R.scale_pos.ne') _ R.first_left R.first_right
  intro t ht
  apply SmoothRegularSurfaceGerm.of_fixed_chart (f 0) (R.first_chart t ht) (R.first_smooth t ht)
  intro h
  exact crossingTangentCone_missing_zero _ _ (h ▸ R.first_velocity t ht)

theorem surgery_second_arm_regular {f g : ℝ→Y} {U:Set Y} (R:SurfaceCrossingResolution f g U)
    (rf:∀t,SmoothRegularSurfaceGerm f t) (rg:∀t,SmoothRegularSurfaceGerm g t) :
    ∀t∈Icc (-1:ℝ) 2,SmoothRegularSurfaceGerm (surgerySecondArm R) t :=by
  apply surgeryExtendArm_regular _ _ _ (surgery_scaled_shift_regular rg R.scale (-1) R.scale_pos.ne')
    (by simpa using surgery_scaled_shift_regular rf R.scale 0 R.scale_pos.ne') _ R.second_left R.second_right
  intro t ht
  apply SmoothRegularSurfaceGerm.of_fixed_chart (f 0) (R.second_chart t ht) (R.second_smooth t ht)
  intro h
  exact crossingTangentCone_missing_zero _ _ (h ▸ R.second_velocity t ht)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.surgery_first_arm_regular
#print axioms TwoAxisHelicoid.Paper.surgery_second_arm_regular
