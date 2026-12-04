import TwoAxisHelicoid.PaperSpinUniformScaledDiskCutoff
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)

/-- An arbitrary smooth planar germ fixing zero with identity derivative
extends to a compactly supported diffeomorphism in any prescribed disk. -/
theorem spin_extend_identity_jet {f:ℂ→ℂ} (center:f 0=0)
    (sm:∀ᶠ x in 𝓝 0,ContDiffAt ℝ ∞ f x) (jet:fderiv ℝ f 0=ContinuousLinearMap.id ℝ ℂ)
    {R:ℝ} (Rpos:0<R):∃ H:ℂ ≃ₘ^∞⟮Rp,Rp⟯ ℂ,(H:ℂ→ℂ)=ᶠ[𝓝 0] f ∧ ∀x,R≤‖x‖→H x=x := by
  let d:=fun x:ℂ=>f x-x
  have dz:d 0=0:=by simp [d,center]
  have sd:∀ᶠ x in 𝓝 0,ContDiffAt ℝ ∞ d x:=sm.mono (fun x h=>h.sub contDiffAt_id)
  have der0:fderiv ℝ d 0=0:=by
    change fderiv ℝ (f-id) 0=0
    rw [fderiv_sub (sm.self_of_nhds.differentiableAt (by simp)) differentiableAt_id,fderiv_id,jet,sub_self]
  obtain ⟨C,cp,boundC⟩:=spinScaledDiskCutoff_derivative_bound
  let e:ℝ:=1/(2*(1+C))
  have ep:0<e:=by dsimp [e];positivity
  have norm0:‖fderiv ℝ d 0‖<e:=by simpa only [der0,norm_zero] using ep
  have nb:=((sd.self_of_nhds.continuousAt_fderiv (by simp)).norm) (Iio_mem_nhds norm0)
  obtain ⟨s,sp,good⟩:=Metric.mem_nhds_iff.mp (Filter.Eventually.and sd nb)
  let r:=min R s/2
  have rp:0<r:=half_pos (lt_min Rpos sp)
  have rs:r<s:=(half_lt_self (lt_min Rpos sp)).trans_le (min_le_right _ _)
  have rR:r<R:=(half_lt_self (lt_min Rpos sp)).trans_le (min_le_left _ _)
  have info (x:ℂ) (xh:x∈closedBall (0:ℂ) r):ContDiffAt ℝ ∞ d x ∧ ‖fderiv ℝ d x‖<e:=
    good (closedBall_subset_ball rs xh)
  let b:=spinScaledDiskCutoff r
  let g:=fun x:ℂ=>b x • d x
  have bg:=spinScaledDiskCutoff_smooth r
  have off {x:ℂ} (big:r≤‖x‖):g x=0:=by change b x • d x=0;rw [show b x=0 from spinScaledDiskCutoff_zero rp big,zero_smul]
  have offN (x:ℂ) (out:x∉closedBall (0:ℂ) r):g=ᶠ[𝓝 x] 0:=by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds out] with z hz
    exact off (le_of_lt (lt_of_not_ge (fun b=>hz (by simpa only [mem_closedBall,dist_zero_right] using b))))
  have sg:ContDiff ℝ ∞ g:=by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases h:x∈closedBall (0:ℂ) r
    · exact bg.contDiffAt.smul (info x h).1
    · exact contDiffAt_const.congr_of_eventuallyEq (offN x h)
  have bound (x:ℂ):‖fderiv ℝ g x‖≤1/2:=by
    by_cases hx:x∈closedBall (0:ℂ) r
    · have dd:‖d x‖≤e*r:=by
        have est:=(convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_fderiv_le
          (fun y hy=>(info y hy).1.differentiableAt (by simp)) (fun y hy=>(info y hy).2.le)
          (mem_closedBall_self rp.le) hx
        rw [dz,sub_zero,sub_zero] at est
        exact est.trans (mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall,dist_zero_right] using hx) ep.le)
      have der:fderiv ℝ g x=b x • fderiv ℝ d x+(fderiv ℝ b x).smulRight (d x):=
        fderiv_smul (bg.differentiable (by simp) x) ((info x hx).1.differentiableAt (by simp))
      rw [der]
      obtain ⟨b0,b1⟩:=spinScaledDiskCutoff_interval r x
      calc
        _≤‖b x • fderiv ℝ d x‖+‖(fderiv ℝ b x).smulRight (d x)‖:=norm_add_le _ _
        _≤1*e+(C/r)*(e*r):=by
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b0,ContinuousLinearMap.norm_smulRight_apply]
          exact add_le_add (mul_le_mul b1 (info x hx).2.le (norm_nonneg _) zero_le_one)
            (mul_le_mul (boundC r rp x) dd (norm_nonneg _) (by positivity))
        _=1/2:=by dsimp [e];field_simp
    · rw [(offN x hx).fderiv_eq (𝕜:=ℝ)];norm_num
  refine ⟨spinSmallDisplacement g sg bound,?_,?_⟩
  · filter_upwards [ball_mem_nhds (0:ℂ) (half_pos rp)] with x hx
    rw [spinSmallDisplacement_apply]
    have smx:‖x‖≤r/2:=by simpa only [mem_closedBall,dist_zero_right] using (show x∈closedBall (0:ℂ) (r/2) from ball_subset_closedBall hx)
    change x+b x • (f x-x)=f x
    rw [show b x=1 from spinScaledDiskCutoff_one rp smx,one_smul];abel
  · intro x hx
    rw [spinSmallDisplacement_apply,off (rR.le.trans hx),add_zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_extend_identity_jet
