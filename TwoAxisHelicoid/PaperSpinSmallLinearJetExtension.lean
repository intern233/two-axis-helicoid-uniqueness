import TwoAxisHelicoid.PaperSpinUniformScaledDiskCutoff
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
abbrev SpinPlaneLinear:=ℂ→L[ℝ]ℂ

def SpinRealizedLinearJet (R:ℝ) (T:SpinPlaneLinear):Prop:=
  ∃ H:ℂ ≃ₘ^∞⟮Rp,Rp⟯ ℂ,(H:ℂ→ℂ)=ᶠ[𝓝 0] T ∧ ∀x,R≤‖x‖→H x=x

theorem spin_identity_linear_jet (R:ℝ):SpinRealizedLinearJet R (ContinuousLinearMap.id ℝ ℂ):=
  ⟨Diffeomorph.refl Rp ℂ ∞,Filter.EventuallyEq.rfl,fun _ _=>rfl⟩

theorem SpinRealizedLinearJet.comp {R:ℝ} {T S:SpinPlaneLinear} (s:SpinRealizedLinearJet R S)
    (t:SpinRealizedLinearJet R T):SpinRealizedLinearJet R (S.comp T):=by
  obtain ⟨F,eF,offF⟩:=t
  obtain ⟨G,eG,offG⟩:=s
  have t0:T 0=0:=map_zero _
  refine ⟨F.trans G,?_,fun x hx=>(congrArg G (offF x hx)).trans (offG x hx)⟩
  have ht:Tendsto T (𝓝 0) (𝓝 0):=by simpa only [t0] using (T.continuous.continuousAt (x:=0)).tendsto
  filter_upwards [eF,ht eG] with x fx gx
  exact (congrArg G fx).trans gx

/-- A uniform neighborhood of the identity in the full real matrix space
extends on an arbitrarily prescribed support disk. -/
theorem spin_linear_extensions_near_identity {R:ℝ} (rp:0<R):
    ∀ᶠ T:SpinPlaneLinear in 𝓝 (ContinuousLinearMap.id ℝ ℂ),SpinRealizedLinearJet R T := by
  obtain ⟨C,cp,boundC⟩:=spinScaledDiskCutoff_derivative_bound
  let e:ℝ:=1/(2*(1+C))
  have ep:0<e:=by dsimp [e];positivity
  filter_upwards [ball_mem_nhds (ContinuousLinearMap.id ℝ ℂ) ep] with T ht
  let D:=T-ContinuousLinearMap.id ℝ ℂ
  have dn:‖D‖≤e:=by exact (show ‖D‖<e from (dist_eq_norm T _).symm ▸ ht).le
  let b:=spinScaledDiskCutoff R
  let g:=fun x:ℂ=>b x • D x
  have sb:=spinScaledDiskCutoff_smooth R
  have sg:ContDiff ℝ ∞ g:=sb.smul D.contDiff
  have off {x:ℂ} (large:R≤‖x‖):g x=0:=by change b x • D x=0;rw [show b x=0 from spinScaledDiskCutoff_zero rp large,zero_smul]
  have bound (x:ℂ):‖fderiv ℝ g x‖≤1/2:=by
    by_cases inside:‖x‖≤R
    · have der:fderiv ℝ g x=b x • D+(fderiv ℝ b x).smulRight (D x):=
        ((sb.differentiable (by simp) x).hasFDerivAt.smul D.hasFDerivAt).fderiv
      rw [der]
      obtain ⟨b0,b1⟩:=spinScaledDiskCutoff_interval R x
      calc
        _≤‖b x • D‖+‖(fderiv ℝ b x).smulRight (D x)‖:=norm_add_le _ _
        _≤1*e+(C/R)*(e*R):=by
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b0,ContinuousLinearMap.norm_smulRight_apply]
          exact add_le_add (mul_le_mul b1 dn (norm_nonneg _) zero_le_one)
            (mul_le_mul (boundC R rp x) ((D.le_opNorm x).trans (mul_le_mul dn inside (norm_nonneg _) ep.le))
              (norm_nonneg _) (by positivity))
        _=1/2:=by dsimp [e];field_simp
    · have eq:g=ᶠ[𝓝 x] 0:=by filter_upwards [continuous_norm.continuousAt (Ioi_mem_nhds (lt_of_not_ge inside))] with z zh using off (le_of_lt zh)
      rw [eq.fderiv_eq (𝕜:=ℝ)];norm_num
  refine ⟨spinSmallDisplacement g sg bound,?_,?_⟩
  · filter_upwards [ball_mem_nhds (0:ℂ) (half_pos rp)] with x hx
    have small:‖x‖≤R/2:=by simpa only [mem_closedBall,dist_zero_right] using (show x∈closedBall (0:ℂ) (R/2) from ball_subset_closedBall hx)
    rw [spinSmallDisplacement_apply]
    change x+b x • (T x-x)=T x
    rw [show b x=1 from spinScaledDiskCutoff_one rp small,one_smul];abel
  · intro x hx
    rw [spinSmallDisplacement_apply,off hx,add_zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_linear_extensions_near_identity
