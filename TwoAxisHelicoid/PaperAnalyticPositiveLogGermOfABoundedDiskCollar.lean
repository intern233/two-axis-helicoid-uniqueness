import TwoAxisHelicoid.PaperDerivativeOfAnAnalyticallyReflectedPositiveHeightAtTheSeam
import TwoAxisHelicoid.PaperLogDiskCollarContinuousExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology ComplexConjugate

/-- The genuine positive logarithmic coordinate has an analytic extension
with real nonnegative derivative across the original ideal side. -/
theorem a_bounded_round_disk_collar_has_a_genuine_positive_analytic_log_germ {u:ℂ→ℂ}{A C:ℝ}
    (ap:0<A)(cp:0<C)
    (an:∀z:ℂ,0<z.re→z.re<A→AnalyticAt ℂ u z)
    (unit:∀z:ℂ,0<z.re→z.re<A→‖u z‖<1)
    (defect:∀z:ℂ,0<z.re→z.re<A→1-‖u z‖≤C*z.re)
    {v:ℂ}(vn:‖v‖=1)(limit:Tendsto (fun t:ℝ=>u (t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 v)):
    ∃F:ℂ→ℂ,AnalyticAt ℂ F 0 ∧ F 0=0 ∧ (∃a:ℝ,0≤a ∧ HasDerivAt F (a:ℂ) 0) ∧
      ∀ᶠ z in 𝓝[{z:ℂ|0<z.re}] 0,F z=Complex.log (v/u z):=by
  obtain ⟨t,tp,ta,G,gc,ag,bn⟩:=log_disk_collar_continuous_extension ap cp an unit defect
  have vr:v≠0:=norm_pos_iff.mp (vn ▸ zero_lt_one)
  have cv:Tendsto (fun x:ℝ=>G (x:ℂ)) (𝓝[>] 0) (𝓝 (G 0)):=by
    exact (gc.tendsto 0).comp (show Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝[>] 0) (𝓝 0) from (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds)
  have centre:G 0=v:=tendsto_nhds_unique cv (limit.congr' (by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds tp)] with x xp xs
    exact (ag (x:ℂ) xp xs).symm))
  let q:=fun z=>v/G z
  have q0:q 0=1:=by change v/G 0=1;rw [centre,div_self vr]
  have qc:ContinuousAt q 0:=continuousAt_const.div gc.continuousAt (centre ▸ vr)
  have near:∀ᶠ z in 𝓝 (0:ℂ),G z≠0 ∧ q z∈slitPlane ∧ z.re<t:=by
    apply (gc.continuousAt.eventually_ne (centre ▸ vr)).and
    apply Filter.Eventually.and
    · exact qc (isOpen_slitPlane.mem_nhds (q0 ▸ one_mem_slitPlane))
    · exact Complex.continuous_re.continuousAt.preimage_mem_nhds (gt_mem_nhds (by simpa using tp:(0:ℂ).re<t))
  obtain ⟨D,dp,good⟩:=Metric.eventually_nhds_iff.mp near
  let B:=fun z=>Complex.log (q z)
  have H(z:ℂ)(hz:z∈ball (0:ℂ) D):G z≠0 ∧ q z∈slitPlane ∧ z.re<t:=good hz
  have bc:ContinuousOn B (ball 0 D):=by
    intro z hz
    exact ((continuousAt_clog (H z hz).2.1).comp (continuousAt_const.div gc.continuousAt (H z hz).1)).continuousWithinAt
  have ba(z:ℂ)(hz:z∈ball 0 D)(zp:0<z.re):DifferentiableAt ℂ B z:=by
    have gs:AnalyticAt ℂ G z:=(an _ zp ((H z hz).2.2.trans ta)).congr (by
      filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds zp),
        Complex.continuous_re.continuousAt.preimage_mem_nhds (gt_mem_nhds (H z hz).2.2)] with y yp yt
      exact (ag y yp yt).symm)
    exact ((analyticAt_const.div gs (H z hz).1).clog (H z hz).2.1).differentiableAt
  have eb(z:ℂ)(hz:z∈ball 0 D)(line:z.re=0):(B z).re=0:=by
    change (Complex.log (v/G z)).re=0
    rw [Complex.log_re,norm_div,vn,bn z line,div_one,Real.log_one]
  obtain ⟨F,fa,agrees,_⟩:=analytic_reflection_of_a_pure_imaginary_trace dp bc ba eb
  have fz:F 0=0:=by rw [agrees _ (by simp),show B 0=Complex.log (q 0) by rfl,q0,Complex.log_one]
  have id(t':ℝ): (I*(t':ℂ)).re=0:=by simp
  have edge:∀ᶠ x:ℝ in 𝓝 0,(F (I*(x:ℂ))).re=0:=by
    have ca:Continuous (fun x:ℝ=>I*(x:ℂ)):=by fun_prop
    have tend:Tendsto (fun x:ℝ=>I*(x:ℂ)) (𝓝 0) (𝓝 0):=by simpa using ca.tendsto 0
    filter_upwards [tend (ball_mem_nhds _ dp)] with x hx
    rw [agrees _ (id x).ge];exact eb _ hx (id x)
  have side:∀ᶠ x:ℝ in 𝓝[>] 0,0≤(F (x:ℂ)).re:=by
    have co:Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝[>] 0) (𝓝 0):=by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin,co (ball_mem_nhds _ dp)] with x xp hx
    change 0<x at xp
    rw [agrees _ (by simpa using xp.le)]
    change 0≤(Complex.log (v/G (x:ℂ))).re
    rw [Complex.log_re,norm_div,vn]
    apply Real.log_nonneg
    apply (one_le_div (norm_pos_iff.mpr (H _ hx).1)).mpr
    rw [ag _ xp (H _ hx).2.2];exact (unit _ xp ((H _ hx).2.2.trans ta)).le
  refine ⟨F,fa,fz,derivative_at_zero_of_positive_imaginary_boundary_germ fa fz edge side,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) dp)] with z zp hz
  rw [agrees _ (show 0<z.re from zp).le]
  change Complex.log (v/G z)=_
  rw [ag _ zp (H _ hz).2.2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_bounded_round_disk_collar_has_a_genuine_positive_analytic_log_germ
