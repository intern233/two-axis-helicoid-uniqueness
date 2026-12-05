import TwoAxisHelicoid.PaperAnnularInnerBoundaryPowerDistortion
import TwoAxisHelicoid.PaperLogDiskCollarContinuousExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology
/-- Full two-dimensional limit of a holomorphic collar map at every
point of the round ideal boundary, with the limiting radius retained. -/
theorem analytic_round_collar_has_ideal_limit {f:ℂ→ℂ}{r b M:ℝ}
    (rp:0<r)(rb:r<b)
    (an:∀z:ℂ,r<‖z‖→ ‖z‖≤b→ AnalyticAt ℂ f z)
    (target:∀z:ℂ,r<‖z‖→ ‖z‖≤b→ r < ‖f z‖)
    (outer:∀z:ℂ,‖z‖=b→ ‖f z‖≤M)
    (innerLimit:∀ε:ℝ,0<ε→∃t:ℝ,r<t ∧ ∀z:ℂ,r<‖z‖→ ‖z‖<t→ ‖f z‖≤r+ε)
    {p:ℂ}(ep:‖p‖=r):∃v:ℂ,‖v‖=r ∧ Tendsto f (𝓝[{z:ℂ|r<‖z‖}] p) (𝓝 v):=by
  obtain ⟨n,power⟩:=annular_inner_boundary_power_distortion rp rb
    (fun z a b=>(an z a b).differentiableAt) outer innerLimit
  let A:=Real.log (b/r)
  have ap:0<A:=Real.log_pos ((one_lt_div rp).mpr rb)
  have pn:p≠0:=norm_pos_iff.mp (ep ▸ rp)
  let P(w:ℂ):=p*Complex.exp w
  have size(w:ℂ):‖P w‖=r*Real.exp w.re:=by change ‖p*Complex.exp w‖=_;rw [norm_mul,ep,norm_exp]
  have inside(w:ℂ)(x:0<w.re)(y:w.re<A):r<‖P w‖ ∧ ‖P w‖<b:=by
    rw [size]
    have hi:Real.exp w.re<b/r:=by
      rwa [←Real.exp_log (div_pos (rp.trans rb) rp),Real.exp_lt_exp]
    exact ⟨lt_mul_of_one_lt_right rp (Real.one_lt_exp_iff.mpr x),by
      have cut:=(lt_div_iff₀ rp).mp hi;linarith only [cut,mul_comm r (Real.exp w.re)]⟩
  let u(w:ℂ):ℂ:=(r:ℂ)/f (P w)
  have uN(w:ℂ):‖u w‖=r/‖f (P w)‖:=by change ‖(r:ℂ)/f (P w)‖=_;rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  have pf(w:ℂ)(x:0<w.re)(y:w.re<A):r<‖f (P w)‖:=target _ (inside w x y).1 (inside w x y).2.le
  have ua(w:ℂ)(x:0<w.re)(y:w.re<A):AnalyticAt ℂ u w:=analyticAt_const.div
    ((an _ (inside w x y).1 (inside w x y).2.le).comp (analyticAt_const.mul analyticAt_id.cexp))
    (norm_pos_iff.mp (rp.trans (pf w x y)))
  have uu(w:ℂ)(x:0<w.re)(y:w.re<A):‖u w‖<1:=by
    rw [uN,div_lt_one (rp.trans (pf w x y))];exact pf w x y
  have defect(w:ℂ)(x:0<w.re)(y:w.re<A):1-‖u w‖≤((n:ℝ)+1)*w.re:=by
    have bound:=power (P w) (inside w x y).1 (inside w x y).2.le
    rw [size,mul_div_cancel_left₀ _ rp.ne',←Real.exp_nat_mul] at bound
    have greater:Real.exp (-((n:ℝ)*w.re))≤‖u w‖:=by
      rw [Real.exp_neg,uN]
      rw [←one_div,div_le_div_iff₀ (Real.exp_pos _) (rp.trans (pf w x y)),one_mul]
      exact bound
    linarith [Real.add_one_le_exp (-((n:ℝ)*w.re))]
  obtain ⟨t,tp,_,G,gc,ag,bn⟩:=log_disk_collar_continuous_extension ap
    (by linarith [Nat.cast_nonneg (α:=ℝ) n]:(0:ℝ)<(n:ℝ)+1) ua uu defect
  have gz:‖G 0‖=1:=bn 0 zero_re
  have gn:G 0≠0:=norm_pos_iff.mp (gz ▸ zero_lt_one)
  let V:Set ℂ:={z|r<‖z‖}
  let ℓ(z:ℂ):ℂ:=Complex.log (z/p)
  have shift:ContinuousAt ℓ p:=(continuousAt_clog (by rw [div_self pn];exact one_mem_slitPlane)).comp (continuousAt_id.div_const p)
  have at0:ℓ p=0:=by simp [ℓ]
  have lim:Tendsto ℓ (𝓝[V] p) (𝓝 0):=at0 ▸ shift.continuousWithinAt.tendsto
  have cmp:Tendsto (fun z:ℂ=>(r:ℂ)/G (ℓ z)) (𝓝[V] p) (𝓝 ((r:ℂ)/G 0)):=tendsto_const_nhds.div
    (gc.continuousAt.tendsto.comp lim) gn
  refine ⟨(r:ℂ)/G 0,by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,gz,div_one],cmp.congr' ?_⟩
  have re:Tendsto (fun z:ℂ=>(ℓ z).re) (𝓝[V] p) (𝓝 0):=by simpa only [zero_re,Function.comp_def] using (Complex.continuous_re.continuousAt.tendsto.comp lim)
  filter_upwards [self_mem_nhdsWithin,re.eventually (gt_mem_nhds tp)] with z hz near
  have lo:r<‖z‖:=hz
  have zn:z≠0:=norm_pos_iff.mp (rp.trans lo)
  have xpos:0<(ℓ z).re:=by change 0<(Complex.log (z/p)).re;rw [log_re,norm_div,ep];exact Real.log_pos ((one_lt_div rp).mpr lo)
  rw [ag _ xpos near]
  have loop:P (ℓ z)=z:=by change p*Complex.exp (Complex.log (z/p))=z;rw [Complex.exp_log (div_ne_zero zn pn)];field_simp
  change (r:ℂ)/((r:ℂ)/f (P (ℓ z)))=f z
  rw [loop,div_div_eq_mul_div]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr rp.ne')
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.analytic_round_collar_has_ideal_limit
