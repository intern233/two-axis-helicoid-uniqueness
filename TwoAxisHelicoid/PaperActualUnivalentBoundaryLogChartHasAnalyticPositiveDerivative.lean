import TwoAxisHelicoid.PaperAnalyticPositiveLogGermOfABoundedDiskCollar
import TwoAxisHelicoid.PaperAnalyticRoundCollarIdealLimits
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology

/-- Normalized charts at genuine boundary values admit reflected
analytic logarithmic germs sending the imaginary seam to itself. -/
theorem analytic_round_collar_positive_logarithmic_extension_at_each_true_boundary_value {f:ℂ→ℂ}{r b M:ℝ}
    (rp:0<r)(rb:r<b)
    (an:∀z:ℂ,r<‖z‖→ ‖z‖≤b→ AnalyticAt ℂ f z)
    (target:∀z:ℂ,r<‖z‖→ ‖z‖≤b→ r < ‖f z‖)
    (outer:∀z:ℂ,‖z‖=b→ ‖f z‖≤M)
    (innerLimit:∀ε:ℝ,0<ε→∃t:ℝ,r<t ∧ ∀z:ℂ,r<‖z‖→ ‖z‖<t→ ‖f z‖≤r+ε)
    {p v:ℂ}(ep:‖p‖=r)(ev:‖v‖=r)(limit:Tendsto f (𝓝[{z:ℂ|r<‖z‖}] p) (𝓝 v)):
    ∃F:ℂ→ℂ,AnalyticAt ℂ F 0 ∧ F 0=0 ∧ (∃a:ℝ,0≤a ∧ HasDerivAt F (a:ℂ) 0) ∧
      ∀ᶠ z in 𝓝[{z:ℂ|0<z.re}] 0,F z=Complex.log (f (p*Complex.exp z)/v):=by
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
  have pc:Continuous (fun t:ℝ=>P (t:ℂ)):=by dsimp [P];fun_prop
  have pz:P (0:ℂ)=p:=by simp [P]
  have into:Tendsto (fun t:ℝ=>P (t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[{z:ℂ|r<‖z‖}] p):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [Complex.ofReal_zero,pz] using ((pc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [size];exact lt_mul_of_one_lt_right rp (Real.one_lt_exp_iff.mpr ht)
  have vn:v≠0:=norm_pos_iff.mp (ev ▸ rp)
  have ul:Tendsto (fun t:ℝ=>u (t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 ((r:ℂ)/v)):=
    tendsto_const_nhds.div (limit.comp into) vn
  have vn':‖(r:ℂ)/v‖=1:=by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,ev,div_self rp.ne']
  obtain ⟨F,fa,fz,der,ex⟩:=a_bounded_round_disk_collar_has_a_genuine_positive_analytic_log_germ ap
    (by linarith [Nat.cast_nonneg (α:=ℝ) n]:(0:ℝ)<(n:ℝ)+1) ua uu defect vn' ul
  refine ⟨F,fa,fz,der,?_⟩
  filter_upwards [ex,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.preimage_mem_nhds (gt_mem_nhds (show (0:ℂ).re<A from ap)))] with z eq zp za
  rw [eq]
  change Complex.log (((r:ℂ)/v)/((r:ℂ)/f (P z)))=Complex.log (f (P z)/v)
  congr 1
  field_simp [vn,Complex.ofReal_ne_zero.mpr rp.ne',norm_pos_iff.mp (rp.trans (pf _ zp za))]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.analytic_round_collar_positive_logarithmic_extension_at_each_true_boundary_value
