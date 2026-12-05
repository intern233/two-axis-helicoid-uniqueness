import TwoAxisHelicoid.PaperRoundAnnularRadialClusterMaximality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology ComplexConjugate

/-- Logarithmic normal incidence gives first-order equivalence to the
unique point on the fixed exact material radius at the same true modulus. -/
theorem vanishing_log_angular_slope_forces_little_o_of_genuine_radial_depth
    {ι:Type*}{l:Filter ι}{r:ℝ}(rp:0<r)(p:RoundEndIdealCircle r){z:ι→ℂ}
    (lim:Tendsto z l (𝓝 (p:ℂ)))(out:∀ᶠ k in l,r<‖z k‖)
    (slope:Tendsto (fun k=>|(Complex.log (z k/(p:ℂ))).im|/(Complex.log (z k/(p:ℂ))).re) l (𝓝 0)):
    Tendsto (fun k=>dist (z k) (roundIdealRadialPoint p ‖z k‖)/(‖z k‖-r)) l (𝓝 0):=by
  let s:=fun k=>Complex.log (z k/(p:ℂ))
  have pn:(p:ℂ)≠0:=norm_pos_iff.mp (rp.trans_eq p.property.symm)
  have divL:Tendsto (fun k=>z k/(p:ℂ)) l (𝓝 1):=by simpa only [div_self pn] using lim.div_const (p:ℂ)
  have sl:Tendsto s l (𝓝 0):=by
    change Tendsto (Complex.log ∘ (fun k=>z k/(p:ℂ))) l (𝓝 0)
    simpa only [Complex.log_one] using (continuousAt_clog one_mem_slitPlane).tendsto.comp divL
  have factor:Tendsto (fun k=>Real.exp (s k).re) l (𝓝 1):=by
    change Tendsto (Real.exp ∘ Complex.re ∘ s) l (𝓝 1)
    simpa only [Function.comp_apply,zero_re,Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp ((Complex.continuous_re.tendsto 0).comp sl)
  apply squeeze_zero' (out.mono fun k h=>div_nonneg dist_nonneg (sub_nonneg.mpr h.le)) _ (show Tendsto (fun k=>Real.exp (s k).re*(|(s k).im|/(s k).re)) l (𝓝 0) by simpa only [one_mul] using factor.mul slope)
  filter_upwards [out] with k low
  have nz:z k≠0:=norm_pos_iff.mp (rp.trans low)
  have re:(s k).re=Real.log (‖z k‖/r):=by change (Complex.log (z k/(p:ℂ))).re=_;rw [Complex.log_re,norm_div,p.property]
  have pos:0<(s k).re:=by rw [re];exact Real.log_pos ((one_lt_div rp).mpr low)
  have rate:Real.exp (s k).re=‖z k‖/r:=by rw [re,Real.exp_log (div_pos (rp.trans low) rp)]
  have inv:(p:ℂ)*Complex.exp (s k)=z k:=by change (p:ℂ)*Complex.exp (Complex.log (z k/(p:ℂ)))=z k;rw [Complex.exp_log (div_ne_zero nz pn)];field_simp
  have radi:roundIdealRadialPoint p ‖z k‖=(p:ℂ)*(Real.exp (s k).re:ℂ):=by
    rw [rate,roundIdealRadialPoint,Complex.real_smul,mul_comm]
  have sep:Complex.exp (s k)=(Real.exp (s k).re:ℂ)*Complex.exp (I*((s k).im:ℂ)):=by
    conv_lhs=>rw [←Complex.re_add_im (s k)]
    rw [Complex.exp_add,Complex.ofReal_exp,mul_comm (I:ℂ)]
  have ds:dist (z k) (roundIdealRadialPoint p ‖z k‖)≤r*Real.exp (s k).re*|(s k).im|:=by
    rw [dist_eq_norm,radi,←inv,sep,show (p:ℂ)*(((Real.exp (s k).re):ℂ)*Complex.exp (I*((s k).im:ℂ)))-(p:ℂ)*(Real.exp (s k).re:ℂ)=
      ((p:ℂ)*(Real.exp (s k).re:ℂ))*(Complex.exp (I*((s k).im:ℂ))-1) by ring,norm_mul,norm_mul,p.property,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.norm_exp_I_mul_ofReal_sub_one_le) (by positivity)
  have den:r*(s k).re≤‖z k‖-r:=by
    have bound:=Real.add_one_le_exp ((s k).re);rw [rate] at bound
    have h:=(le_div_iff₀ rp).mp bound;nlinarith
  apply (div_le_iff₀ (sub_pos.mpr low)).mpr
  calc _ ≤ r*Real.exp (s k).re*|(s k).im|:=ds
       _ = (Real.exp (s k).re*(|(s k).im|/(s k).re))*(r*(s k).re):=by field_simp
       _ ≤ _:=mul_le_mul_of_nonneg_left den (by positivity)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.vanishing_log_angular_slope_forces_little_o_of_genuine_radial_depth
