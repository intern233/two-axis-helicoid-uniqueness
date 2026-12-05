import TwoAxisHelicoid.PaperLogDiskCollarQuantitativeRadialTrace
import TwoAxisHelicoid.PaperAnalyticRoundCollarIdealLimits
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology

theorem analytic_round_collar_radial_speed_uniform_up_to_every_boundary_value {f:ℂ→ℂ}{r b M:ℝ}
    (rp:0<r)(rb:r<b)
    (an:∀z:ℂ,r<‖z‖→ ‖z‖≤b→ AnalyticAt ℂ f z)
    (target:∀z:ℂ,r<‖z‖→ ‖z‖≤b→ r < ‖f z‖)
    (outer:∀z:ℂ,‖z‖=b→ ‖f z‖≤M)
    (innerLimit:∀ε:ℝ,0<ε→∃t:ℝ,r<t ∧ ∀z:ℂ,r<‖z‖→ ‖z‖<t→ ‖f z‖≤r+ε)
    :∃a>0,∃K>0,∀p v:ℂ,‖p‖=r → ‖v‖=r →
      Tendsto f (𝓝[{z:ℂ|r<‖z‖}] p) (𝓝 v) → ∀x:ℝ,0<x → x<a →
        dist (f (p*Complex.exp (x:ℂ))) v ≤ K*x:=by
  obtain ⟨n,power⟩:=annular_inner_boundary_power_distortion rp rb
    (fun z a b=>(an z a b).differentiableAt) outer innerLimit
  let A:=Real.log (b/r)
  have ap:0<A:=Real.log_pos ((one_lt_div rp).mpr rb)
  obtain ⟨h,rh,close⟩:=innerLimit 1 zero_lt_one
  let C:ℝ:=(n:ℝ)+1
  have cp:0<C:=by dsimp [C];positivity
  let a:=min (min (A/2) (1/(2*C))) (Real.log (h/r))
  have ar:0<a:=lt_min (lt_min (by positivity) (by positivity)) (Real.log_pos ((one_lt_div rp).mpr rh))
  refine ⟨a,ar,32*C*(r+1),by positivity,?_⟩
  intro p v ep ev limit x xp xs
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
  have speed:=log_disk_collar_radial_speed_to_its_trace ap cp ua uu defect ul xp (xs.trans_le (min_le_left _ _))
  have xa:x<A:=by
    have leA:x<A/2:=(xs.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    linarith
  have small:‖P (x:ℂ)‖<h:=by
    rw [size]
    have xx:x<Real.log (h/r):=xs.trans_le (min_le_right _ _)
    have less:=Real.exp_lt_exp.mpr xx
    rw [Real.exp_log (div_pos (rp.trans rh) rp)] at less
    simpa only [Complex.ofReal_re,mul_comm] using (lt_div_iff₀ rp).mp less
  let y:=f (P (x:ℂ))
  have yp:r<‖y‖:=pf _ xp xa
  have yn:y≠0:=norm_pos_iff.mp (rp.trans yp)
  have ys:‖y‖≤r+1:=close _ (inside _ xp xa).1 small
  have id:(r:ℂ)/y-(r:ℂ)/v=((r:ℂ)*(v-y))/(y*v):=by field_simp
  have diff:dist (u (x:ℂ)) ((r:ℂ)/v)=dist y v/‖y‖:=by
    rw [dist_eq_norm,dist_eq_norm]
    change ‖(r:ℂ)/y-(r:ℂ)/v‖=‖y-v‖/‖y‖
    rw [id,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,ev,norm_sub_rev v y]
    field_simp
  rw [diff] at speed
  have bounded:dist y v≤32*C*x*‖y‖:=(div_le_iff₀ (rp.trans yp)).mp speed
  calc dist y v ≤ 32*C*x*‖y‖:=bounded
       _ ≤ 32*C*x*(r+1):=mul_le_mul_of_nonneg_left ys (by positivity)
       _ = 32*C*(r+1)*x:=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.analytic_round_collar_radial_speed_uniform_up_to_every_boundary_value
