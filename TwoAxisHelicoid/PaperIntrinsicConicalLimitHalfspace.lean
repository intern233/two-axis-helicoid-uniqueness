import TwoAxisHelicoid.PaperIntrinsicContactQuadraticObstacle
import TwoAxisHelicoid.HarmonicStrictDiskHull

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace NNReal

/-- Finite intrinsic-distance limits at arbitrarily smaller scales on
one-sided quadratic support lie in a fixed ambient closed halfspace. -/
theorem intrinsic_contact_limit_halfspace {m:E3}{κ:ℝ}{W:Set E3}
    {y n:ℕ→E3}{v:E3}{slope:ℕ→ℝ}
    (positive:∀i,0<‖y i‖)(zero:Tendsto y atTop (𝓝 0))(center:∀i,‖y i‖ • n i=y i)
    (direction:Tendsto n atTop (𝓝 v))(lp:∀i,0<slope i)(lg:Tendsto slope atTop atTop)
    (support:∀(i:ℕ)(γ:unitInterval→E3)(K:ℝ≥0),LipschitzWith K γ → γ 0=y i → ‖γ 1‖≤1 →
      (∀t,γ t∈W) → inner ℝ (γ 1-y i) (m-(κ/‖y i‖) • y i)≤4*(K:ℝ)/slope i + κ*‖γ 1-y i‖^2/(2*‖y i‖))
    (d:ℕ→ℝ)(dp:∀i,0<d i)(ds:Tendsto (fun i=>d i/‖y i‖) atTop (𝓝 0))
    (x:ℕ→E3){p:E3}(cv:Tendsto x atTop (𝓝 p))
    (paths:∃C:ℝ,∀ᶠ i in atTop,∃(γ:unitInterval→E3)(K:ℝ≥0),LipschitzWith K γ ∧ (K:ℝ)≤C*d i ∧
      γ 0=y i ∧ γ 1=y i+d i • x i ∧ ∀t,γ t∈W):
    inner ℝ p (m-κ • v)≤0:=by
  obtain ⟨C,paths⟩:=paths
  have dz:Tendsto d atTop (𝓝 0):=by
    have h:=ds.mul zero.norm
    simpa only [div_mul_cancel₀ _ (positive _).ne',norm_zero, mul_zero] using h
  have bounds:∀ᶠ i in atTop,‖y i+d i • x i‖≤1:=by
    have e:Tendsto (fun i=>y i+d i • x i) atTop (𝓝 0):=by simpa only [zero_smul,add_zero] using zero.add (dz.smul cv)
    have g:=e.norm.eventually (gt_mem_nhds (show ‖(0:E3)‖<(1:ℝ) by simp))
    exact g.mono (fun i h=>h.le)
  have bnd:∀ᶠ i in atTop,inner ℝ (x i) (m-κ • n i) ≤
      (4*C)*(slope i)⁻¹ + (κ/2)*(d i/‖y i‖)*‖x i‖^2:=by
    filter_upwards [paths,bounds] with i pack bd
    obtain ⟨γ,K,lip,cap,st,en,im⟩:=pack
    have est:=support i γ K lip st (en ▸ bd) im
    have physical:γ 1-y i=d i • x i:=by rw [en,add_sub_cancel_left]
    rw [physical,real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos (dp _)] at est
    have cone:(κ/‖y i‖) • y i=κ • n i:=by
      conv_lhs => rhs;rw [←center i]
      rw [smul_smul,div_mul_cancel₀ _ (positive _).ne']
    rw [cone] at est
    have cost:4*(K:ℝ)/slope i≤4*(C*d i)/slope i:=by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cap (by norm_num)) (lp i).le
    have whole:=est.trans (add_le_add_left cost _)
    apply le_of_mul_le_mul_left (a:=d i) _ (dp i)
    calc
      _ ≤ _:=whole
      _ = _:=by ring
  have lhs:Tendsto (fun i=>inner ℝ (x i) (m-κ • n i)) atTop (𝓝 (inner ℝ p (m-κ • v))):=
    cv.inner (tendsto_const_nhds.sub (tendsto_const_nhds.smul direction))
  have cost:Tendsto (fun i=>(4*C)*(slope i)⁻¹) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,mul_zero] using (tendsto_const_nhds (x:=4*C)).mul (tendsto_inv_atTop_zero.comp lg)
  have err:Tendsto (fun i=>(κ/2)*(d i/‖y i‖)*‖x i‖^2) atTop (𝓝 0):=by
    simpa only [mul_zero,zero_mul] using ((tendsto_const_nhds (x:=κ/2)).mul ds).mul (cv.norm.pow 2)
  exact le_of_tendsto_of_tendsto lhs (by simpa only [add_zero] using cost.add err) bnd

/-- A harmonic physical disk through the origin in a pointed halfspace
limit has identically zero normal height. -/
theorem harmonic_physical_disk_at_halfspace_contact (X:ℂ→E3){m:E3}{r:ℝ}
    (rp:0<r)(harm:∀z∈ball (0:ℂ) r,HarmonicAt X z)(base:X 0=0)
    (side:∀z∈ball (0:ℂ) r,inner ℝ (X z) m≤0):
    ∀z∈ball (0:ℂ) r,inner ℝ (X z) m=0:=by
  let f(z:ℂ):=inner ℝ (X z) m
  have hm:HarmonicOnNhd f (ball (0:ℂ) r):=by
    intro z hz
    have d:=(harm z hz).comp_CLM (innerSL ℝ m)
    simpa only [f,Function.comp_def,innerSL_apply_apply,real_inner_comm m] using d
  have zero:f 0=0:=by simp [f,base]
  have eq:=harmonic_disk_constant_of_interior_maximum hm (mem_ball_self rp)
    (show IsMaxOn f (ball (0:ℂ) r) 0 from fun z hz=>zero ▸ side z hz)
  exact fun z hz=>(eq hz).trans zero

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.intrinsic_contact_limit_halfspace
#print axioms TwoAxisHelicoid.Paper.harmonic_physical_disk_at_halfspace_contact
