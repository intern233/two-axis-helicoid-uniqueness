import TwoAxisHelicoid.BoundaryCayleyCoordinate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ComplexConjugate

theorem every_open_arc_about_a_unit_circle_point_has_an_actual_regular_holomorphic_upper_half_disk_chart
    {u:ℂ}(unit:‖u‖=1){O:Set ℂ}(op:IsOpen O)(uo:u∈O):
    ∃R>0,∃φ:ℂ→ℂ,φ 0=u ∧ ContinuousOn φ (closedBall 0 R∩{z:ℂ|0≤z.im}) ∧
      (∀z∈closedBall (0:ℂ) R,φ z∈O) ∧
      (∀z:ℂ,z.im=0 → φ z∈sphere (0:ℂ) 1) ∧
      (∀z:ℂ,0<z.im → φ z∈complexUnitDisk ∧ AnalyticAt ℂ φ z ∧ deriv φ z≠0):=by
  let T:=fun z:ℂ=> -I*z
  let φ:=fun z:ℂ=>boundaryCayleyInv (-u) (T z)
  have tr (z:ℂ):(T z).re=z.im:=by simp [T,mul_re]
  have dn {z:ℂ}(h:0≤z.im):T z+1≠0:=by
    intro eq
    have q:=congrArg Complex.re eq
    rw [add_re,tr,one_re,zero_re] at q
    linarith
  have an {z:ℂ}(h:0≤z.im):AnalyticAt ℂ φ z:=by
    have t:AnalyticAt ℂ T z:=analyticAt_const.mul analyticAt_id
    exact (analyticAt_const.mul (t.sub analyticAt_const)).div (t.add analyticAt_const) (dn h)
  have at0:φ 0=u:=by simp [φ,T,boundaryCayleyInv]
  obtain ⟨R,rp,inc⟩:=Metric.mem_nhds_iff.mp ((an (z:=0) (by simp)).continuousAt.eventually (at0 ▸ op.mem_nhds uo))
  refine ⟨R/2,half_pos rp,φ,at0,fun z hz=>(an hz.2).continuousAt.continuousWithinAt,fun z hz=>inc ((mem_closedBall.mp hz).trans_lt (half_lt_self rp)),?_,?_⟩
  · intro z h
    have h0:(T z).re=0:=(tr z).trans h
    have norm:‖T z-1‖=‖T z+1‖:=by
      have eq:normSq (T z-1)=normSq (T z+1):=by simp [normSq_apply,h0]
      rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at eq
      nlinarith [norm_nonneg (T z-1),norm_nonneg (T z+1)]
    rw [mem_sphere_zero_iff_norm]
    simp only [φ,boundaryCayleyInv,norm_div,norm_mul,norm_neg,unit,one_mul,norm]
    exact div_self (norm_ne_zero_iff.mpr (dn h.ge))
  · intro z h
    have small:=boundaryCayleyInv_disk (u:=-u) (w:=T z) (by simpa using unit) (by rwa [tr])
    have td:HasDerivAt T (-I) z:=by simpa [T] using (hasDerivAt_id z).const_mul (-I)
    have lim:=((td.sub_const 1).const_mul (-u)).div (td.add_const 1) (dn h.le)
    refine ⟨mem_ball_zero_iff.mpr small,an h.le,?_⟩
    change deriv ((fun b=> -u*(T b-1))/(fun b=>T b+1)) z≠0
    rw [lim.deriv]
    apply div_ne_zero _ (pow_ne_zero _ (dn h.le))
    have un:u≠0:=norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
    convert mul_ne_zero (mul_ne_zero (by norm_num: (2:ℂ)≠0) un) I_ne_zero using 1
    ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_open_arc_about_a_unit_circle_point_has_an_actual_regular_holomorphic_upper_half_disk_chart
