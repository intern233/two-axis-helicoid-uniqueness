import TwoAxisHelicoid.PaperCompleteConeSpiralEscape
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- Complete lifts of angular rotation on a circle have open image
when the angular coordinate locally separates points. -/
theorem entire_angle_orbit_is_open {M:Type*} [TopologicalSpace M] (p:M→ℂ)
    (cp:Continuous p)(inj:IsLocallyInjective p){r:ℝ}(rp:0<r)(normed:∀v,‖p v‖=r)
    (Y:C(ℝ,M))(law:∀t:ℝ,p (Y t)=Complex.exp ((t:ℂ)*I)*p (Y 0)):
    IsOpen (range Y):=by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨t,rfl⟩
  let x:=Y t
  have pn:p x≠0:=norm_pos_iff.mp ((normed x) ▸ rp)
  let α(v:M):=Complex.arg (p v/p x)
  have az:α x=0:=by simp [α]
  have ca:ContinuousAt α x:=by
    let f(v:M):=p v/p x
    have ratio:ContinuousAt f x:=cp.continuousAt.div_const _
    have ar:ContinuousAt Complex.arg (f x):=Complex.continuousAt_arg (by simp [f,pn])
    exact ar.comp ratio
  let F(v:M):=Y (t+α v)
  have F0:F x=x:=by simp [F,az,x]
  have cF:ContinuousAt F x:=Y.continuous.continuousAt.comp (continuousAt_const.add ca)
  obtain ⟨W,op,xw,wi⟩:=inj x
  have near:∀ᶠ v in 𝓝 x,F v∈W:=cF (by rw [F0];exact op.mem_nhds xw)
  filter_upwards [near,op.mem_nhds xw] with v fv vw
  have ray:Complex.exp ((α v:ℂ)*I)=p v/p x:=by
    have h:=Complex.norm_mul_exp_arg_mul_I (p v/p x)
    simpa only [α,norm_div,normed,div_self rp.ne',Complex.ofReal_one,one_mul] using h
  have eq:p (F v)=p v:=by
    change p (Y (t+α v))=p v
    rw [law,Complex.ofReal_add,add_mul,Complex.exp_add,ray]
    have pt:=law t
    calc
      _=(p v/p x)*p (Y t):=by rw [pt];ring
      _=p v:=div_mul_cancel₀ _ pn
  exact ⟨t+α v,wi fv vw eq⟩

/-- Two complete angle orbits that meet have identical ranges. -/
theorem entire_angle_orbit_ranges_eq_of_meet {M:Type*} [TopologicalSpace M][T2Space M]
    (p:M→ℂ)(inj:IsLocallyInjective p)(X Y:C(ℝ,M))
    (hx:∀t:ℝ,p (X t)=Complex.exp ((t:ℂ)*I)*p (X 0))
    (hy:∀t:ℝ,p (Y t)=Complex.exp ((t:ℂ)*I)*p (Y 0))
    {u v:ℝ}(meet:X u=Y v):range X=range Y:=by
  have shifted(Z:C(ℝ,M))(h:∀t:ℝ,p (Z t)=Complex.exp ((t:ℂ)*I)*p (Z 0))(a b:ℝ):
      p (Z (a+b))=Complex.exp ((a:ℂ)*I)*p (Z b):=by
    rw [h,h b,Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]
  have eq:(fun w:ℝ=>X (w+u))=fun w:ℝ=>Y (w+v):=(T2Space.isSeparatedMap p).eq_of_comp_eq inj
    (X.continuous.comp (continuous_id.add continuous_const)) (Y.continuous.comp (continuous_id.add continuous_const))
    (by funext w;change p (X (w+u))=p (Y (w+v));rw [shifted X hx,shifted Y hy,meet]) 0 (by simpa only [zero_add] using meet)
  ext q
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a-u+v,by simpa only [sub_add_cancel] using (congrFun eq (a-u)).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a-v+u,by simpa only [sub_add_cancel] using congrFun eq (a-v)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.entire_angle_orbit_is_open
#print axioms TwoAxisHelicoid.Paper.entire_angle_orbit_ranges_eq_of_meet
