import TwoAxisHelicoid.PaperLogCollarDiskDerivative
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ComplexConjugate NNReal
/-- The limiting angular value is independent of the direction of approach
to the inner circle. The assertion applies to whole logarithmic strips. -/
theorem log_disk_collar_continuous_extension {u:ℂ→ℂ}{A C:ℝ}
    (ap:0<A)(cp:0<C)
    (an:∀z:ℂ,0<z.re→z.re<A→AnalyticAt ℂ u z)
    (unit:∀z:ℂ,0<z.re→z.re<A→‖u z‖<1)
    (defect:∀z:ℂ,0<z.re→z.re<A→1-‖u z‖≤C*z.re):
    ∃t:ℝ,0<t ∧ t<A ∧ ∃G:ℂ→ℂ,Continuous G ∧
      (∀z:ℂ,0<z.re→z.re<t→G z=u z) ∧ ∀z:ℂ,z.re=0→‖G z‖=1:=by
  let t:=min (A/2) (1/(2*C))
  have tp:0<t:=lt_min (by positivity) (by positivity)
  have small:t≤A/2:=min_le_left _ _
  have ta:t<A:=by linarith
  let U:Set ℂ:={z|0<z.re ∧ z.re<t}
  have cv:Convex ℝ U:=(convex_halfSpace_re_gt (0:ℝ)).inter (convex_halfSpace_re_lt t)
  let K:ℝ≥0:=⟨32*C,by positivity⟩
  have lip:LipschitzOnWith K u U:=cv.lipschitzOnWith_of_nnnorm_deriv_le (fun x hx=>
    (an _ hx.1 (hx.2.trans ta)).differentiableAt) (fun x hx=>by
      have bt:x.re<1/(2*C):=hx.2.trans_le (min_le_right _ _)
      have bx:=(lt_div_iff₀ (by positivity:0<2*C)).mp bt
      exact collar_derivative_of_linear_disk_defect an unit defect hx.1 (hx.2.trans_le small)
        (by linarith [defect x hx.1 (hx.2.trans ta)]))
  obtain ⟨g,lg,eg⟩:=(Complex.reCLM.lipschitzWith.comp_lipschitzOnWith lip).extend_real
  obtain ⟨h,lh,eh⟩:=(Complex.imCLM.lipschitzWith.comp_lipschitzOnWith lip).extend_real
  let G(z:ℂ):ℂ:=(g z:ℂ)+(h z:ℂ)*I
  have cg:=lg.continuous
  have ch:=lh.continuous
  have cont:Continuous G:=by dsimp [G];fun_prop
  have eq(z:ℂ)(hz:z∈U):G z=u z:=by
    have gr:(u z).re=g z:=eg hz
    have hr:(u z).im=h z:=eh hz
    rw [←Complex.re_add_im (u z)]
    change (g z:ℂ)+(h z:ℂ)*I=((u z).re:ℂ)+((u z).im:ℂ)*I
    rw [gr,hr]
  refine ⟨t,tp,ta,G,cont,fun z p b=>eq z ⟨p,b⟩,?_⟩
  intro z zr
  let a(x:ℝ):ℂ:=z+(x:ℂ)
  have az:Tendsto a (𝓝[>] (0:ℝ)) (𝓝 z):=by
    have ca:Continuous a:=by dsimp [a];fun_prop
    simpa [a] using (ca.continuousAt (x:=0)).continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  have norm:Tendsto (fun x:ℝ=>‖G (a x)‖) (𝓝[>] (0:ℝ)) (𝓝 ‖G z‖):=(cont.continuousAt.tendsto.comp az).norm
  have near:∀ᶠ x in 𝓝[>] (0:ℝ),0<x ∧ x<t:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds tp)] with x p b
    exact ⟨p,b⟩
  have vals:∀ᶠ x in 𝓝[>] (0:ℝ),1-C*x≤‖G (a x)‖ ∧ ‖G (a x)‖≤1:=by
    filter_upwards [near] with x hx
    have re:(a x).re=x:=by simp [a,zr]
    have ins:a x∈U:=by change 0<(a x).re ∧ (a x).re<t;simpa only [re] using hx
    rw [eq _ ins]
    have ux:=(unit _ ins.1 (ins.2.trans ta)).le
    have dx:=defect _ ins.1 (ins.2.trans ta)
    rw [re] at dx
    exact ⟨by linarith,ux⟩
  have left:Tendsto (fun x:ℝ=>1-C*x) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    have cc:Continuous (fun x:ℝ=>1-C*x):=by fun_prop
    simpa only [mul_zero,sub_zero] using (cc.continuousAt (x:=0)).continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  exact le_antisymm (le_of_tendsto norm (vals.mono fun _ h=>h.2))
    (le_of_tendsto_of_tendsto left norm (vals.mono fun _ h=>h.1))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.log_disk_collar_continuous_extension
