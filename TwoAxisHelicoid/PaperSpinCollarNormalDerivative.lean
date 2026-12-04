import TwoAxisHelicoid.PaperSpinCollarDerivativeStrip

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped ContDiff
local notation "R2" => ℝ × ℝ

theorem spinCollar_normal_derivative (g:R2→R2) (f:R2→ℝ) (x:ℝ)
    (height:∀p:R2,(g p).2=p.2) (flat:∀y:ℝ,f (y,0)=0)
    (sg:DifferentiableAt ℝ g (x,0)) (sf:DifferentiableAt ℝ f (g (x,0))) :
    deriv (fun v:ℝ=>f (g (x,v))) 0=deriv (fun v:ℝ=>f ((g (x,0)).1,v)) 0 := by
  let z:=g (x,0)
  let u:=z.1
  have zu:z=(u,0):=Prod.ext rfl (height (x,0))
  let L:=fderiv ℝ f z
  let T:=fderiv ℝ g (x,0)
  have sf0:DifferentiableAt ℝ f (u,0):=zu ▸ sf
  have l0:L (1,0)=0:=by
    have eq:=spinCollar_x_deriv (f:=f) u 0 sf0
    have zero:(fun v:ℝ=>f (v,0))=fun _=>0:=funext flat
    change fderiv ℝ f z (1,0)=0
    rw [zu,←eq,zero,deriv_const]
  have snd:(T (0,1)).2=1:=by
    have ch:HasFDerivAt (Prod.snd ∘ g) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp T) (x,(0:ℝ)):=hasFDerivAt_snd.comp _ sg.hasFDerivAt
    have same:Prod.snd ∘ g=Prod.snd:=funext height
    rw [same] at ch
    exact congrArg (fun (A:R2→L[ℝ]ℝ)=>A (0,1)) (ch.unique hasFDerivAt_snd)
  let w:=T (0,1)
  have decomp:w=w.1 • ((1:ℝ),(0:ℝ))+((0:ℝ),(1:ℝ)):=by
    apply Prod.ext
    · simp
    · change w.2=w.1*0+1;rw [snd];ring
  have out:L w=L (0,1):=by
    calc _=L (w.1 • ((1:ℝ),(0:ℝ))+((0:ℝ),(1:ℝ))):=congrArg L decomp
         _=L (0,1):=by rw [map_add,map_smul,l0,smul_zero,zero_add]
  have fc:DifferentiableAt ℝ (f ∘ g) (x,0):=sf.comp _ sg
  have eL:=spinCollar_r_deriv (f:=f ∘ g) x 0 fc
  have eR:=spinCollar_r_deriv (f:=f) u 0 sf0
  change deriv (fun r:ℝ=>(f ∘ g) (x,r)) 0=deriv (fun r:ℝ=>f (u,r)) 0
  rw [eL,eR,fderiv_comp _ sf sg]
  exact out.trans (congrArg (fun y:R2=>fderiv ℝ f y (0,1)) zu)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCollar_normal_derivative
