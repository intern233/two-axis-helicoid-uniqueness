import TwoAxisHelicoid.PaperParabolicDirectionalRules
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
open scoped ContDiff
inductive ParabolicPotential where
  | mono (i j:ℕ) (p:ℝ)
  | add (f g:ParabolicPotential)
  | scale (c:ℝ) (f:ParabolicPotential)
namespace ParabolicPotential
def eval:ParabolicPotential→ℂ→ℝ
  | .mono i j p,z=>parabolicMono i j p z
  | .add f g,z=>f.eval z+g.eval z
  | .scale c f,z=>c*f.eval z

def differentiate (d:Fin 2):ParabolicPotential→ParabolicPotential
  | .mono i j p=>if d=0 then .add (.scale i (.mono (i-1) j p)) (.scale p (.mono (i+1) j (p-2)))
      else .add (.scale j (.mono i (j-1) p)) (.scale p (.mono i (j+1) (p-2)))
  | .add f g=>.add (f.differentiate d) (g.differentiate d)
  | .scale c f=>.scale c (f.differentiate d)

theorem smooth (e:ParabolicPotential) {z:ℂ} (nz:z≠0):ContDiffAt ℝ ∞ e.eval z:=by
  induction e with
  | mono i j p=>exact parabolicMono_smooth i j p nz
  | add f g ih jh=>exact ih.add jh
  | scale c f ih=>exact contDiffAt_const.mul ih

theorem eval_partial (e:ParabolicPotential) (d:Fin 2) {z:ℂ} (nz:z≠0):parabolicD d e.eval z=(e.differentiate d).eval z:=by
  induction e with
  | mono i j p=>fin_cases d
                · exact parabolicD_mono_x i j p z nz
                · exact parabolicD_mono_y i j p z nz
  | add f g ih jh=>
    exact (parabolicD_add d ((f.smooth nz).differentiableAt (by simp)) ((g.smooth nz).differentiableAt (by simp))).trans (congrArg₂ (·+·) ih jh)
  | scale c f ih=>exact (parabolicD_scale d c ((f.smooth nz).differentiableAt (by simp))).trans (congrArg (c*·) ih)

theorem eval_second (e:ParabolicPotential) (i j:Fin 2) {z:ℂ} (nz:z≠0):
    parabolicD i (parabolicD j e.eval) z=((e.differentiate j).differentiate i).eval z:=by
  have eq:parabolicD j e.eval=ᶠ[𝓝 z] (e.differentiate j).eval:=by
    filter_upwards [isOpen_compl_singleton.mem_nhds nz] with x hx using e.eval_partial j hx
  exact (congrArg (fun L:ℂ→L[ℝ]ℝ=>L (parabolicBasis i)) (eq.fderiv_eq (𝕜:=ℝ))).trans ((e.differentiate j).eval_partial i nz)

def barrier (m η:ℝ):ParabolicPotential:=.add (.add (.mono 1 0 (-2)) (.mono 1 0 (-m-1))) (.scale (-η) (.mono 0 2 (-m-2)))

theorem eval_barrier (m η:ℝ):(barrier m η).eval=parabolicBarrier m η:=by
  funext z;dsimp [barrier,eval,parabolicBarrier];ring
end ParabolicPotential
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ParabolicPotential.eval_second
