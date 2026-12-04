import TwoAxisHelicoid.PaperSpinSaddleDiagonalCoorientation
import TwoAxisHelicoid.PaperSpinSaddleComponentLifts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Manifold Complex SmoothPlanarSpin Metric
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_circle_chart_arc_normal_evaluation (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    (u:SpinEmbeddedCircle Y) {g:ℝ→ℝ} {B:ℝ→ℂ} {t:ℝ} (sg:ContDiffAt ℝ ∞ g t)
    (sB:ContDiffAt ℝ ∞ B t) (tgt:B t∈c.target) (v:PuncturedComplexSpinFiber) (vB:deriv B t=v.val)
    (same: circleRealParameter u.curve.map ∘ g =ᶠ[𝓝 t] c.symm ∘ B) (f:Y→ℝ):
    deriv g t * spinLevelNormalEvaluation f (spinEmbeddedCircleTangentMap u (g t:OrientationCircle))=
    spinLevelNormalEvaluation f (spinCoordinateTangentInsertion c (⟨B t,tgt⟩,v)) := by
  let U:=circleRealParameter u.curve.map
  let D₁:ℂ→L[ℝ]ℝ:=mfderiv Rplane 𝓘(ℝ) f (U (g t))
  let D₂:ℂ→L[ℝ]ℝ:=mfderiv Rplane 𝓘(ℝ) f (c.symm (B t))
  have ef:U (g t)=c.symm (B t):=same.self_of_nhds
  have eqD:D₁=D₂:=by dsimp [D₁,D₂];rw [ef]
  let Z:c.target:=⟨B t,tgt⟩
  let A:=spinCoordinateTangentLinear c Z
  have sd:=(c.contMDiffOn_invFun _ tgt).contMDiffAt (c.open_target.mem_nhds tgt)
  have eqL:=mfderiv_comp t ((u.smooth (g t)).mdifferentiableAt (by simp)) (sg.contMDiffAt.mdifferentiableAt (by simp))
  have eqR:=mfderiv_comp t (sd.mdifferentiableAt (by simp)) (sB.contMDiffAt.mdifferentiableAt (by simp))
  let U' : ℝ→L[ℝ]ℂ := mfderiv 𝓘(ℝ) Rplane U (g t)
  let vel:ℂ:=surfaceCurveVelocity u.curve.map (g t)
  let av:ℂ:=A v.val
  have eg:mfderiv 𝓘(ℝ) 𝓘(ℝ) g t 1=deriv g t:=by rw [mfderiv_eq_fderiv];rfl
  have eb:mfderiv 𝓘(ℝ) Rplane B t 1=v.val:=by rw [mfderiv_eq_fderiv];exact vB
  have du:U' (deriv g t)=deriv g t • vel:=calc
    _ = U' (deriv g t • (1:ℝ)) := by simp
    _ = deriv g t • (U' 1) := U'.map_smul _ _
    _ = _ := congrArg (fun w:ℂ=>deriv g t • w) (spin_physical_curve_velocity u (g t))
  have left:(mfderiv 𝓘(ℝ) Rplane (U ∘ g) t:ℝ→L[ℝ]ℂ) 1=deriv g t • vel:=
    ((congrArg (fun K:ℝ→L[ℝ]ℂ=>K 1) eqL).trans (congrArg U' eg)).trans du
  have right:(mfderiv 𝓘(ℝ) Rplane (c.symm ∘ B) t:ℝ→L[ℝ]ℂ) 1=av:=
    (congrArg (fun K:ℝ→L[ℝ]ℂ=>K 1) eqR).trans (congrArg (fun x:ℂ=>(A x:ℂ)) eb)
  have both:(mfderiv 𝓘(ℝ) Rplane (U ∘ g) t:ℝ→L[ℝ]ℂ) 1=(mfderiv 𝓘(ℝ) Rplane (c.symm ∘ B) t:ℝ→L[ℝ]ℂ) 1:=
    congrArg (fun K:ℝ→L[ℝ]ℂ=>K 1) same.mfderiv_eq
  have mv:deriv g t • vel=av:=left.symm.trans (both.trans right)
  change deriv g t * D₁ (I*vel)=D₂ (I*av)
  rw [eqD,←mv,mul_smul_comm,map_smul,smul_eq_mul]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_circle_chart_arc_normal_evaluation
