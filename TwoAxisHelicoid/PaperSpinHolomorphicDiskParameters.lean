import TwoAxisHelicoid.PaperSpinParametrizedDiskCoordinates
import TwoAxisHelicoid.PaperSpinMarkedChartChain
import TwoAxisHelicoid.PaperSpinSmoothMapViaCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "Cp" => 𝓘(ℂ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

def spinUnderlyingRealChart (c:PartialDiffeomorph Cp Cp Y ℂ ω):PartialDiffeomorph Rp Rp Y ℂ ∞ where
  toPartialEquiv:=c.toPartialEquiv
  open_source:=c.open_source
  open_target:=c.open_target
  contMDiffOn_toFun x hx:=(spinComplexChart_smoothReal ((c.contMDiffOn_toFun x hx).contMDiffAt (c.open_source.mem_nhds hx))).contMDiffWithinAt
  contMDiffOn_invFun z hz:=(spinComplexChart_smoothReal ((c.symm.contMDiffOn_toFun z hz).contMDiffAt (c.open_target.mem_nhds hz))).contMDiffWithinAt

theorem spinHolomorphicChart_positive (c:PartialDiffeomorph Cp Cp Y ℂ ω) {z:ℂ} (hz:z∈c.target):
    0<LinearMap.det (mfderiv Rp Rp c.symm z).toLinearMap:=by
  have i:MDifferentiableAt Cp Cp c.symm z:=((c.symm.contMDiffOn_toFun z hz).contMDiffAt (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have o:MDifferentiableAt Cp Cp c (c.symm z):=
    ((c.contMDiffOn_toFun _ (c.map_target hz)).contMDiffAt (c.open_source.mem_nhds (c.map_target hz))).mdifferentiableAt (by simp)
  let L:ℂ→L[ℂ]ℂ:=mfderiv Cp Cp c.symm z
  have ch:=mfderiv_comp_apply z o i (1:ℂ)
  have eq:((c: Y→ℂ) ∘ c.symm)=ᶠ[𝓝 z] id:=by
    filter_upwards [c.open_target.mem_nhds hz] with t ht using c.right_inv ht
  rw [mfderiv_eq_fderiv,eq.fderiv_eq (𝕜:=ℂ),fderiv_id] at ch
  have nz:L 1≠0:=by
    intro zero
    change (1:ℂ)=mfderiv Cp Cp c (c.symm z) (L 1) at ch
    let S:ℂ→L[ℂ]ℂ:=mfderiv Cp Cp c (c.symm z)
    change (1:ℂ)=S (L 1) at ch
    rw [zero,map_zero] at ch;exact one_ne_zero ch
  let D:=L.restrictScalars ℝ
  have Dcoeff:spinMarkDz D=L 1 ∧ spinMarkDbar D=0:=spinMark_coefficients (fun w=>by change L w=L 1*w+0*_;rw [zero_mul,add_zero,spinMark_line_scalar])
  have realDer:=spinMark_has_real_derivative i |>.mfderiv
  have realEq:(show ℂ→L[ℝ]ℂ from mfderiv Rp Rp c.symm z)=D:=realDer
  change 0<LinearMap.det (show ℂ→L[ℝ]ℂ from mfderiv Rp Rp c.symm z).toLinearMap
  rw [realEq,spinMark_positive_det_iff,Dcoeff.1,Dcoeff.2,norm_zero]
  exact norm_pos_iff.mpr nz

def SpinParamDisk.ofHolomorphic (c:PartialDiffeomorph Cp Cp Y ℂ ω) {r:ℝ} (rp:0<r) (dom:closedBall (0:ℂ) r⊆c.target):SpinParamDisk Y where
  chart:=spinUnderlyingRealChart c
  radius:=r
  radius_pos:=rp
  domain:=dom
  orientation:=spinHolomorphicChart_positive c (dom (mem_closedBall_self rp.le))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinParamDisk.ofHolomorphic
