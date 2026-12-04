import TwoAxisHelicoid.PaperSpinPositiveGermExtension
import TwoAxisHelicoid.PaperSpinChartDiffeomorphismExtension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable (Y:Type) [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- A smooth disk on an actual surface with a fixed real parametrization
on an open neighborhood of its closed parameter disk. -/
structure SpinParamDisk where
  chart:PartialDiffeomorph Rp Rp Y ℂ ∞
  radius:ℝ
  radius_pos:0<radius
  domain:closedBall (0:ℂ) radius⊆chart.target
  orientation:0<LinearMap.det (mfderiv Rp Rp chart.symm (0:ℂ)).toLinearMap

variable {Y}
namespace SpinParamDisk
variable (c:SpinParamDisk Y)
def center:Y:=c.chart.symm 0
def disk (s:ℝ):Set Y:=c.chart.symm '' closedBall 0 s
theorem zero_target:(0:ℂ)∈c.chart.target:=c.domain (mem_closedBall_self c.radius_pos.le)
theorem center_source:c.center∈c.chart.source:=c.chart.map_target c.zero_target
theorem center_zero:c.chart c.center=0:=c.chart.right_inv c.zero_target
theorem in_disk {s:ℝ} (sp:0≤s):c.center∈c.disk s:=⟨0,mem_closedBall_self sp,rfl⟩
theorem disk_subset {s t:ℝ} (st:s≤t):c.disk s⊆c.disk t:=image_mono (closedBall_subset_closedBall st)
theorem disk_compact {s:ℝ} (st:s≤c.radius):IsCompact (c.disk s):=(isCompact_closedBall _ _).image_of_continuousOn
  (c.chart.symm.toOpenPartialHomeomorph.continuousOn.mono ((closedBall_subset_closedBall st).trans c.domain))
theorem inverse_smooth {z:ℂ} (hz:z∈c.chart.target):ContMDiffAt Rp Rp ∞ c.chart.symm z:=
  (c.chart.symm.contMDiffOn_toFun z hz).contMDiffAt (c.chart.open_target.mem_nhds hz)
theorem chart_smooth {x:Y} (hx:x∈c.chart.source):ContMDiffAt Rp Rp ∞ c.chart x:=
  (c.chart.contMDiffOn_toFun x hx).contMDiffAt (c.chart.open_source.mem_nhds hx)

theorem forward_orientation : 0<LinearMap.det (mfderiv Rp Rp c.chart c.center).toLinearMap := by
  have df:=mfderiv_comp (0:ℂ) ((c.chart_smooth c.center_source).mdifferentiableAt (by simp))
    ((c.inverse_smooth c.zero_target).mdifferentiableAt (by simp))
  have germ:(c.chart ∘ c.chart.symm:ℂ→ℂ)=ᶠ[𝓝 0] id:=by
    filter_upwards [c.chart.open_target.mem_nhds c.zero_target] with z zh using c.chart.right_inv zh
  have lhs:mfderiv Rp Rp (c.chart ∘ c.chart.symm) 0=ContinuousLinearMap.id ℝ ℂ:=by
    rw [mfderiv_eq_fderiv,germ.fderiv_eq (𝕜:=ℝ),fderiv_id]
    rfl
  let F:SpinPlaneLinear:=mfderiv Rp Rp c.chart c.center
  let G:SpinPlaneLinear:=mfderiv Rp Rp c.chart.symm (0:ℂ)
  have prod:F.toLinearMap.comp G.toLinearMap=LinearMap.id := by
    ext z
    exact congrArg (fun (L:ℂ→L[ℝ]ℂ)=> L z) (df.symm.trans lhs)
  have det:=congrArg LinearMap.det prod
  rw [LinearMap.det_comp,LinearMap.det_id] at det
  have pos:0<LinearMap.det G.toLinearMap:=c.orientation
  change 0<LinearMap.det F.toLinearMap
  exact lt_of_not_ge (fun h=>by have :=mul_nonpos_of_nonpos_of_nonneg h pos.le;linarith)

end SpinParamDisk
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinParamDisk.forward_orientation
