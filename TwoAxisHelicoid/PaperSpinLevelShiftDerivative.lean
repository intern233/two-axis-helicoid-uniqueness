import TwoAxisHelicoid.PaperSpinLevelChartDisplacement
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
theorem spin_level_chart_shift_derivative {F : Y × ℝ→Y} (base : ∀y,F (y,0)=y)
    (sF : spinLevelMotionSmooth F) {f:Y→ℝ} (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f)
    (a:Y) {b:Y→ℝ} (v:ℂ) (sup : tsupport b⊆(chartAt ℂ a).source) (y:Y) {d:ℝ}
    (old : HasDerivAt (fun t=>f (F (y,t))) d 0) :
    let c:=chartAt ℂ a
    HasDerivAt (fun t=>f (spinLevelChartShift F a b v (y,t)))
      (d+b y*fderiv ℝ (f ∘ c.symm) (c y) v) 0 := by
  classical
  intro c
  by_cases z : b y=0
  · simpa only [spinLevelChartShift,z,ite_true,zero_mul,add_zero] using old
  have ys := sup (subset_tsupport b z)
  have fs : F (y,0)∈c.source := by rw [base];exact ys
  let U (t:ℝ) := c (F (y,t))
  have su : ContDiffAt ℝ ∞ U 0 := by
    have x := (sF y).self_of_nhds.comp 0 (contMDiffAt_const.prodMk contMDiffAt_id)
    exact ((smoothSurfaceChart_at a fs).comp 0 x).contDiffAt
  have u0 : U 0=c y := congrArg c (base y)
  let u := f ∘ c.symm
  let D:=fderiv ℝ u (c y)
  have df : HasFDerivAt u D (c y) := (((sf.contMDiffAt.comp (c y) (smoothSurfaceChartInverse_at a (c.map_source ys))).contDiffAt).differentiableAt (by simp)).hasFDerivAt
  have du := (su.differentiableAt (by simp)).hasDerivAt
  have dc := (show HasFDerivAt u D (U 0) from u0 ▸ df).comp_hasDerivAt 0 du
  have eq1 : (fun t=>f (F (y,t))) =ᶠ[𝓝 0] u ∘ U := by
    have cont := (sF y).self_of_nhds.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [cont (c.open_source.mem_nhds fs)] with t ht
    exact congrArg f (c.left_inv ht).symm
  have val := (dc.congr_of_eventuallyEq eq1).unique old
  have dt : HasDerivAt (fun t:ℝ=>(t*b y) • v) (b y • v) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (b y)).smul_const v
  have now := du.add dt
  have start : U 0+(0*b y) • v=c y := by simp [u0]
  have actual := (show HasFDerivAt u D (U 0+(0*b y) • v) from start ▸ df).comp_hasDerivAt 0 now
  change HasDerivAt (fun t=>u (U t+(t*b y) • v)) (D (deriv U 0 + b y • v)) 0 at actual
  change D (deriv U 0)=d at val
  rw [map_add,map_smul,smul_eq_mul,val] at actual
  simpa [spinLevelChartShift,z,c,U,u,D] using actual
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_level_chart_shift_derivative
