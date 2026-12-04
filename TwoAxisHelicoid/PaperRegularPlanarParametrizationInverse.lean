import TwoAxisHelicoid.PaperActualLeafInducedMetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Function Topology Manifold
open scoped Topology ContDiff Manifold

/-- A true right inverse of an injective regular surface coordinate is smooth.
No continuity assumption is needed on the chosen inverse. -/
theorem smooth_local_section_of_injective_regular_complex_coordinate
    {Y:Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℝ,ℂ) ∞ Y]
    {G:Y→ℂ} (one:Injective G) {F:ℂ→Y} {z:ℂ} (eq:G ∘ F=ᶠ[𝓝 z] id)
    (reg:let e:=chartAt ℂ (F z)
         ContDiffAt ℝ ∞ (G ∘ e.symm) (e (F z)) ∧ Injective (fderiv ℝ (G ∘ e.symm) (e (F z)))):
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z:=by
  let q:=F z
  let e:=chartAt ℂ q
  let H:=G ∘ e.symm
  let v:=e q
  have src:q∈e.source:=mem_chart_source ℂ q
  have smooth:ContDiffAt ℝ ∞ H v:=reg.1
  have inj:Injective (fderiv ℝ H v):=reg.2
  let D:=(fderiv ℝ H v)
  let j:ℂ≃L[ℝ]ℂ:=(LinearEquiv.ofBijective D.toLinearMap ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have d:HasFDerivAt H (j:ℂ→L[ℝ]ℂ) v:=(smooth.differentiableAt (by simp)).hasFDerivAt
  let E:=smooth.toOpenPartialHomeomorph H d (by simp)
  have vz:H v=z:=by
    change G (e.symm (e q))=z
    rw [e.left_inv src]
    exact eq.self_of_nhds
  have ins:v∈E.source:=smooth.mem_toOpenPartialHomeomorph_source d (by simp)
  have tgt:z∈E.target:=vz ▸ E.map_source ins
  have inv:E.symm z=v:=by rw [←vz];exact E.left_inv ins
  have rs:ContDiffAt ℝ ∞ E.symm z:=by rw [←vz];exact smooth.to_localInverse d (by simp)
  have chart:ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ e.symm (E.symm z):=by
    rw [inv];exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) (e.map_source src)
  apply (chart.comp z (contMDiffAt_iff_contDiffAt.mpr rs)).congr_of_eventuallyEq
  filter_upwards [eq,E.open_target.mem_nhds tgt] with w right mem
  apply one
  exact right.trans (E.right_inv mem).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_local_section_of_injective_regular_complex_coordinate
