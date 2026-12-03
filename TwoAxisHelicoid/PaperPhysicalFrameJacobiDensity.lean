import TwoAxisHelicoid.PaperNormalGraphNormInstances
import TwoAxisHelicoid.PaperPhysicalNormalAreaHessianAtZero
import TwoAxisHelicoid.PaperOriginalSheetWeakEquation
import TwoAxisHelicoid.PaperGraphHessianPicone
import TwoAxisHelicoid.PaperSmallPhysicalJetHessian

set_option synthInstance.maxSize 1500
noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped NormalGraphNorms
open Set Function Filter Topology InnerProductSpace Matrix Complex MeasureTheory
open scoped Topology ContDiff

def physicalConformalFrame (Y:ℂ→Fin 3→ℝ) (z:ℂ):PhysicalNormalFrameData:=
  (normalGraphChartMetric Y z,normalGraphChartShapeB Y z,normalGraphChartShapeC Y z)

theorem physical_conformal_frame_continuous {U:Set ℂ} (op:IsOpen U) (Y:ℂ→Fin 3→ℝ)
    (geom:∀ z∈U,(∀ j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) :
    ContinuousOn (physicalConformalFrame Y) U ∧ ∀ z∈U,0<(physicalConformalFrame Y z).1 := by
  have ax (z:ℂ) (hz:z∈U):AnalyticAt ℝ Y z:=analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt ((geom z hz).1 j)
  have sx:ContDiffOn ℝ ∞ Y U:=fun z hz=>(ax z hz).contDiffAt.contDiffWithinAt
  have sn:ContDiffOn ℝ ∞ (harmonicChartNormal Y) U:=fun z hz=>
    (harmonicChartNormal_data (ax z hz) (geom z hz).2.1 (geom z hz).2.2).1.contDiffAt.contDiffWithinAt
  have partialC {f:ℂ→Fin 3→ℝ} (sm:ContDiffOn ℝ ∞ f U) (v:ℂ):ContinuousOn (fun z=>planePartial v f z) U:=
    (sm.continuousOn_fderiv_of_isOpen op (by simp)).clm_apply continuousOn_const
  have dotC {f h:ℂ→Fin 3→ℝ} (cf:ContinuousOn f U) (ch:ContinuousOn h U):ContinuousOn (fun z=>f z ⬝ᵥ h z) U:=
    continuousOn_finsetSum _ fun i _=>((continuous_apply i).comp_continuousOn cf).mul ((continuous_apply i).comp_continuousOn ch)
  exact ⟨(dotC (partialC sx 1) (partialC sx 1)).prodMk
    ((dotC (partialC sn 1) (partialC sx 1)).neg.prodMk (dotC (partialC sn 1) (partialC sx I)).neg),
    fun z hz=>(harmonic_chart_weingarten_frame (Filter.eventually_of_mem (op.mem_nhds hz) (fun w hw=>geom w hw))).metric_pos⟩

theorem physical_jacobi_density_eq_jet_hessian {Y:ℂ→Fin 3→ℝ} {z:ℂ}
    (geom:∀ᶠ w in 𝓝 z,(∀ j,HarmonicAt (fun p=>Y p j) w) ∧ ConformalCoordinateDerivatives Y w ∧ Injective (fderiv ℝ Y w))
    (φ:ℂ→ℝ) :
    heightAreaFamilyHessian (physicalConformalFrame Y z) 0 (graphHeightJet φ z) (graphHeightJet φ z)=
      planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2 := by
  rw [jacobiPotentialDensity_weingarten geom]
  exact physical_normal_graph_hessian_zero _ _ _ (harmonic_chart_weingarten_frame geom).metric_pos (graphHeightJet φ z)

/-- Re-express the exact weak equation of one original normal graph as its
first variation on any smaller open patch containing the test support. -/
theorem weak_physical_first_variation {Y:ℂ→Fin 3→ℝ} {u ψ:ℂ→ℝ} {U V:Set ℂ} (sub:V⊆U)
    (zero:PhysicalSheetWeakAreaEquation Y u U)
    (reg:∀ z∈V,0<heightGramFamily (physicalConformalFrame Y z) (graphHeightJet u z))
    (ss:ContDiff ℝ ∞ ψ) (cs:HasCompactSupport ψ) (support:tsupport ψ⊆V) :
    ∫ z,fderiv ℝ (heightAreaFamily (physicalConformalFrame Y z)) (graphHeightJet u z) (graphHeightJet ψ z)=0 := by
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z=>?_)) (zero ψ ss cs (support.trans sub))
  by_cases inside:z∈tsupport ψ
  · exact physical_normal_graph_area_first_variation _ _ _ (graphHeightJet u z) (graphHeightJet ψ z) (reg z (support inside))
  · have jet:graphHeightJet ψ z=0:=by
      apply Prod.ext
      · exact image_eq_zero_of_notMem_tsupport (f:=ψ) inside
      · exact fderiv_of_notMem_tsupport ℝ inside
    simp [jet,image_eq_zero_of_notMem_tsupport inside,fderiv_of_notMem_tsupport ℝ inside]

end TwoAxisHelicoid.Paper
