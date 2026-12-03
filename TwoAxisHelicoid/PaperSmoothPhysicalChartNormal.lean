import TwoAxisHelicoid.EuclideanUnitChartNormal
import TwoAxisHelicoid.PaperStatements

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Matrix
open scoped Topology ContDiff RealInnerProductSpace

/-- Smoothness of the actual normalized Euclidean cross product at every regular point of a smooth chart. -/
theorem smooth_actual_chart_unit_normal {Y:ℂ→Fin 3→ℝ} {z:ℂ} (sm:ContDiffAt ℝ ∞ Y z)
    (reg:Injective (fderiv ℝ Y z)) : ContDiffAt ℝ ∞ (euclideanUnitChartNormal Y) z:=by
  have hd:=sm.fderiv_right (m:=∞) (by simp)
  have hh (v:ℂ) (j:Fin 3):ContDiffAt ℝ ∞ (fun w=>fderiv ℝ Y w v j) z:=
    ((ContinuousLinearMap.proj j:(Fin 3→ℝ)→L[ℝ]ℝ).contDiff.contDiffAt).comp _ (hd.clm_apply contDiffAt_const)
  have sc:ContDiffAt ℝ ∞ (surfaceTangentCross Y) z:=by
    apply contDiffAt_pi.mpr
    intro j
    fin_cases j <;> simp only [surfaceTangentCross,cross_apply] <;>
      exact ((hh _ _).mul (hh _ _)).sub ((hh _ _).mul (hh _ _))
  have eu:=coordinateToEuclidean.contDiff.contDiffAt.comp _ sc
  have nz:coordinateToEuclidean (surfaceTangentCross Y z)≠0:=fun h=>surfaceTangentCross_ne_zero_of_injective reg
    (surfaceCartesianEquiv.symm.injective (h.trans coordinateToEuclidean.map_zero.symm))
  exact ((eu.norm ℝ nz).inv (norm_ne_zero_iff.mpr nz)).smul eu

end TwoAxisHelicoid.Paper
