import TwoAxisHelicoid.PaperPhysicalDoubleLeafStability
import TwoAxisHelicoid.PaperHarmonicLeafDiskLift

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex InnerProductSpace MeasureTheory
open scoped ContDiff Topology

theorem parameter_jacobi_potential_germ {X Y:ℂ→Fin 3→ℝ} {z:ℂ} (h:X=ᶠ[𝓝 z]Y) :
    jacobiPotentialDensity X z=jacobiPotentialDensity Y z := by
  have normals:harmonicChartNormal X=ᶠ[𝓝 z]harmonicChartNormal Y:=by
    filter_upwards [h.fderiv (𝕜:=ℝ)] with w eq
    simp only [harmonicChartNormal,planePartial,eq]
  simp only [jacobiPotentialDensity,planePartial,normals.fderiv_eq (𝕜:=ℝ)]

theorem parameter_harmonic_geometry_of_germ {X Y:ℂ→Fin 3→ℝ} {z:ℂ} (h:X=ᶠ[𝓝 z]Y)
    (g:(∀ k,HarmonicAt (fun w=>Y w k) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) :
    (∀ k,HarmonicAt (fun w=>X w k) z) ∧ ConformalCoordinateDerivatives X z ∧ Injective (fderiv ℝ X z) := by
  obtain ⟨harm,conf,inj⟩:=g
  have a:AnalyticAt ℝ Y z:=analyticAt_pi_iff.mpr fun k=>_root_.HarmonicAt.analyticAt (harm k)
  have diff:=a.differentiableAt
  refine ⟨fun j=>(harmonicAt_congr_nhds (h.fun_comp (fun v:Fin 3→ℝ=>v j))).mpr (harm j),?_,?_⟩
  · apply (conformalCoordinateDerivatives_iff_dot (diff.congr_of_eventuallyEq h)).mpr
    rw [h.fderiv_eq (𝕜:=ℝ)]
    exact (conformalCoordinateDerivatives_iff_dot diff).mp conf
  · rwa [h.fderiv_eq (𝕜:=ℝ)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parameter_jacobi_potential_germ
#print axioms TwoAxisHelicoid.Paper.parameter_harmonic_geometry_of_germ
