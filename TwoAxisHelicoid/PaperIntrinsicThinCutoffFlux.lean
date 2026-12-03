import TwoAxisHelicoid.PaperRadialProfileGradientAction
import TwoAxisHelicoid.PaperThinTransitionPhysicalCutoff
import TwoAxisHelicoid.PaperTrueHarmonicParametersForArea
import TwoAxisHelicoid.PaperPhysicalRadialCutoffFlux
import TwoAxisHelicoid.PaperConformalChartGreenFlux
import TwoAxisHelicoid.PaperOriginalPhysicalRadiusCutoff
import TwoAxisHelicoid.PaperOriginalLogRadiusSmooth
import TwoAxisHelicoid.SmoothRadialBump

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Manifold Complex Matrix Laplacian InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem PaperSurface.thin_cutoff_intrinsic_flux_on_parameter (s:PaperSurface)
    {R t C:ℝ} (rp:0<R) (ht:1<t) (bd:∀ u:ℝ,|deriv (thinRadialProfile t ht) u|≤C)
    (q:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞) {z:ℂ} (src:z∈q.source)
    (harm:∀ k,HarmonicAt (fun w=>s.position (q w) k) z)
    (conf:ConformalCoordinateDerivatives (s.position ∘ q) z)
    (inj:Injective (fderiv ℝ (s.position ∘ q) z)):
    |tangentSectionAction (I:=𝓘(ℝ,ℂ))
      (gradG s.physicalInducedMetric ⟨s.physicalLogRadius,s.physical_log_radius_smooth⟩)
      (fun p=>thinRadialProfile t ht (‖coordinateToEuclidean (s.position p)‖^2/R^2)) (q z)| ≤ 4*C/R^2 :=
  s.profile_intrinsic_flux_on_parameter (thinRadialProfile t ht) (thinRadialProfile t ht).contDiff rp bd q src harm conf inj

end TwoAxisHelicoid.Paper
