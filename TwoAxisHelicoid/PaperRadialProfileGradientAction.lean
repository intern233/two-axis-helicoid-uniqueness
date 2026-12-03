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

theorem PaperSurface.profile_intrinsic_flux_on_parameter (s:PaperSurface)
    (χ:ℝ→ℝ) (smooth:ContDiff ℝ ∞ χ) {R C:ℝ} (rp:0<R) (bd:∀ t:ℝ,|deriv χ t|≤C)
    (q:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞) {z:ℂ} (src:z∈q.source)
    (harm:∀ k,HarmonicAt (fun w=>s.position (q w) k) z)
    (conf:ConformalCoordinateDerivatives (s.position ∘ q) z)
    (inj:Injective (fderiv ℝ (s.position ∘ q) z)):
    |tangentSectionAction (I:=𝓘(ℝ,ℂ))
      (gradG s.physicalInducedMetric ⟨s.physicalLogRadius,s.physical_log_radius_smooth⟩)
      (fun p=>χ (‖coordinateToEuclidean (s.position p)‖^2/R^2)) (q z)| ≤ 4*C/R^2 := by
  let Y:=s.position ∘ q
  let l:=planePartial 1 Y z ⬝ᵥ planePartial 1 Y z
  have m:=s.harmonic_parameter_bilinear_metric q src harm conf inj
  have sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun p=>χ (‖coordinateToEuclidean (s.position p)‖^2/R^2)):=by
    apply smooth.contMDiff.comp
    simp only [div_eq_mul_inv]
    exact (((contDiff_norm_sq ℝ).contMDiff.comp s.physical_position_smooth_immersion.1).mul (contMDiff_const (c:=(R^2)⁻¹)))
  have flux:=conformal_parameter_weighted_green_flux s.physicalInducedMetric sm s.physical_log_radius_smooth
    q z ((q.contMDiffOn_toFun.contMDiffAt (q.open_source.mem_nhds src)).mdifferentiableAt (by simp))
    (((PartialDiffeomorph.isLocalDiffeomorphAt (I:=𝓘(ℝ,ℂ)) (J:=𝓘(ℝ,ℂ)) (n:=∞) q src).mfderivToContinuousLinearEquiv (by simp)).surjective) l m.2
  have test:(fun p=>χ (‖coordinateToEuclidean (s.position p)‖^2/R^2)) ∘ q=fun w=>χ (Y w ⬝ᵥ Y w / R^2):=by
    funext w
    dsimp only [Function.comp_apply,Y]
    rw [←real_inner_self_eq_norm_sq,disk_cartesian_inner]
  rw [test,s.physical_log_radius_in_any_parameter] at flux
  have estimate:=physical_radial_log_cutoff_flux_bound harm conf inj χ rp
    (smooth.differentiable (by simp) _) (bd _)
  have lp:0<l:=m.1
  have e:=congrArg abs flux
  rw [abs_mul,abs_of_pos lp] at e
  apply (mul_le_mul_iff_right₀ lp).mp
  calc
    _ = _ := e
    _ ≤ (4*C/R^2)*l := estimate
    _ = _ := mul_comm _ _

end TwoAxisHelicoid.Paper
