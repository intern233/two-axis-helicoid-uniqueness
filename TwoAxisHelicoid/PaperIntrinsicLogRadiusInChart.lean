import TwoAxisHelicoid.PaperIntrinsicParameterWeakLaplacian
import TwoAxisHelicoid.PaperTrueHarmonicParametersForArea
import TwoAxisHelicoid.PaperOriginalLogRadiusSmooth
import TwoAxisHelicoid.PaperWeakSourceEqualityOnPlane
import TwoAxisHelicoid.PaperCompactLogFluxIntegrable

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory Manifold Complex Function Topology Matrix Laplacian InnerProductSpace
open scoped Manifold Topology ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- In each genuine harmonic conformal parameter, the Laplace--Beltrami
operator of the original physical induced metric on log(1+|X|²) is
four times the regularized radial tilt, pointwise. -/
theorem PaperSurface.intrinsic_log_radius_in_harmonic_chart (s:PaperSurface)
    (q:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞)
    (geom:∀ z∈q.source,(∀ k,HarmonicAt (fun w=>s.position (q w) k) z) ∧
      ConformalCoordinateDerivatives (s.position ∘ q) z ∧ Injective (fderiv ℝ (s.position ∘ q) z))
    {z:ℂ} (inside:z∈q.source):
    let Y:=s.position ∘ q
    ΔG (I:=𝓘(ℝ,ℂ)) s.physicalInducedMetric ⟨s.physicalLogRadius,s.physical_log_radius_smooth⟩ (q z) =
      4*(1+(harmonicChartNormal Y z ⬝ᵥ Y z)^2)/(1+Y z ⬝ᵥ Y z)^2 := by
  intro Y
  let _ := ChartedSpace.locallyCompactSpace ℂ s.carrier
  let _ := s.closedEmbedding.isEmbedding.secondCountableTopology
  let g:=s.physicalInducedMetric
  let h:=s.physicalLogRadius
  let D:=ΔG (I:=𝓘(ℝ,ℂ)) g ⟨h,s.physical_log_radius_smooth⟩
  let l:=fun w=>planePartial 1 Y w ⬝ᵥ planePartial 1 Y w
  let G:=fun w=>4*l w*(1+(harmonicChartNormal Y w ⬝ᵥ Y w)^2)/(1+Y w ⬝ᵥ Y w)^2
  let V:=fun w=>Real.log (1+Y w ⬝ᵥ Y w)
  have hp:h ∘ q=V:=s.physical_log_radius_in_any_parameter q
  have an(w:ℂ)(i:w∈q.source):AnalyticAt ℝ Y w:=analyticAt_pi_iff.mpr fun k=>_root_.HarmonicAt.analyticAt ((geom w i).1 k)
  have cn(w:ℂ)(i:w∈q.source):AnalyticAt ℝ (harmonicChartNormal Y) w:=
    (harmonicChartNormal_data (an w i) (geom w i).2.1 (geom w i).2.2).1
  have la(w:ℂ)(i:w∈q.source):AnalyticAt ℝ l w:=
    (spatialDotBilinear.analyticAt_bilinear (_, _)).comp₂ (planePartial_analyticAt (an w i) 1) (planePartial_analyticAt (an w i) 1)
  have lc:ContinuousOn l q.source:=fun w i=>(la w i).continuousAt.continuousWithinAt
  have gc:ContinuousOn G q.source:=by
    intro w i
    let dot:=spatialDotBilinear
    have b:AnalyticAt ℝ (fun y=>harmonicChartNormal Y y ⬝ᵥ Y y) w:=(dot.analyticAt_bilinear (_, _)).comp₂ (cn w i) (an w i)
    have t:AnalyticAt ℝ (fun y=>Y y ⬝ᵥ Y y) w:=(dot.analyticAt_bilinear (_, _)).comp₂ (an w i) (an w i)
    have nn:0≤Y w ⬝ᵥ Y w:=by simpa only [star_trivial] using dotProduct_star_self_nonneg (Y w)
    exact (((continuousAt_const.mul (la w i).continuousAt).mul (continuousAt_const.add (b.continuousAt.pow 2))).div
      ((continuousAt_const.add t.continuousAt).pow 2) (pow_ne_zero 2 (show 1+Y w ⬝ᵥ Y w≠0 by linarith))).continuousWithinAt
  have dc:Continuous D:=(divergence_g_contMDiff g (gradG (I:=𝓘(ℝ,ℂ)) g ⟨h,s.physical_log_radius_smooth⟩)).continuous
  have m(w:ℂ)(i:w∈q.source):=s.harmonic_parameter_bilinear_metric q i (geom w i).1 (geom w i).2.1 (geom w i).2.2
  have eq:=continuous_plane_sources_eq_of_weak_tests q.open_source
    (lc.mul (dc.comp_continuousOn q.contMDiffOn_toFun.continuousOn)) gc
    (fun φ sf cf sub=>by
      refine ⟨fun w=>planePartial 1 φ w*planePartial 1 V w+planePartial I φ w*planePartial I V w,
        compact_test_dirichlet_flux_integrable sf cf (fun w i=>(log_radius_chart_analytic (geom w (sub i)).1).contDiffAt),?_,?_⟩
      · have id:=intrinsic_parameter_weak_laplacian g q l (fun w i=>(m w i).1.le)
          (fun w i=>((PartialDiffeomorph.isLocalDiffeomorphAt (I:=𝓘(ℝ,ℂ)) (J:=𝓘(ℝ,ℂ)) (n:=∞) q i).mfderivToContinuousLinearEquiv (by simp)).surjective)
          (fun w i=>(m w i).2) s.physical_log_radius_smooth sf cf sub
        rw [hp] at id
        exact id
      · simpa only [←add_assoc,G,l,V] using actual_log_radius_compact_weak_equation (X:=Y) sf cf (fun w i=>geom w (sub i)))
  have result:=eq inside
  change l z*D (q z) = 4*l z*(1+(harmonicChartNormal Y z ⬝ᵥ Y z)^2)/(1+Y z ⬝ᵥ Y z)^2 at result
  apply mul_left_cancel₀ (m z inside).1.ne'
  calc
    _ = _ := result
    _ = _ := by ring

end TwoAxisHelicoid.Paper
