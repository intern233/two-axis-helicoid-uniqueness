import TwoAxisHelicoid.PaperOuterShapeGaussAlternative
import TwoAxisHelicoid.PaperPhysicalGaussAlternative
import TwoAxisHelicoid.PaperGaussPoleFromShape
import TwoAxisHelicoid.PaperRawUnboundedGauss
import TwoAxisHelicoid.ChartGaussianShapeIdentity
import TwoAxisHelicoid.AmbientHarmonicImmersion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff

/-- On an arbitrary genuine raw surface (either normal, arbitrary induced atlas),
a height double pole and bounded end Gaussian curvature leave just two cases:
a meromorphic Gauss map or logarithmic Gauss differential of order minus two. -/
theorem raw_height_and_polar_curvature_gauss_alternative {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y := (fun x : M => WithLp.ofLp (x : E3)) ∘ E.coord.symm
    MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0 →
    meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = ((-2:ℤ):WithTop ℤ) →
    (∃ T C : ℝ, 0≤C ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), T≤|Real.log ‖immersionGaussMap Y z‖| → |chartGaussianCurvature Y z|≤C) →
    MeromorphicAt (immersionGaussMap Y) 0 ∨ (MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
      meromorphicOrderAt (immersionGaussLogDerivative Y) 0 = ((-2:ℤ):WithTop ℤ)) := by
  let _ := S
  let _ := hS.1
  intro E hE
  let F := fun x : M => WithLp.ofLp (x : E3)
  let Y := F ∘ E.coord.symm
  intro _ hh ho curvature
  obtain ⟨T,C₀,cpos,bound⟩ := curvature
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart F d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic hM hS normal.continuous normal.unit d hd
    exact ⟨fun i => (harm w hw).1.comp_CLM (ContinuousLinearMap.proj i),(harm w hw).2,(reg w hw).2⟩
  have never : ∀ᶠ z in 𝓝[≠] (0:ℂ), immersionComplexCoefficient Y z 2 ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hh).mp (by rw [ho]; norm_num)
  have he := harmonic_immersion_chart_maximal charts hE
  have rs : RegularImmersionChart F E.coord := by
    intro z hz
    have q := he z hz
    exact ⟨(analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt (q.1 j))).contDiffAt,q.2.2⟩
  have area {z : ℂ} (hz : z∈E.coord.target) : coordinateMeanCurvature Y z=0 := by
    have q := he z hz
    have ha := spatial_harmonic_of_coordinates q.1
    have ⟨a,b⟩ := (conformalCoordinateDerivatives_iff_dot ((rs z hz).1.differentiableAt (by norm_num))).mp q.2.1
    exact conformal_harmonic_coordinate_mean_curvature_zero ha rfl a.symm b
  have target : E.coord.target ∈ 𝓝[≠] (0:ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have regular : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ Y z ∧ ConformalCoordinateDerivatives Y z := by
    filter_upwards [target] with z hz
    exact ⟨(rs z hz).1.differentiableAt (by norm_num),(he z hz).2.1⟩
  have shape : ∀ᶠ z in 𝓝[≠] (0:ℂ), T≤|Real.log ‖immersionGaussMap Y z‖| → ‖fderiv ℝ (euclideanUnitChartNormal Y) z 1‖≤
      Real.sqrt C₀*‖coordinateToEuclidean (fderiv ℝ Y z 1)‖ := by
    filter_upwards [target,bound] with z hz hb
    exact fun high => minimal_gaussian_bound_implies_shape_bound rs hz (area hz) cpos (hb high) 1
  have ag : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ (immersionGaussMap Y) z := by
    filter_upwards [target,never] with z hz non
    have r := he z hz
    apply nullGauss_analyticAt_of_height _ (immersionComplexCoefficient_null r.2.1) non
    exact fun i => scalarComplexCoefficient_analyticAt (r.1 i)
  exact actual_gauss_alternative_of_height_and_outer_shape Y regular ag hh ho (Real.sqrt_nonneg _) shape

end TwoAxisHelicoid.Paper
