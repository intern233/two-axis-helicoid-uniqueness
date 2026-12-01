import TwoAxisHelicoid.PositiveGraphCurvatureEstimate

/-!
# CM II Lemma 2.6 for domains of a conformally parametrized minimal surface

Let `U` be a harmonic, conformal, regular parametrization of a minimal surface over an open set
`N ⊆ ℂ` (for an embedded minimal disk, its uniformizing parametrization; every subdomain `Ω` of
the disk is such an `N`). If `u > 0` solves the minimal normal-graph equation over `N`
(`X + u N_X` is minimal) with `|u| |A| + |∇u| ≤ 1/100` (in the conformal normalization, i.e.
for the intrinsic quantities), then the whole domain `N` is `½`-stable for the induced metric:
`0 ≤ ∫ |∇φ|² - ½ |A|² φ²` for every smooth compactly supported `φ` on `N`
(`positive_normal_graph_domain_half_stable`).

This is CM II Lemma 2.6 globally over the domain (no smallness of the domain, no chart
decomposition): the chart-local Barta argument `positive_normal_graph_half_stable` holds for
every test function supported in `N`, and the conformal transfer
`conformal_chart_weighted_intrinsic_stability` turns it into the intrinsic inequality. The same
two steps are used inside `positive_normal_graph_curvature_estimate`; here the intrinsic
`½`-stability is exposed as a statement of its own.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Matrix Manifold Bundle InnerProductSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance halfStableDomainLocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance halfStableDomainSigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by infer_instance

/-- **CM II Lemma 2.6 on a domain.** A positive small solution of the minimal normal-graph
equation over a conformally parametrized minimal surface makes the whole domain `½`-stable for
the induced metric. -/
theorem positive_normal_graph_domain_half_stable (N : TopologicalSpace.Opens ℂ)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)} (smooth : ContDiffOn ℝ ∞ U N)
    (harmonic : ∀ z∈N,HarmonicAt U z)
    (conformal : ∀ z∈N,⟪fderiv ℝ U z 1,fderiv ℝ U z I⟫=0 ∧ ‖fderiv ℝ U z 1‖=‖fderiv ℝ U z I‖)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ U z))
    {u : ℂ → ℝ} (smoothU : ContDiffOn ℝ ∞ u N) (positiveU : ∀ z∈N,0< u z)
    (small : ∀ z∈N,|u z| * Real.sqrt (jacobiPotentialDensity (surfaceCartesianEquiv ∘ U) z/
        normalGraphChartMetric (surfaceCartesianEquiv ∘ U) z)+
      Real.sqrt (((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)/
        normalGraphChartMetric (surfaceCartesianEquiv ∘ U) z)≤1/100)
    (minimal : ∀ z∈N,coordinateMeanCurvature (fun w => (surfaceCartesianEquiv ∘ U) w+
      u w • harmonicChartNormal (surfaceCartesianEquiv ∘ U) w) z=0)
    {φ : N → ℝ} (smoothφ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ) (compactφ : HasCompactSupport φ) :
    0 ≤ intrinsicJacobiEnergy (euclideanChartMetric N U smooth regular)
      (fun x => -surfaceGaussianCurvature (euclideanChartMetric N U smooth regular) x) φ := by
  let X := surfaceCartesianEquiv ∘ U
  have data (z : ℂ) (hz : z∈N) :=
    euclidean_coordinate_data_of_harmonic_conformal (harmonic z hz) (conformal z hz)
  have analytic (z : ℂ) (hz : z∈N) : AnalyticAt ℝ X z :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt ((data z hz).1 j)
  have back : coordinateToEuclidean ∘ X=U := by
    funext w
    exact surfaceEuclidean_toCartesian (U w)
  have derivative (z : ℂ) (hz : z∈N) : fderiv ℝ U z=coordinateToEuclidean.comp (fderiv ℝ X z) := by
    rw [←back]
    exact (coordinateToEuclidean.hasFDerivAt.comp z
      (analytic z hz).differentiableAt.hasFDerivAt).fderiv
  have regularX (z : ℂ) (hz : z∈N) : Function.Injective (fderiv ℝ X z) := by
    intro a b hab
    apply regular z hz
    rw [derivative z hz,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hab]
  have planar : ∀ v : ℝ × ℝ → ℝ,ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport (scalarComplexLift v)⊆N →
      0≤ planarQuadraticEnergy (fun p => 1/2*jacobiPotentialDensity X (planeComplex p)) v := by
    intro v smoothV compactV supportV
    rw [planarQuadraticEnergy_eq_complex_integral (W := fun z => 1/2*jacobiPotentialDensity X z)
      smoothV]
    exact positive_normal_graph_half_stable N.isOpen (fun z hz => (data z hz).1)
      (fun z hz => (data z hz).2) regularX smoothU positiveU small minimal
      (smoothV.comp Complex.equivRealProdCLM.contDiff)
      (compactV.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph) supportV
  have stable := conformal_chart_weighted_intrinsic_stability N smooth harmonic conformal regular
    (1/2) planar smoothφ compactφ
  have e : (fun x => -2*(1/2)*surfaceGaussianCurvature (euclideanChartMetric N U smooth regular) x) =
      (fun x => -surfaceGaussianCurvature (euclideanChartMetric N U smooth regular) x) := by
    funext x
    ring
  rwa [e] at stable

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.positive_normal_graph_domain_half_stable
