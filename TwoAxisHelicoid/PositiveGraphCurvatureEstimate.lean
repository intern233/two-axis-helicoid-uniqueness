import TwoAxisHelicoid.PositiveGraphStability
import TwoAxisHelicoid.ConformalChartWeightedStability
import TwoAxisHelicoid.WeightedStableCurvatureEstimate
import TwoAxisHelicoid.OpenSurfaceCoordinateAtlas
import TwoAxisHelicoid.ConformalDomainIntrinsicStability

/-!
The `½`-stable curvature estimate for a minimal surface carrying a positive
small solution of the minimal-graph equation (CM II, the curvature estimate
for `½`-stable surfaces used with Lemma 2.6).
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

private local instance graphEstimateLocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance graphEstimateSigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by infer_instance

/-- **The `½`-stable curvature estimate.** Let `U` be a harmonic,
Euclidean-conformal, regular chart on a connected open set `N`, with
Cartesian form `X = surfaceCartesianEquiv ∘ U`, and let `u > 0` solve the
minimal-graph equation over it (`X + uN` minimal) with
`|u||A| + |∇u| ≤ 1/100` in the conformal normalization. Then the induced
surface is `½`-stable and every compact intrinsic ball of radius `2R`
about `p` satisfies `R |A|(p) ≤ universalWeightedStableCurvatureConstant`. -/
theorem positive_normal_graph_curvature_estimate (N : TopologicalSpace.Opens ℂ)
    [PreconnectedSpace N]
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
    (p : N) {R : ℝ} (positiveR : 0< R)
    (compact : IsCompact {x : N | riemannianEDistOf (euclideanChartMetric N U smooth regular) p x≤
      ENNReal.ofReal (2*R)}) :
    R*surfaceCurvatureScale (fun x : N => surfaceCartesianEquiv (U x)) p≤
      universalWeightedStableCurvatureConstant := by
  set g := euclideanChartMetric N U smooth regular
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
  -- planar half stability from the positive solution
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
  have stable : ∀ f : N → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*(1/2)*surfaceGaussianCurvature g x) f :=
    fun f smoothf compactf => conformal_chart_weighted_intrinsic_stability N smooth harmonic
      conformal regular (1/2) planar smoothf compactf
  -- the immersion hypotheses of the weighted curvature estimate
  let Y : N → Fin 3 → ℝ := fun x => surfaceCartesianEquiv (U x)
  have smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y :=
    surfaceCartesianEquiv.contDiff.contMDiff.comp (euclidean_chart_restriction_smooth N U smooth)
  have actual : coordinateToEuclidean ∘ Y=(fun x : N => U x) := by
    funext x
    exact surfaceEuclidean_toCartesian _
  have isometric (x : N) (v w : TangentSpace 𝓘(ℝ,ℂ) x) :
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w)=
        g.inner x v w := by
    rw [actual]
    rfl
  have harmonicX (z : ℂ) (hz : z∈N) : HarmonicAt X z :=
    (harmonic z hz).comp_CLM surfaceCartesianEquiv.toContinuousLinearMap
  have smoothX (z : ℂ) (hz : z∈N) : ContDiffAt ℝ ∞ X z := (analytic z hz).contDiffAt
  have mean (z : ℂ) (hz : z∈N) : coordinateMeanCurvature X z=0 := by
    have differentiable := (smoothX z hz).differentiableAt (by simp)
    obtain ⟨equal,orthogonal⟩ :=
      (conformalCoordinateDerivatives_iff_dot differentiable).mp (data z hz).2
    exact conformal_harmonic_coordinate_mean_curvature_zero (harmonicX z hz) rfl equal.symm
      orthogonal
  have reg := open_surface_regular_atlas N smoothX regularX
  have minimalAtlas := open_surface_minimal_atlas N mean
  have nonpositive := conformal_chart_nonpositive_curvature N smooth harmonic conformal regular
  exact weighted_stable_immersed_universal_curvature_estimate g smoothY isometric reg minimalAtlas
    nonpositive (1/2) le_rfl stable p R positiveR compact

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.positive_normal_graph_curvature_estimate
