import TwoAxisHelicoid.CoefficientCurvatureContinuity
import TwoAxisHelicoid.GaussianCurvatureCoordinates
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.PartialDiffeomorph

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Bundle Manifold
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem planar_coefficientSectional_continuousAt
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {z : ℂ} (smooth : ContDiffAt ℝ ∞ b z)
    (symmetric : ∀ u v,b z u v=b z v u)
    (positive : ∀ v,v≠0 → 0<b z v v) :
    ContinuousAt (fun w => coefficientSectional b w 1 I) z := by
  have smoothGram : ContDiffAt ℝ ∞ (coefficientGram b) z := contDiffAt_coefficientGram smooth
  have first : ContDiffAt ℝ ∞ (fderiv ℝ (coefficientGram b)) z := smoothGram.fderiv_right (by simp)
  have second : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ (coefficientGram b))) z :=
    first.fderiv_right (by simp)
  have smoothJet : ContDiffAt ℝ ∞ (jet2 (coefficientGram b)) z := smoothGram.prodMk (first.prodMk second)
  have numerator : ContinuousAt (fun w => coefficientRm04 b w 1 I I 1) z :=
    ((curvature_jet_smooth_at (positive_coefficientGram_determinant_ne_zero positive)
      1 I I 1).comp z smoothJet).continuousAt
  have continuousB := smooth.continuousAt
  have denominator : ContinuousAt (fun w => b w 1 1*b w I I-(b w 1 I)^2) z := by fun_prop
  have nonzero : b z 1 1*b z I I-(b z 1 I)^2≠0 :=
    (planarMetricDeterminant_positive (b := fun _ : ℂ => b z)
      (fun _ => symmetric) (fun _ => positive) 0).ne'
  exact numerator.div denominator nonzero

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]

/-- Gaussian curvature of the supplied smooth metric is continuous.
Its definition uses an arbitrary orthonormal frame, but local curvature
naturality removes that choice before proving regularity. -/
theorem surfaceGaussianCurvature_continuous
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) : Continuous (surfaceGaussianCurvature g) := by
  rw [continuous_iff_continuousAt]
  intro p
  let Φ := (DifferentialGeometry.Topology.PartialDiffeomorph.extendedChart
    (I := 𝓘(ℝ,ℂ)) p).symm
  have target : p∈Φ.target := by
    change p∈(extChartAt 𝓘(ℝ,ℂ) p).source
    rw [extChartAt_source]
    exact mem_chart_source ℂ p
  let z := Φ.symm p
  have source : z∈Φ.source := Φ.map_target target
  let b := pullbackMetricCoefficients g Φ
  have smoothB : ContDiffAt ℝ ∞ b z :=
    (contDiffOn_pullback_metric_coefficients g Φ.open_source Φ.contMDiffOn_toFun).contDiffAt
      (Φ.open_source.mem_nhds source)
  have localΦ : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (Φ : ℂ → M) z :=
    ⟨Φ,source,fun _ _ => rfl⟩
  have positive (v : ℂ) (nonzero : v≠0) : 0<b z v v :=
    pullbackMetricCoefficients_pos g (localΦ.mfderivToContinuousLinearEquiv (by simp)).injective nonzero
  have continuousK := planar_coefficientSectional_continuousAt smoothB (fun v w => g.symm _ _ _) positive
  have composition : ContinuousAt (fun q => coefficientSectional b (Φ.symm q) 1 I) p :=
    continuousK.comp (Φ.contMDiffOn_invFun.continuousOn.continuousAt (Φ.open_target.mem_nhds target))
  apply composition.congr_of_eventuallyEq
  filter_upwards [Φ.open_target.mem_nhds target] with q hq
  have localAt : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (Φ : ℂ → M) (Φ.symm q) :=
    ⟨Φ,Φ.map_target hq,fun _ _ => rfl⟩
  have identity := local_diffeomorph_gaussian_curvature g localAt
  have right : Φ (Φ.symm q)=q := Φ.right_inv hq
  rw [right] at identity
  exact identity.symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.surfaceGaussianCurvature_continuous
