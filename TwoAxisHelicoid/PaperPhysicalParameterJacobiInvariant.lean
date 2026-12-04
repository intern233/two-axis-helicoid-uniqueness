import TwoAxisHelicoid.PaperCoverPhysicalInducedMetric
import TwoAxisHelicoid.PaperCoverGaussian
import TwoAxisHelicoid.ConformalChartIntrinsicStability

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Metric Topology Manifold Bundle InnerProductSpace
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance (U:TopologicalSpace.Opens ℂ):LocallyCompactSpace U:=U.isOpen.locallyCompactSpace
private local instance (U:TopologicalSpace.Opens ℂ):SigmaCompactSpace U:=by infer_instance

/-- The Jacobi potential of an actual parametrization, together with its
radially weighted version, measured using the intrinsic curvature of the
original surface. The weighted quantity is independent of disk coordinates. -/
theorem physical_parameter_weighted_jacobi_identity
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (U:TopologicalSpace.Opens ℂ) (X:M→E3) (sX:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X)
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (actual:∀ p v w,g.inner p v w=inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p w))
    (F:U→M) (loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F)
    (Z:ℂ→E3) (eq:∀ q:U,X (F q)=Z q) (smooth:ContDiffOn ℝ ∞ Z U) (harm:∀ z∈U,HarmonicAt Z z)
    (iso:∀ z∈U,⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖)
    (reg:∀ z∈U,Injective (fderiv ℝ Z z)) (q:U):
    jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) q=
      -2*surfaceGaussianCurvature g (F q)*‖fderiv ℝ Z q 1‖^2 ∧
    (‖Z q‖/‖fderiv ℝ Z q 1‖)^2*((1/2)*jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) q)=
      -surfaceGaussianCurvature g (F q)*‖X (F q)‖^2 := by
  have met:=covering_open_physical_induced_metric U X sX g actual F loc Z eq smooth reg
  have gauss:surfaceGaussianCurvature (euclideanChartMetric U Z smooth reg) q=surfaceGaussianCurvature g (F q):=by
    rw [←met,local_pullback_gaussian_curvature]
  have jac:=(conformal_chart_gaussian_density U smooth harm iso reg q).2
  rw [gauss] at jac
  have v:‖fderiv ℝ Z q 1‖≠0:=norm_ne_zero_iff.mpr (fun H=>one_ne_zero (reg q q.property (H.trans (map_zero _).symm)))
  refine ⟨jac.symm,?_⟩
  rw [←jac,eq]
  field_simp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_parameter_weighted_jacobi_identity
