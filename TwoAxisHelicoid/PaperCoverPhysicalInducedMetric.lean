import TwoAxisHelicoid.PaperActualStableCoverDiskExcluded

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory Laplacian
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

private local instance (U:TopologicalSpace.Opens ℂ) : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
private local instance (U:TopologicalSpace.Opens ℂ) : SigmaCompactSpace U := by infer_instance

/-- Identify the pullback metric of the actual spatial immersion on any
open parameter domain, with no assumption on the spatial origin. -/
theorem covering_open_physical_induced_metric {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] (U:TopologicalSpace.Opens ℂ)
    (X:M→E3) (sX:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X) (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (actual:∀ p v w,g.inner p v w=inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p w))
    (F:U→M) (loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F)
    (Z:ℂ→E3) (eq:∀ q:U,X (F q)=Z q)
    (smooth:ContDiffOn ℝ ∞ Z U) (reg:∀ z∈U,Function.Injective (fderiv ℝ Z z)) :
    localPullMetric g F loc=euclideanChartMetric U Z smooth reg := by
  have der (q:U) (v:ℂ):mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X (F q) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F q v)=fderiv ℝ Z q v:=by
    have same:X ∘ F=(fun p:U=>Z p):=funext eq
    have comp:=mfderiv_comp q ((sX (F q)).mdifferentiableAt (by simp)) (loc.contMDiff.mdifferentiableAt (by simp))
    rw [same,mfderiv_restrict_open,mfderiv_eq_fderiv] at comp
    exact (congrArg (fun D:ℂ→L[ℝ]E3=>D v) comp).symm
  apply SmoothRiemannianMetric.ext_inner
  intro q v w
  exact (localPullMetric_inner g F loc q v w).trans
    ((actual (F q) _ _).trans ((congrArg₂ (inner ℝ) (der q v) (der q w)).trans
      (euclideanChartMetric_inner U Z smooth reg q v w).symm))

/-- Stability with any coupling is inherited by the actual induced
metric on a covering parameter domain. -/
theorem covering_open_physical_induced_stability {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (U:TopologicalSpace.Opens ℂ) (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (F:U→M) (loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F) (K:SmoothRiemannianMetric 𝓘(ℝ,ℂ) U)
    (form:localPullMetric g F loc=K) (c:ℝ)
    (stable:∀ u:M→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
      0 ≤ intrinsicJacobiEnergy g (fun p=>c*(-2*surfaceGaussianCurvature g p)) u) :
    ∀ u:U→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
      0 ≤ intrinsicJacobiEnergy K (fun p=>c*(-2*surfaceGaussianCurvature K p)) u := by
  intro u su cu
  have cvg:Continuous (fun p=>c*(-2*surfaceGaussianCurvature g p)):=
    continuous_const.mul (continuous_const.mul (surfaceGaussianCurvature_continuous g))
  have sk:=riemannian_covering_pullback_stability g loc cvg stable su cu
  have cp : (fun p=>c*(-2*surfaceGaussianCurvature K p))=(fun p=>c*(-2*surfaceGaussianCurvature g p)) ∘ F:=by
    funext p
    rw [←form,local_pullback_gaussian_curvature g loc p]
    rfl
  rw [cp,←form]
  exact sk

end TwoAxisHelicoid.Paper
