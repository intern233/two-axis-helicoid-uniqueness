import TwoAxisHelicoid.PaperFiniteExponentialPlaneDisk
import TwoAxisHelicoid.MinimalNonpositiveCurvature
import TwoAxisHelicoid.StableUniversalCurvatureEstimate
import TwoAxisHelicoid.ImmersedParameterCurvatureScale

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The local physical Schoen estimate only needs stability of full planar local parametrizations. The leaf itself may have arbitrary topology and its compactly supported tests are not assumed stable. -/
theorem local_schoen_from_planar_parametrization_stability {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [SigmaCompactSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y:M→Fin 3→ℝ}
    (sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y) (im:∀ p,Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) Y p))
    (metric:∀ (p:M) (v w:TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (reg:∀ p,RegularImmersionChart Y (chartAt ℂ p))
    (minY:∀ p,coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    (q:M) {R:ℝ} (rp:0<R) (compact:IsCompact {y|riemannianEDistOf g q y≤ENNReal.ofReal (3*R)})
    (stable:∀ (F:ℂ→M) (loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F),F 0=q →
      let h:=localPullMetric g F loc
      ∀ φ:ℂ→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ → HasCompactSupport φ →
        0 ≤ intrinsicJacobiEnergy h (fun z=> -2*surfaceGaussianCurvature h z) φ):
    R*surfaceCurvatureScale Y q≤4*universalStableCurvatureConstant := by
  have sec:=minimal_nonpos_curv_sectional g sm metric reg minY
  obtain ⟨F,loc,f0,balls⟩:=finite_exp_plane_parameter_with_compact_balls g q rp sec compact
  let h:=localPullMetric g F loc
  let Z:=Y ∘ F
  have smooth:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Z:=sm.comp loc.contMDiff
  have data (z:ℂ):ContDiffAt ℝ ∞ Z z ∧ Injective (fderiv ℝ Z z):=by
    refine ⟨(smooth z).contDiffAt,?_⟩
    change Injective (fderiv ℝ (Y ∘ F) z)
    have chain:=mfderiv_comp z ((sm (F z)).mdifferentiableAt (by simp)) ((loc z).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at chain
    change fderiv ℝ (Y ∘ F) z = (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) Y (F z) : ℂ →L[ℝ] (Fin 3→ℝ)).comp
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z : ℂ →L[ℝ] ℂ) at chain
    rw [chain]
    exact (im (F z)).comp (((loc z).mfderivToContinuousLinearEquiv (by simp)).injective)
  have pos (z:ℂ):RegularImmersionChart Z (chartAt ℂ z):=fun v _=>data v
  have minimal (z:ℂ):coordinateMeanCurvature (Z ∘ (chartAt ℂ z).symm) ((chartAt ℂ z) z)=0:=
    continuous_minimal_surface_parameter reg minY loc.contMDiff.continuous.continuousAt (data z).1
  have iso (z:ℂ) (v w:TangentSpace 𝓘(ℝ,ℂ) z):
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Z) z v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Z) z w)=h.inner z v w:=by
    have cx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ (coordinateToEuclidean ∘ Y):=coordinateToEuclidean.contDiff.contMDiff.comp sm
    have ch:=mfderiv_comp z (cx.mdifferentiableAt (by simp)) (loc.contMDiff.mdifferentiableAt (by simp))
    change inner ℝ (mfderiv _ _ ((coordinateToEuclidean ∘ Y) ∘ F) z v) (mfderiv _ _ ((coordinateToEuclidean ∘ Y) ∘ F) z w)=_
    rw [ch,localPullMetric_inner]
    exact metric _ _ _
  have bound:=stable_immersed_universal_curvature_estimate h smooth iso pos minimal
    (minimal_nonpos_curv_sectional h smooth iso pos minimal) (stable F loc f0) 0
    (R/4) (by positivity) (balls _ (by positivity) (by linarith))
  have scale:surfaceCurvatureScale Z 0=surfaceCurvatureScale Y q:=by
    change chartCurvatureScale Z 0=_
    rw [←f0]
    exact continuous_minimal_parameter_curvature_scale reg minY isOpen_univ (mem_univ _) loc.contMDiff.continuous.continuousAt (fun w _=>data w)
  rw [scale] at bound
  linarith

end TwoAxisHelicoid.Paper
