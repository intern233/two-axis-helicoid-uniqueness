import TwoAxisHelicoid.PaperOpenHarmonicImmersionCharts
import TwoAxisHelicoid.PaperFilledLeafMinimalParameter
import TwoAxisHelicoid.PaperCoverGaussian
import TwoAxisHelicoid.MinimalNonpositiveCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Manifold Bundle Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem physical_minimal_regular_data_of_harmonic_charts
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] (Y:M→Fin 3→ℝ)
    (h:∀ p:M,HarmonicImmersionChart Y (chartAt ℂ p)) :
    (∀ p,RegularImmersionChart Y (chartAt ℂ p)) ∧
    ∀ p,coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0 := by
  constructor
  · intro p z hz
    have data:=h p z hz
    exact ⟨(analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt (data.1 j))).contDiffAt,data.2.2⟩
  · intro p
    let e:=chartAt ℂ p
    have hit:e p∈e.target:=e.map_source (mem_chart_source ℂ p)
    have hh:HarmonicAt (Y ∘ e.symm) (e p):=
      (harmonicAt_comp_CLE_iff surfaceCartesianEquiv.symm).mp (physical_geometry_of_harmonic_immersion_chart e (h p) hit).1
    have met:=(conformalCoordinateDerivatives_iff_dot (hh.1.differentiableAt (by norm_num))).mp ((h p) _ hit).2.1
    exact conformal_harmonic_coordinate_mean_curvature_zero hh rfl met.1.symm met.2

/-- Restriction to an open part of a harmonic immersed surface preserves
its physical first fundamental form and pointwise extrinsic curvature scale. -/
theorem open_part_preserves_physical_minimal_geometry
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SecondCountableTopology M] (Y:M→Fin 3→ℝ)
    (sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y) (h:∀ p,HarmonicImmersionChart Y (chartAt ℂ p))
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (physical:∀ p v w,
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (V:TopologicalSpace.Opens M) :
    let i:V→M:=Subtype.val
    let loc:=isLocalDiffeomorph_subtype_val (I:=𝓘(ℝ,ℂ)) V
    let k:=localPullMetric g i loc
    let W:=Y ∘ i
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ W ∧
    (∀ p v w,inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ W) p v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ W) p w)=k.inner p v w) ∧
    (∀ p,RegularImmersionChart W (chartAt ℂ p)) ∧
    (∀ p,coordinateMeanCurvature (W ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0) ∧
    ∀ p,surfaceCurvatureScale W p=surfaceCurvatureScale Y (i p) := by
  intro i loc k W
  let _:LocallyCompactSpace M:=ChartedSpace.locallyCompactSpace ℂ _
  let _:SigmaCompactSpace M:=sigmaCompactSpace_of_locallyCompact_secondCountable
  let _:LocallyCompactSpace V:=V.isOpen.locallyCompactSpace
  let _:SigmaCompactSpace V:=sigmaCompactSpace_of_locallyCompact_secondCountable
  have sw:=sm.comp loc.contMDiff
  have sx:=coordinateToEuclidean.contDiff.contMDiff.comp sm
  have met(p:V)(v w:TangentSpace 𝓘(ℝ,ℂ) p):
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ W) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ W) p w)=k.inner p v w:=by
    change inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ((coordinateToEuclidean ∘ Y) ∘ i) p v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ((coordinateToEuclidean ∘ Y) ∘ i) p w)=_
    rw [mfderiv_comp p ((sx _).mdifferentiableAt (by simp)) ((loc.contMDiff _).mdifferentiableAt (by simp)),localPullMetric_inner]
    exact physical _ _ _
  obtain ⟨reg,mn⟩:=physical_minimal_regular_data_of_harmonic_charts Y h
  obtain ⟨rg,mi⟩:=physical_minimal_regular_data_of_harmonic_charts W (actual_harmonic_immersion_charts_on_open_part Y h V)
  refine ⟨sw,met,rg,mi,fun p=>?_⟩
  apply (sq_eq_sq₀ (surfaceCurvatureScale_nonnegative _ _) (surfaceCurvatureScale_nonnegative _ _)).mp
  rw [minimal_nonpos_curv_scale_sq k sw met rg mi,minimal_nonpos_curv_scale_sq g sm physical reg mn,local_pullback_gaussian_curvature]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_minimal_regular_data_of_harmonic_charts
#print axioms TwoAxisHelicoid.Paper.open_part_preserves_physical_minimal_geometry
