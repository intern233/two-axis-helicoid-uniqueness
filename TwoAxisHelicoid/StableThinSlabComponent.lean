import TwoAxisHelicoid.StableThinSlabGraph
import TwoAxisHelicoid.SmoothImmersedGraphComponent

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- In a stable thin slab, a definite connected source component is
contained in an actually embedded smooth projection graph. No ambient
embeddedness assumption is needed for the original immersion. -/
theorem stable_thin_slab_component_graph
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) f)
    (p : M) {R : ℝ} (positiveR : 0<R)
    (compact : IsCompact {x | riemannianEDistOf g p x≤ENNReal.ofReal (2*R)})
    {V : SurfaceEuclideanSpace} (unit : ‖V‖=1) {h : ℝ} (positiveH : 0<h)
    (slab : ∀ q,riemannianEDistOf g p q≤ENNReal.ofReal R →
      |inner ℝ V (coordinateToEuclidean (Y q-Y p))|≤h)
    (thin : h≤R/(393216*universalStableCurvatureConstant)) :
    ∃ f : normalReferencePlane V → M,f 0=p ∧
      IsEmbedding (fun u : ball (0:normalReferencePlane V) (R/(131072*universalStableCurvatureConstant)) =>
        coordinateToEuclidean (Y (f u))) ∧
      connectedComponentIn {q | dist (coordinateToEuclidean (Y q))
        (coordinateToEuclidean (Y p))<R/(524288*universalStableCurvatureConstant)} p ⊆
          f '' ball (0:normalReferencePlane V) (R/(262144*universalStableCurvatureConstant)) := by
  obtain ⟨f,center,graph⟩ := stable_immersed_thin_slab_graph g smooth isometric regular minimal
    nonpositive stable p positiveR compact unit positiveH slab thin
  have large := universalStableCurvatureConstant_ge_one
  have positiveC : 0<universalStableCurvatureConstant := by linarith
  have rpos : 0<R/(524288*universalStableCurvatureConstant) := by positivity
  have room : 2*(R/(524288*universalStableCurvatureConstant))<R/(131072*universalStableCurvatureConstant) := by
    calc
      2*(R/(524288*universalStableCurvatureConstant))<4*(R/(524288*universalStableCurvatureConstant)) := by linarith
      _ = R/(131072*universalStableCurvatureConstant) := by ring
  obtain ⟨embedding,component⟩ := smooth_immersed_graph_component smooth unit rpos room center
    (fun u hu => (graph u hu).2.2.1) (fun u hu => (graph u hu).2.1)
  refine ⟨f,center,embedding,?_⟩
  have radius : (R/(131072*universalStableCurvatureConstant))/2=
      R/(262144*universalStableCurvatureConstant) := by ring
  rwa [radius] at component

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.stable_thin_slab_component_graph
