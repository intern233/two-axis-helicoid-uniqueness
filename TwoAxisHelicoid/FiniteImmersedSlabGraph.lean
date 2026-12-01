import TwoAxisHelicoid.FiniteImmersedLocalChart
import TwoAxisHelicoid.LocalParameterTangentRange
import TwoAxisHelicoid.FiniteGaussSlabGraph
import TwoAxisHelicoid.FiniteExponentialDistance

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Bundle Manifold Filter Metric Topology
open scoped ContDiff Manifold Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- A thin curvature-controlled actual immersion contains a smooth
section over a definite physical reference-plane disk. Both the source
section and its spatial graph are constructed; no global embedding or
exponential injectivity is assumed. -/
theorem finite_immersed_thin_slab_graph
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M)
    (domain : ∀ z∈ball (0:ℂ) (3*(1/32)),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (curvature : ∀ z∈ball (0:ℂ) (1/32),surfaceCurvatureScale Y (framedExpMap g p z)≤2)
    {V : SurfaceEuclideanSpace} (unit : ‖V‖=1) {h : ℝ} (positiveH : 0<h)
    (slab : ∀ z∈ball (0:ℂ) (1/32),
      |inner ℝ V (coordinateToEuclidean (Y (framedExpMap g p z)-Y p))|≤h)
    (thin : h≤1/393216) :
    ∃ f : normalReferencePlane V → M,f 0=p ∧
      ∀ u∈ball (0:normalReferencePlane V) (1/131072),
        riemannianEDistOf g p (f u)≤ENNReal.ofReal (1/64) ∧
        (normalReferencePlane V).orthogonalProjectionOnto
          (coordinateToEuclidean (Y (f u)-Y p))=u ∧
        ContMDiffAt 𝓘(ℝ,normalReferencePlane V) 𝓘(ℝ,ℂ) ∞ f u ∧
        ContDiffAt ℝ ∞ ((coordinateToEuclidean ∘ Y) ∘ f) u ∧
        ∀ v,‖fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ f) u v‖≤2*‖v‖ := by
  obtain ⟨Φ,G,center,source,analytic,representation⟩ :=
    finite_immersed_gauss_chart g smooth isometric regular minimal p domain nonpositive curvature
  let s := framedExpMap g p ∘ (Φ : ℂ → ℂ)
  let F := Y ∘ s
  have start : s 0=p := by
    simp only [s,Function.comp_apply,center,framedExpMap_apply,map_zero,expMap_zero]
  have centerF : F 0=Y p := by simp only [F,comp_apply,start]
  have derivative (z : ℂ) (hz : z∈ball (0:ℂ) (1/4096)) :
      HasFDerivAt F (nullRealDerivative (finiteGaussTriple (G z) 1)) z :=
    (representation z hz).2.2
  have thinF : h≤((1:ℝ)/4096)/96 := by norm_num; exact thin
  have slabF (z : ℂ) (hz : z∈ball (0:ℂ) (1/4096)) :
      |inner ℝ V (coordinateToEuclidean (F z-F 0))|≤h := by
    rw [centerF]
    exact slab (Φ z) (ball_subset_ball (by norm_num : (1:ℝ)/64≤1/32) ((representation z hz).1))
  obtain ⟨k,centerK,graph⟩ := finite_gauss_thin_slab_graph
    (by norm_num : (0:ℝ)<1/4096) positiveH analytic derivative unit slabF thinF
  let f := s ∘ k
  have centerActual : f 0=p := by simp only [f,comp_apply,centerK,start]
  refine ⟨f,centerActual,?_⟩
  intro u hu
  have target : u∈ball (0:normalReferencePlane V) (((1:ℝ)/4096)/32) := by
    convert hu using 1
    norm_num
  obtain ⟨inside,right,smoothK,smoothGraph,bound⟩ := graph u target
  have inChart : k u∈ball (0:ℂ) (1/4096) :=
    ball_subset_ball (by norm_num : ((1:ℝ)/4096)/4≤1/4096) inside
  have inSmall := (representation (k u) inChart).1
  have inDomain : Φ (k u)∈ball (0:ℂ) (3*(1/32)) :=
    ball_subset_ball (by norm_num : (1:ℝ)/64≤3*(1/32)) inSmall
  have sourceK : k u∈Φ.source := by rwa [source]
  have smoothPhi := (Φ.isLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ sourceK).contMDiffAt
  have smoothF : ContMDiffAt 𝓘(ℝ,normalReferencePlane V) 𝓘(ℝ,ℂ) ∞ f u :=
    (contMDiffAt_framedExpMap g p (domain _ inDomain)).comp (f := (Φ : ℂ → ℂ) ∘ k) u
      (smoothPhi.comp u smoothK.contMDiffAt)
  have distance := finite_exponential_distance_le_norm g p domain inDomain
  refine ⟨distance.trans (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp inSmall).le),?_,
    smoothF,smoothGraph,bound⟩
  rw [centerF] at right
  exact right

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_immersed_thin_slab_graph
