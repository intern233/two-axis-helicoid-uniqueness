import TwoAxisHelicoid.TubeGaussTiltGraph
import TwoAxisHelicoid.FiniteImmersedSlabGraph

/-!
# A curvature-controlled immersion that is nearly flat at a point is a graph (R1′ S1, immersion level)

This is the immersion-level form of `finite_gauss_tilted_graph`, the analogue of
`finite_immersed_thin_slab_graph` with the slab hypothesis replaced by the tilt at
the centre. A minimal immersion with nonpositive intrinsic curvature has curvature
scale `≤ 2` on the framed exponential ball of radius `1/32`. If its tangent vectors
at `p` (in the exponential chart) make tilt factor `≤ κ` with the plane `V⊥`, then
it contains a smooth section over a disk of the `V`-plane. The section has speed
`≤ 2` and graph slope `≤ 2 K(κ, ρ)`.

No embedding and no slab are assumed, so the lemma applies to the regular locus of
an F6 disk. The Gauss chart is `finite_immersed_gauss_chart`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Bundle Manifold Filter Metric Topology
open scoped ContDiff Manifold Topology TwoAxisHelicoid.PlateauOperators RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- **Tilted graph in a curvature-controlled immersion** (R1′, S1). -/
theorem finite_immersed_tilted_graph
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
    {V : SurfaceEuclideanSpace} (unit : ‖V‖=1) {κ ρ : ℝ} (nonnegativeκ : 0 ≤ κ)
    (centerTilt : ∀ w : ℂ, |⟪coordinateToEuclidean (fderiv ℝ (Y ∘ framedExpMap g p) 0 w), V⟫| ≤
      κ * ‖coordinateToEuclidean (fderiv ℝ (Y ∘ framedExpMap g p) 0 w)‖)
    (positiveρ : 0 < ρ) (inside : ρ ≤ 1 / 4096)
    (tilt : κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ)) ≤ 1 / 2) :
    ∃ f : normalReferencePlane V → M, f 0 = p ∧
      ∀ u ∈ ball (0 : normalReferencePlane V) (ρ / 16),
        riemannianEDistOf g p (f u) ≤ ENNReal.ofReal (1 / 64) ∧
        (normalReferencePlane V).orthogonalProjectionOnto
          (coordinateToEuclidean (Y (f u) - Y p)) = u ∧
        ContMDiffAt 𝓘(ℝ,normalReferencePlane V) 𝓘(ℝ,ℂ) ∞ f u ∧
        ContDiffAt ℝ ∞ ((coordinateToEuclidean ∘ Y) ∘ f) u ∧
        (∀ v, ‖fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ f) u v‖ ≤ 2 * ‖v‖) ∧
        ∀ v, |⟪fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ f) u v, V⟫| ≤
          2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) * ‖v‖ := by
  obtain ⟨Φ,G,center,source,analytic,representation⟩ :=
    finite_immersed_gauss_chart g smooth isometric regular minimal p domain nonpositive curvature
  let s := framedExpMap g p ∘ (Φ : ℂ → ℂ)
  let F := Y ∘ s
  have start : s 0 = p := by
    simp only [s,Function.comp_apply,center,framedExpMap_apply,map_zero,expMap_zero]
  have centerF : F 0 = Y p := by simp only [F,comp_apply,start]
  have derivative (z : ℂ) (hz : z ∈ ball (0:ℂ) (1/4096)) :
      HasFDerivAt F (nullRealDerivative (finiteGaussTriple (G z) 1)) z :=
    (representation z hz).2.2
  have bound (z : ℂ) (hz : z ∈ ball (0:ℂ) (1/4096)) : ‖G z‖ ≤ 6 := (representation z hz).2.1
  have zero : (0:ℂ) ∈ ball (0:ℂ) (1/4096) := mem_ball_self (by norm_num)
  have chartTilt : ∀ v, |⟪coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (G 0) 1) v), V⟫| ≤
      κ * ‖coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (G 0) 1) v)‖ := by
    intro v
    have differentiableX : DifferentiableAt ℝ (Y ∘ framedExpMap g p) (Φ 0) := by
      rw [center]
      exact ((finite_exponential_immersed_coordinate_data g smooth isometric regular minimal p
        (by norm_num : (0:ℝ)<1/32) domain nonpositive
        (mem_ball_self (by norm_num) : (0:ℂ) ∈ ball (0:ℂ) (1/32))).1).differentiableAt (by simp)
    have sourceZero : (0:ℂ) ∈ Φ.source := by rw [source]; exact zero
    have differentiablePhi : DifferentiableAt ℝ (Φ : ℂ → ℂ) 0 :=
      (contMDiffAt_iff_contDiffAt.mp
        (Φ.isLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ sourceZero).contMDiffAt).differentiableAt (by simp)
    have chain : fderiv ℝ F 0 = (fderiv ℝ (Y ∘ framedExpMap g p) (Φ 0)).comp (fderiv ℝ Φ 0) :=
      fderiv_comp 0 differentiableX differentiablePhi
    have equal : nullRealDerivative (finiteGaussTriple (G 0) 1) = fderiv ℝ F 0 :=
      (derivative 0 zero).fderiv.symm
    rw [equal, chain, ContinuousLinearMap.comp_apply, center]
    exact centerTilt _
  obtain ⟨k,centerK,graph⟩ := finite_gauss_tilted_graph (by norm_num : (0:ℝ)<1/4096) analytic bound
    derivative unit nonnegativeκ chartTilt positiveρ inside tilt
  let f := s ∘ k
  have centerActual : f 0 = p := by simp only [f,comp_apply,centerK,start]
  refine ⟨f,centerActual,?_⟩
  intro u hu
  obtain ⟨insideK,right,smoothK,smoothGraph,speed,slope⟩ := graph u hu
  have inChart : k u ∈ ball (0:ℂ) (1/4096) :=
    ball_subset_ball (by linarith : ρ / 2 ≤ 1/4096) insideK
  have inSmall := (representation (k u) inChart).1
  have inDomain : Φ (k u) ∈ ball (0:ℂ) (3*(1/32)) :=
    ball_subset_ball (by norm_num : (1:ℝ)/64≤3*(1/32)) inSmall
  have sourceK : k u ∈ Φ.source := by rwa [source]
  have smoothPhi := (Φ.isLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ sourceK).contMDiffAt
  have smoothF : ContMDiffAt 𝓘(ℝ,normalReferencePlane V) 𝓘(ℝ,ℂ) ∞ f u :=
    (contMDiffAt_framedExpMap g p (domain _ inDomain)).comp (f := (Φ : ℂ → ℂ) ∘ k) u
      (smoothPhi.comp u smoothK.contMDiffAt)
  have distance := finite_exponential_distance_le_norm g p domain inDomain
  refine ⟨distance.trans (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp inSmall).le),?_,
    smoothF,smoothGraph,speed,slope⟩
  rw [centerF] at right
  exact right

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_immersed_tilted_graph
