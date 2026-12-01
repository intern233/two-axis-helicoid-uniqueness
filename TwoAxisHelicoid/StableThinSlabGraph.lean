import TwoAxisHelicoid.StableInteriorCurvature
import TwoAxisHelicoid.FiniteImmersedSlabGraph
import TwoAxisHelicoid.SurfaceGraphDilation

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

/-- A stable minimal immersion in a sufficiently thin slab contains an
actual smooth spatial graph over a definite disk, with physical slope
bound two. The curvature estimate and all coordinate domains are
constructed from compactness of the intrinsic ball and Jacobi stability. -/
theorem stable_immersed_thin_slab_graph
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
      ∀ u∈ball (0:normalReferencePlane V) (R/(131072*universalStableCurvatureConstant)),
        riemannianEDistOf g p (f u)≤ENNReal.ofReal R ∧
        (normalReferencePlane V).orthogonalProjectionOnto
          (coordinateToEuclidean (Y (f u)-Y p))=u ∧
        ContMDiffAt 𝓘(ℝ,normalReferencePlane V) 𝓘(ℝ,ℂ) ∞ f u ∧
        ContDiffAt ℝ ∞ ((coordinateToEuclidean ∘ Y) ∘ f) u ∧
        ∀ v,‖fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ f) u v‖≤2*‖v‖ := by
  let C := universalStableCurvatureConstant
  have largeC : 1≤C := universalStableCurvatureConstant_ge_one
  let a := C/R
  have positiveA : 0<a := div_pos (by linarith) positiveR
  have scaledRadius : a*R=C := div_mul_cancel₀ C positiveR.ne'
  let Z : M → Fin 3 → ℝ := fun x => a • (Y x-Y p)
  let g' := scaleMetric (a^2) (sq_pos_of_pos positiveA) g
  have compactScaled : IsCompact {x | riemannianEDistOf g' p x≤ENNReal.ofReal (3*(1/32))} :=
    compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g' p (by norm_num))
      (scaled_intrinsic_surface_ball_subset g p positiveA (by nlinarith [scaledRadius]))
  have domain (z : ℂ) (hz : z∈ball (0:ℂ) (3*(1/32))) :
      normalFrame g' p z∈expDomain g' p :=
    framed_exp_domain_of_compact_distance_ball g' p compactScaled hz
  have inside (z : ℂ) (hz : z∈ball (0:ℂ) (1/32)) :
      riemannianEDistOf g p (framedExpMap g' p z)≤ENNReal.ofReal R := by
    have distance := finite_exponential_distance_le_norm g' p domain
      (ball_subset_ball (by norm_num : (1:ℝ)/32≤3*(1/32)) hz)
    have small := distance.trans (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hz).le)
    exact scaled_intrinsic_surface_ball_subset g p positiveA
      (by linarith [scaledRadius] : (1:ℝ)/32≤a*R) small
  have smoothZ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Z := by
    have affine : ContDiff ℝ ∞ (fun w : Fin 3 → ℝ => a • (w-Y p)) :=
      (contDiff_id.sub contDiff_const).const_smul a
    exact affine.contMDiff.comp smooth
  have curvature (z : ℂ) (hz : z∈ball (0:ℂ) (1/32)) :
      surfaceCurvatureScale Z (framedExpMap g' p z)≤2 := by
    rw [positive_surface_dilation_curvature regular minimal positiveA]
    apply (div_le_iff₀ positiveA).mpr
    have bound := stable_immersed_inner_ball_curvature g smooth isometric regular minimal
      nonpositive stable p positiveR compact (inside z hz)
    simpa only [a,C,mul_div_assoc] using bound
  have slabZ (z : ℂ) (hz : z∈ball (0:ℂ) (1/32)) :
      |inner ℝ V (coordinateToEuclidean (Z (framedExpMap g' p z)-Z p))|≤a*h := by
    simp only [Z,sub_self,smul_zero,sub_zero,map_smul,real_inner_smul_right,
      abs_mul,abs_of_pos positiveA]
    exact mul_le_mul_of_nonneg_left (slab _ (inside z hz)) positiveA.le
  have thinZ : a*h≤1/393216 := by
    have small := (le_div_iff₀ (by linarith : 0<393216*universalStableCurvatureConstant)).mp thin
    dsimp only [a]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ positiveR).mpr
    dsimp only [C] at *
    nlinarith
  obtain ⟨f,center,graph⟩ := finite_immersed_thin_slab_graph g' smoothZ
    (positive_surface_dilation_metric g smooth isometric positiveA (Y p))
    (fun q => regular_chart_positive_dilation (regular q) positiveA (Y p))
    (fun q => coordinate_minimal_dilation_translation positiveA.ne' (Y p) (minimal q))
    p domain (surface_nonpositive_curvature_scale g (sq_pos_of_pos positiveA) nonpositive)
    curvature unit (mul_pos positiveA positiveH) slabZ thinZ
  refine ⟨fun u => f (a • u),by simpa only [smul_zero] using center,?_⟩
  intro u hu
  have radius : a*(R/(131072*C))=1/131072 := by
    dsimp only [a]
    field_simp
  have target : a • u∈ball (0:normalReferencePlane V) (1/131072) := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos positiveA]
    have small := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) positiveA
    rwa [radius] at small
  obtain ⟨distance,right,smoothSection,smoothGraph,bound⟩ := graph _ target
  have distanceOriginal : riemannianEDistOf g p (f (a • u))≤ENNReal.ofReal R :=
    scaled_intrinsic_surface_ball_subset g p positiveA (by linarith [scaledRadius]) distance
  have actualRight : (normalReferencePlane V).orthogonalProjectionOnto
      (coordinateToEuclidean (a • (Y (f (a • u))-Y p)))=a • u := by
    simpa only [Z,sub_self,smul_zero,sub_zero] using right
  have actual := positive_dilation_plane_section_at p positiveA u actualRight
    smoothSection smoothGraph bound
  exact ⟨distanceOriginal,actual⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.stable_immersed_thin_slab_graph
