import TwoAxisHelicoid.StableInteriorCurvature
import TwoAxisHelicoid.FiniteImmersedHeightGradient
import TwoAxisHelicoid.SurfaceDilationDifferential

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

/-- A stable actual immersion in a halfspace has a uniform physical
tangent-height estimate on an intrinsic ball. No curvature bound, chart,
embedding, or chosen normal field is an input. -/
theorem stable_immersed_positive_height_gradient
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
    (V : SurfaceEuclideanSpace) (h : ℝ)
    (side : ∀ q,riemannianEDistOf g p q≤ENNReal.ofReal R →
      0 < inner ℝ V (coordinateToEuclidean (Y q-Y p))+h)
    (v : TangentSpace 𝓘(ℝ,ℂ) p) :
    |inner ℝ V (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)|≤
      (32768*universalStableCurvatureConstant*h/R)*
        @norm SurfaceEuclideanSpace inferInstance
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v) := by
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
  have sideZ (z : ℂ) (hz : z∈ball (0:ℂ) (1/32)) :
      0 < inner ℝ V (coordinateToEuclidean (Z (framedExpMap g' p z)-Z p))+a*h := by
    simp only [Z,sub_self,smul_zero,sub_zero,map_smul,real_inner_smul_right]
    have pos := mul_pos positiveA (side _ (inside z hz))
    nlinarith
  have bound := finite_immersed_positive_height_gradient g' smoothZ
    (positive_surface_dilation_metric g smooth isometric positiveA (Y p))
    (fun q => regular_chart_positive_dilation (regular q) positiveA (Y p))
    (fun q => coordinate_minimal_dilation_translation positiveA.ne' (Y p) (minimal q))
    p domain (surface_nonpositive_curvature_scale g (sq_pos_of_pos positiveA) nonpositive)
    curvature V (a*h) sideZ v
  let D : SurfaceEuclideanSpace :=
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v
  have derivative := positive_surface_dilation_differential smooth a (Y p) p v
  change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Z) p :
    ℂ →L[ℝ] SurfaceEuclideanSpace) (v:ℂ)=a • D at derivative
  change |inner ℝ V ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Z) p :
    ℂ →L[ℝ] SurfaceEuclideanSpace) (v:ℂ))|≤(32768*(a*h))*
      @norm SurfaceEuclideanSpace inferInstance
        ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Z) p :
          ℂ →L[ℝ] SurfaceEuclideanSpace) (v:ℂ)) at bound
  rw [derivative,real_inner_smul_right,abs_mul,abs_of_pos positiveA,norm_smul,
    Real.norm_eq_abs,abs_of_pos positiveA] at bound
  have compare : a*|inner ℝ V D|≤a*((32768*C*h/R)*‖D‖) := by
    convert bound using 1
    dsimp only [a]
    ring
  exact (mul_le_mul_iff_right₀ positiveA).mp compare

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.stable_immersed_positive_height_gradient
