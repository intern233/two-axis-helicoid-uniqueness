import TwoAxisHelicoid.StableUniversalIntrinsicRadius
import TwoAxisHelicoid.SurfacePositiveDilation
import TwoAxisHelicoid.IntrinsicSurfaceMetric

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- A pointwise curvature estimate on an actual stable immersed minimal
surface. Its scale is the actual intrinsic distance. Gauss coordinates,
finite exponential domains, and curvature normalization are constructed
in the proof, rather than supplied as premises.

This is a theorem about a stable comparison surface; it does not assert
that an original genus-one helicoid is stable. -/
theorem stable_immersed_universal_curvature_estimate :
    ∀
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (_ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (_ : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (_ : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (_ : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (_ : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (_ : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) f)
    (q : M) (R : ℝ),0<R →
      IsCompact {x | riemannianEDistOf g q x≤ENNReal.ofReal (2*R)} →
      R*surfaceCurvatureScale Y q≤universalStableCurvatureConstant := by
  have obstruction := stable_immersed_universal_intrinsic_radius (M := M)
  let C := universalStableCurvatureConstant
  have largeC : 1≤C := universalStableCurvatureConstant_ge_one
  have positiveC : 0<C := lt_of_lt_of_le zero_lt_one largeC
  intro g Y smooth isometric regular minimal
    nonpositive stable q R positiveR compact
  by_contra no
  have excessive : C<R*surfaceCurvatureScale Y q := lt_of_not_ge no
  have positiveCurvature : 0<surfaceCurvatureScale Y q :=
    (mul_pos_iff_of_pos_left positiveR).mp (positiveC.trans excessive)
  obtain ⟨p,r,positiveRadius,_,inside,lower,positiveA,upper⟩ :=
    intrinsic_surface_point_selection g positiveR compact
      (surfaceCurvatureScale_continuous regular minimal) positiveCurvature
  let a := surfaceCurvatureScale Y p
  let Z : M → Fin 3 → ℝ := fun x => a • (Y x-Y p)
  let h := scaleMetric (a^2) (sq_pos_of_pos positiveA) g
  have scaledRadius : C≤a*r := by dsimp only [a]; nlinarith [lower]
  have scaledSubset : {x | riemannianEDistOf h p x≤ENNReal.ofReal C} ⊆
      {x | riemannianEDistOf g p x≤ENNReal.ofReal r} :=
    scaled_intrinsic_surface_ball_subset g p positiveA scaledRadius
  have scaledCompact : IsCompact {x | riemannianEDistOf h p x≤ENNReal.ofReal C} :=
    compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed h p positiveC.le)
      (scaledSubset.trans inside)
  have smoothZ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Z := by
    have affine : ContDiff ℝ ∞ (fun v : Fin 3 → ℝ => a • (v-Y p)) :=
      (contDiff_id.sub contDiff_const).const_smul a
    exact affine.contMDiff.comp smooth
  have regularZ : ∀ x,RegularImmersionChart Z (chartAt ℂ x) :=
    fun x => regular_chart_positive_dilation (regular x) positiveA (Y p)
  have minimalZ : ∀ x,coordinateMeanCurvature (Z ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x)=0 :=
    fun x => coordinate_minimal_dilation_translation positiveA.ne' (Y p) (minimal x)
  have one : surfaceCurvatureScale Z p=1 := by
    rw [positive_surface_dilation_curvature regular minimal positiveA]
    exact div_self positiveA.ne'
  have curvature : ∀ x,riemannianEDistOf h p x≤ENNReal.ofReal (1/32) →
      surfaceCurvatureScale Z x≤2 := by
    intro x hx
    have smallRadius : (1:ℝ)/32≤a*r := (by linarith : (1:ℝ)/32≤C).trans scaledRadius
    have member := scaled_intrinsic_surface_ball_subset g p positiveA smallRadius hx
    rw [positive_surface_dilation_curvature regular minimal positiveA]
    apply (div_le_iff₀ positiveA).mpr
    exact upper x member
  exact obstruction h smoothZ (positive_surface_dilation_metric g smooth isometric positiveA (Y p))
    regularZ minimalZ p one
    (surface_nonpositive_curvature_scale g (sq_pos_of_pos positiveA) nonpositive)
    (fun f hf hc => surface_gaussian_stability_scale g (sq_pos_of_pos positiveA) stable hf hc)
    curvature scaledCompact

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.stable_immersed_universal_curvature_estimate
