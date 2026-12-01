import TwoAxisHelicoid.WeightedStableMass
import TwoAxisHelicoid.StableUniversalCurvatureEstimate

/-!
Pointwise curvature estimate for weighted-stable immersed minimal
surfaces (Colding--Minicozzi `δ`-stability with `δ = 1 - c ≤ 1/2`).

The Jacobi stability inequality is assumed only for the weighted
potential `-2 c K`, `c ≥ 1/2`, on the actual induced metric. The same
universal constant works for every such weight; the unweighted case
`c = 1` is the earlier stable estimate. Gauss coordinates, finite
exponential domains, normalization and the capacity argument are all
constructed in the proof. Nothing here asserts that any original
helicoid candidate is weighted-stable.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid

section Scaling
open Set Function Bundle Manifold Complex
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Weighted Gaussian Jacobi stability is preserved by a positive metric
dilation. -/
theorem surface_weighted_gaussian_stability_scale
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {a : ℝ} (positive : 0<a) (c : ℝ)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun p => -2*c*surfaceGaussianCurvature g p) f)
    {f : M → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f) (compact : HasCompactSupport f) :
    0 ≤ intrinsicJacobiEnergy (scaleMetric a positive g)
      (fun p => -2*c*surfaceGaussianCurvature (scaleMetric a positive g) p) f := by
  have potential : (fun p => -2*c*surfaceGaussianCurvature (scaleMetric a positive g) p)=
      (fun p => a⁻¹*(-2*c*surfaceGaussianCurvature g p)) := by
    funext p
    rw [surface_gaussian_curvature_scale]
    ring
  rw [potential,surface_intrinsicJacobiEnergy_scale]
  exact stable f smooth compact

end Scaling

section NormalizedMass
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- Weighted form of `stable_immersed_normalized_exponential_mass`. -/
theorem weighted_stable_immersed_normalized_exponential_mass
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) (one : surfaceCurvatureScale Y p=1)
    {n : ℕ} (positiveN : 0<n)
    (domain : ∀ z∈ball (0:ℂ) (3*(3*(8*(4:ℝ)^n))),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (curvature : ∀ z∈ball (0:ℂ) (1/32),surfaceCurvatureScale Y (framedExpMap g p z)≤2)
    {c : ℝ} (half : 1/2≤c)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*c*surfaceGaussianCurvature g x) f)
    {D ρ : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D)
    (positiveρ : 0<ρ) (small : ρ < min ((1/4096)/4) ((1/4096)^2/(128*6))) :
    Real.pi*ρ^2/(8*(1+(6:ℝ)^2)^2)≤2592*Real.pi*D^2/(n:ℝ) := by
  let b := hadamardMetricCoefficients g p
  have power : (1:ℝ)≤(4:ℝ)^n := one_le_pow₀ (by norm_num)
  have smallDomain (z : ℂ) (hz : z∈ball (0:ℂ) 3) : normalFrame g p z∈expDomain g p :=
    domain z (ball_subset_ball (by linarith : 3≤3*(3*(8*(4:ℝ)^n))) hz)
  have data := finite_exponential_metric_data g p isOpen_ball smallDomain nonpositive
  obtain ⟨h,coefficients⟩ := exists_planar_metric_of_coefficients (radialMetricExtension b 1)
    (radialMetricExtension_smooth (by norm_num) (by simpa only [mul_one] using data.1))
    (radialMetricExtension_symmetric (by norm_num) (by simpa only [mul_one] using data.2.1))
    (radialMetricExtension_positive (by norm_num) (by simpa only [mul_one] using data.2.2.1))
  have same (z : ℂ) (hz : z∈ball (0:ℂ) 1) : planarMetricCoefficients h z=b z := by
    ext v w
    exact (coefficients z v w).trans (congrArg (fun B => B v w)
      (radialMetricExtension_eq_on_inner b (by norm_num) (mem_ball_zero_iff.mp hz).le))
  obtain ⟨Φ,G,center,source,analytic,representation,normalization⟩ :=
    finite_normalized_immersed_gauss_chart g smooth isometric regular minimal p one
      (fun z hz => smallDomain z (ball_subset_ball (by norm_num : 3*((1:ℝ)/32)≤3) hz))
      nonpositive curvature
  let X := (Y ∘ framedExpMap g p) ∘ (Φ : ℂ → ℂ)
  have localMetric (z : ℂ) (hz : z∈ball (0:ℂ) (1/4096)) (v w : ℂ) :
      pullbackMetricCoefficients h Φ z v w=
        inner ℝ (coordinateToEuclidean (fderiv ℝ X z v)) (coordinateToEuclidean (fderiv ℝ X z w)) := by
    have hs : z∈Φ.source := by rwa [source]
    have image := (representation z hz).1
    exact finite_exponential_chart_metric g smooth isometric p h
      ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hs)).contDiffAt.differentiableAt
        (by simp))
      (smallDomain _ (ball_subset_ball (by norm_num : (1:ℝ)/64≤3) image))
      (same _ (ball_subset_ball (by norm_num : (1:ℝ)/64≤1) image)) v w
  have lower := actual_local_gauss_surface_mass_lower h Φ
    (by norm_num : (0:ℝ)<1/4096) (by norm_num : (0:ℝ)<6) positiveρ small
    (by rw [source]) analytic (fun z hz => (representation z hz).2.1)
    (fun z hz => (representation z hz).2.2) localMetric normalization
  have inside : closedBall (0:ℂ) ρ⊆ball (0:ℂ) (1/4096) :=
    closedBall_subset_ball ((small.trans_le (min_le_left _ _)).trans (by norm_num))
  have compact : IsCompact (Φ '' closedBall (0:ℂ) ρ) :=
    (isCompact_closedBall (0:ℂ) ρ).image_of_continuousOn (Φ.contMDiffOn_toFun.continuousOn.mono
      (by rw [source]; exact inside))
  have central : Φ '' closedBall (0:ℂ) ρ⊆closedBall (0:ℂ) (1/4) := by
    rintro z ⟨w,hw,rfl⟩
    exact ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/64≤1/4)
      ((representation w (inside hw)).1))
  exact lower.trans (finite_exponential_metric_patch_weighted_mass g p positiveN domain
    nonpositive half stable nonnegativeD bound h same compact.isClosed.measurableSet central)

end NormalizedMass

/-- The weighted capacity index: three times the stable one. The extra
factor absorbs the weight `c ≥ 1/2` and the weighted area constant. -/
def universalWeightedStableRadiusIndex : ℕ := 3*universalStableRadiusIndex

theorem universalWeightedStableRadiusIndex_spec :
    0<universalWeightedStableRadiusIndex ∧ ∃ D : ℝ,0≤D ∧
      (∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D) ∧
      2592*Real.pi*D^2/(universalWeightedStableRadiusIndex:ℝ)<
        Real.pi*universalStableGaussRadius^2/(8*(1+(6:ℝ)^2)^2) := by
  obtain ⟨positiveN,D,nonnegativeD,bound,less⟩ := universalStableRadiusIndex_spec
  refine ⟨by unfold universalWeightedStableRadiusIndex; omega,D,nonnegativeD,bound,?_⟩
  apply lt_of_le_of_lt _ less
  have positiveCast : (0:ℝ)<(universalStableRadiusIndex:ℝ) := by exact_mod_cast positiveN
  have cast : ((universalWeightedStableRadiusIndex:ℕ):ℝ)=3*(universalStableRadiusIndex:ℝ) := by
    unfold universalWeightedStableRadiusIndex
    push_cast
    ring
  rw [cast,div_le_div_iff₀ (mul_pos (by norm_num) positiveCast) positiveCast]
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg D)) positiveCast.le]

/-- One common curvature constant for every weight `c ≥ 1/2`. -/
def universalWeightedStableCurvatureConstant : ℝ :=
  3*(3*(8*(4:ℝ)^universalWeightedStableRadiusIndex))

theorem universalWeightedStableCurvatureConstant_ge_one :
    1≤universalWeightedStableCurvatureConstant := by
  have power : (1:ℝ)≤(4:ℝ)^universalWeightedStableRadiusIndex := one_le_pow₀ (by norm_num)
  dsimp [universalWeightedStableCurvatureConstant]
  linarith

section UniversalRadius
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- Weighted form of `stable_immersed_universal_exponential_radius`. -/
theorem weighted_stable_immersed_universal_exponential_radius :
    ∀
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (_ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (_ : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (_ : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (_ : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) (_ : surfaceCurvatureScale Y p=1)
    (_ : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (c : ℝ) (_ : 1/2≤c)
    (_ : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*c*surfaceGaussianCurvature g x) f)
    , (∀ z∈ball (0:ℂ) (1/32),surfaceCurvatureScale Y (framedExpMap g p z)≤2) →
      ¬ (∀ z∈ball (0:ℂ) universalWeightedStableCurvatureConstant,
        normalFrame g p z∈expDomain g p) := by
  obtain ⟨positiveN,D,nonnegativeD,bound,less⟩ := universalWeightedStableRadiusIndex_spec
  intro g Y smooth isometric regular minimal p one nonpositive c half stable curvature domain
  have upper := weighted_stable_immersed_normalized_exponential_mass g smooth isometric regular
    minimal p one positiveN domain nonpositive curvature half stable nonnegativeD bound
    universalStableGaussRadius_pos universalStableGaussRadius_small
  exact (not_lt_of_ge upper) less

/-- Weighted form of `stable_immersed_universal_intrinsic_radius`, stated
in the actual intrinsic distance. -/
theorem weighted_stable_immersed_universal_intrinsic_radius :
    ∀
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (_ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (_ : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (_ : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (_ : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) (_ : surfaceCurvatureScale Y p=1)
    (_ : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (c : ℝ) (_ : 1/2≤c)
    (_ : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*c*surfaceGaussianCurvature g x) f)
    , (∀ q,riemannianEDistOf g p q≤ENNReal.ofReal (1/32) → surfaceCurvatureScale Y q≤2) →
      ¬ IsCompact {q | riemannianEDistOf g p q≤
        ENNReal.ofReal universalWeightedStableCurvatureConstant} := by
  have obstruction := weighted_stable_immersed_universal_exponential_radius (M := M)
  intro g Y smooth isometric regular minimal p one
    nonpositive c half stable curvature compact
  have domain (z : ℂ) (hz : z∈ball (0:ℂ) universalWeightedStableCurvatureConstant) :=
    framed_exp_domain_of_compact_distance_ball g p compact hz
  apply obstruction g smooth isometric regular minimal p one
    nonpositive c half stable ?_ domain
  intro z hz
  apply curvature
  have large := universalWeightedStableCurvatureConstant_ge_one
  have inside : z∈ball (0:ℂ) universalWeightedStableCurvatureConstant :=
    ball_subset_ball (by linarith : (1:ℝ)/32≤universalWeightedStableCurvatureConstant) hz
  exact (finite_exponential_distance_le_norm g p domain inside).trans
    (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hz).le)

end UniversalRadius

section Estimate
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- Pointwise curvature estimate on an actual weighted-stable immersed
minimal surface, for every weight `c ≥ 1/2` (Colding--Minicozzi
`δ`-stability with `δ ≤ 1/2`). The scale is the actual intrinsic
distance; the constant is universal. -/
theorem weighted_stable_immersed_universal_curvature_estimate :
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
    (c : ℝ) (_ : 1/2≤c)
    (_ : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*c*surfaceGaussianCurvature g x) f)
    (q : M) (R : ℝ),0<R →
      IsCompact {x | riemannianEDistOf g q x≤ENNReal.ofReal (2*R)} →
      R*surfaceCurvatureScale Y q≤universalWeightedStableCurvatureConstant := by
  have obstruction := weighted_stable_immersed_universal_intrinsic_radius (M := M)
  let C := universalWeightedStableCurvatureConstant
  have largeC : 1≤C := universalWeightedStableCurvatureConstant_ge_one
  have positiveC : 0<C := lt_of_lt_of_le zero_lt_one largeC
  intro g Y smooth isometric regular minimal
    nonpositive c half stable q R positiveR compact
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
    (surface_nonpositive_curvature_scale g (sq_pos_of_pos positiveA) nonpositive) c half
    (fun f hf hc => surface_weighted_gaussian_stability_scale g (sq_pos_of_pos positiveA) c
      stable hf hc)
    curvature scaledCompact

end Estimate

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.surface_weighted_gaussian_stability_scale
#print axioms TwoAxisHelicoid.weighted_stable_immersed_normalized_exponential_mass
#print axioms TwoAxisHelicoid.weighted_stable_immersed_universal_exponential_radius
#print axioms TwoAxisHelicoid.weighted_stable_immersed_universal_intrinsic_radius
#print axioms TwoAxisHelicoid.weighted_stable_immersed_universal_curvature_estimate
