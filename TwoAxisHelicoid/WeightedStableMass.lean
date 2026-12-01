import TwoAxisHelicoid.WeightedStabilityArea
import TwoAxisHelicoid.LocalJacobiMass
import TwoAxisHelicoid.FiniteExponentialMetricMass

/-!
Curvature-mass bounds for weighted-stable surfaces.

Jacobi stability is assumed only for the weighted potential `c * (-2K)`
with `c ≥ 1/2` (Colding--Minicozzi `δ`-stability, `δ = 1 - c`), while
the radial Jacobi identity of the exponential metric keeps the actual
Gaussian curvature. The capacity argument of the stable case then bounds
the unweighted curvature mass near the center by `2592 π D² / n`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid

section Planar
open Complex Set Filter Metric MeasureTheory
open scoped Topology ContDiff TwoAxisHelicoid.PlateauOperators

/-- Weighted form of `finite_radius_jacobi_potential_mass_bound`. -/
theorem finite_radius_weighted_jacobi_potential_mass_bound
    {n : ℕ} (positiveN : 0<n)
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V) (nonnegative : ∀ z,0≤V z)
    {c : ℝ} (half : 1/2≤c)
    (jacobi : ∀ z : ℂ,0<z.re → z.re≤4*(4:ℝ)^n →
      V (polarCartesian z)*signedPolarDensity b z=
        2*radialPartial (radialPartial (signedPolarDensity b)) z)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f⊆ball (0:ℂ) (4*(4:ℝ)^n) → 0≤planarMetricJacobiEnergy b (fun z => c*V z) f)
    {D : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D) :
    (∫ z : ℂ,V z*metricCartesianAreaDensity b z*(smoothRadialBump (1/4) z)^2)≤
      2592*Real.pi*D^2/(n:ℝ) := by
  have growth (i : Fin n) :
      (∫ z in ball (0:ℂ) (3*(4:ℝ)^i.1),metricCartesianAreaDensity b z)≤
        (4*Real.pi)*(3*(4:ℝ)^i.1)^2 := by
    have power := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) (Nat.succ_le_of_lt i.2)
    rw [pow_succ] at power
    have margin : 2*(3*(4:ℝ)^i.1)<4*(4:ℝ)^n := by
      nlinarith [pow_pos (by norm_num : (0:ℝ)<4) i.1]
    exact planar_local_weighted_stability_disk_area_bound smoothB symmetric positive gauss origin
      continuousV half (by positivity) margin
      (fun z hz hr => jacobi z hz (hr.trans margin.le)) stable
  have positiveC : 0<c := by linarith
  have weightedMass :
      (∫ z : ℂ,(c*V z)*metricCartesianAreaDensity b z*(smoothRadialBump (1/4) z)^2)≤
        324*(4*Real.pi)*D^2/(n:ℝ) :=
    local_stable_metric_potential_mass_bound smoothB.continuous symmetric positive gauss
      nonnegativeD bound positiveN growth (continuous_const.mul continuousV)
      (fun z => mul_nonneg positiveC.le (nonnegative z))
      (fun f hf hc hs => stable f hf hc (hs.trans (closedBall_subset_ball (by
        nlinarith [pow_pos (by norm_num : (0:ℝ)<4) n]))))
  have factor : (∫ z : ℂ,(c*V z)*metricCartesianAreaDensity b z*(smoothRadialBump (1/4) z)^2)=
      c*∫ z : ℂ,V z*metricCartesianAreaDensity b z*(smoothRadialBump (1/4) z)^2 := by
    rw [← integral_const_mul]
    congr 1
    funext z
    ring
  rw [factor] at weightedMass
  have nonnegativeMass :
      0≤∫ z : ℂ,V z*metricCartesianAreaDensity b z*(smoothRadialBump (1/4) z)^2 :=
    integral_nonneg (fun z => mul_nonneg (mul_nonneg (nonnegative z) (Real.sqrt_nonneg _))
      (sq_nonneg _))
  have halfMass := mul_le_mul_of_nonneg_right half nonnegativeMass
  have value : 2592*Real.pi*D^2/(n:ℝ)=2*(324*(4*Real.pi)*D^2/(n:ℝ)) := by ring
  rw [value]
  linarith

/-- Weighted form of `local_jacobi_potential_mass_bound`: only the finite
disk is used. -/
theorem local_weighted_jacobi_potential_mass_bound
    {n : ℕ} (positiveN : 0<n)
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {V : ℂ → ℝ}
    (smoothB : ContDiffOn ℝ ∞ b (ball (0:ℂ) (3*(8*(4:ℝ)^n))))
    (symmetric : ∀ z∈ball (0:ℂ) (3*(8*(4:ℝ)^n)),∀ u v,b z u v=b z v u)
    (positive : ∀ z∈ball (0:ℂ) (3*(8*(4:ℝ)^n)),∀ v,v≠0 → 0<b z v v)
    (gauss : ∀ z∈ball (0:ℂ) (3*(8*(4:ℝ)^n)),∀ v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    (continuousV : ContinuousOn V (ball (0:ℂ) (3*(8*(4:ℝ)^n))))
    (nonnegative : ∀ z∈ball (0:ℂ) (3*(8*(4:ℝ)^n)),0≤V z)
    {c : ℝ} (half : 1/2≤c)
    (jacobi : ∀ z : ℂ,0<z.re → z.re≤4*(4:ℝ)^n →
      V (polarCartesian z)*signedPolarDensity b z=
        2*radialPartial (radialPartial (signedPolarDensity b)) z)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f⊆ball (0:ℂ) (4*(4:ℝ)^n) → 0≤planarMetricJacobiEnergy b (fun z => c*V z) f)
    {D : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D) :
    (∫ z : ℂ,V z*metricCartesianAreaDensity b z*(smoothRadialBump (1/4) z)^2)≤
      2592*Real.pi*D^2/(n:ℝ) := by
  let R : ℝ := 8*(4:ℝ)^n
  have positiveR : 0<R := by dsimp [R]; positivity
  have margin : 4*(4:ℝ)^n<R := by
    dsimp [R]
    nlinarith [pow_pos (by norm_num : (0:ℝ)<4) n]
  let e := radialMetricExtension b R
  let W := radialPotentialExtension V R
  have smoothE := radialMetricExtension_smooth positiveR smoothB
  have symmetricE := radialMetricExtension_symmetric positiveR symmetric
  have positiveE := radialMetricExtension_positive positiveR positive
  have gaussE := radialMetricExtension_gauss positiveR gauss
  have continuousW := radialPotentialExtension_continuous positiveR continuousV
  have nonnegativeW := radialPotentialExtension_nonnegative positiveR nonnegative
  have originE (u v : ℂ) : e 0 u v=inner ℝ u v := by
    unfold e
    rw [radialMetricExtension_eq_on_inner b positiveR (by simpa using positiveR.le),origin]
  have jacobiE (z : ℂ) (hz : 0<z.re) (hr : z.re≤4*(4:ℝ)^n) :
      W (polarCartesian z)*signedPolarDensity e z=
        2*radialPartial (radialPartial (signedPolarDensity e)) z :=
    radial_extensions_preserve_local_jacobi positiveR margin jacobi hz hr
  have stableE : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f⊆ball (0:ℂ) (4*(4:ℝ)^n) → 0≤planarMetricJacobiEnergy e (fun z => c*W z) f := by
    intro f hf hc hs
    have support : tsupport f⊆closedBall (0:ℂ) R :=
      hs.trans ((ball_subset_ball margin.le).trans ball_subset_closedBall)
    have potential : (fun z => c*W z)=radialPotentialExtension (fun z => c*V z) R := by
      funext z
      show c*(smoothRadialBump R z*V z)=smoothRadialBump R z*(c*V z)
      ring
    rw [potential,radial_extensions_preserve_jacobi_energy b (fun z => c*V z) positiveR support]
    exact stable f hf hc hs
  have estimate := finite_radius_weighted_jacobi_potential_mass_bound positiveN smoothE symmetricE
    positiveE gaussE originE continuousW nonnegativeW half jacobiE stableE nonnegativeD bound
  have sameMass : (∫ z : ℂ,W z*metricCartesianAreaDensity e z*(smoothRadialBump (1/4) z)^2)=
      ∫ z : ℂ,V z*metricCartesianAreaDensity b z*(smoothRadialBump (1/4) z)^2 := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases zero : smoothRadialBump (1/4) z=0
    · simp only [zero,zero_pow (by decide : 2≠0),mul_zero]
    · have inside := smoothRadialBump_support (by norm_num : (0:ℝ)<1/4) (subset_closure zero)
      have radius : ‖z‖≤R := by
        rw [mem_closedBall,dist_zero_right] at inside
        have power : (1:ℝ)≤(4:ℝ)^n := one_le_pow₀ (by norm_num)
        dsimp [R]
        linarith
      unfold W e metricCartesianAreaDensity
      rw [radialPotentialExtension_eq_on_inner V positiveR radius,
        radialMetricExtension_eq_on_inner b positiveR radius]
  rwa [sameMass] at estimate

end Planar

section Exponential
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Weighted form of `finite_exponential_stable_curvature_mass`. -/
theorem finite_exponential_weighted_stable_curvature_mass
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {n : ℕ} (positiveN : 0<n)
    (domain : ∀ z∈ball (0:ℂ) (3*(3*(8*(4:ℝ)^n))),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    {c : ℝ} (half : 1/2≤c)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f⊆ball (0:ℂ) (4*(4:ℝ)^n) →
      0≤planarMetricJacobiEnergy (hadamardMetricCoefficients g p)
        (fun z => c*(-2*coefficientSectional (hadamardMetricCoefficients g p) z 1 I)) f)
    {D : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D) :
    (∫ z : ℂ,(-2*coefficientSectional (hadamardMetricCoefficients g p) z 1 I)*
      metricCartesianAreaDensity (hadamardMetricCoefficients g p) z*(smoothRadialBump (1/4) z)^2)≤
      2592*Real.pi*D^2/(n:ℝ) := by
  let R : ℝ := 3*(8*(4:ℝ)^n)
  have positiveR : 0<R := by dsimp [R]; positivity
  have positiveS : 0<8*(4:ℝ)^n := by positivity
  have inclusion : ball (0:ℂ) R⊆ball (0:ℂ) (3*R) := ball_subset_ball (by linarith)
  have data := finite_exponential_metric_data g p isOpen_ball domain nonpositive
  have continuousK := finite_exponential_gaussian_continuous g p positiveR domain nonpositive
  have nonnegativeV (z : ℂ) (hz : z∈ball (0:ℂ) R) :
      0≤-2*coefficientSectional (hadamardMetricCoefficients g p) z 1 I :=
    mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (finite_exponential_gaussian_nonpositive g p isOpen_ball domain nonpositive (inclusion hz))
  have jacobi (z : ℂ) (hz : 0<z.re) (hr : z.re≤4*(4:ℝ)^n) :
      (-2*coefficientSectional (hadamardMetricCoefficients g p) (polarCartesian z) 1 I)*
        signedPolarDensity (hadamardMetricCoefficients g p) z=
        2*radialPartial (radialPartial (signedPolarDensity (hadamardMetricCoefficients g p))) z := by
    have identity := finite_exponential_curvature_density g p positiveS
      (fun w hw => domain w (inclusion hw)) nonpositive hz
      (by nlinarith [pow_pos (by norm_num : (0:ℝ)<4) n] : z.re<8*(4:ℝ)^n)
    change coefficientSectional (hadamardMetricCoefficients g p) (polarCartesian z) 1 I*
      signedPolarDensity (hadamardMetricCoefficients g p) z=
      -radialPartial (radialPartial (signedPolarDensity (hadamardMetricCoefficients g p))) z
      at identity
    nlinarith [identity]
  exact local_weighted_jacobi_potential_mass_bound positiveN (data.1.mono inclusion)
    (fun z hz => data.2.1 z (inclusion hz)) (fun z hz => data.2.2.1 z (inclusion hz))
    (fun z hz => data.2.2.2.1 z (inclusion hz)) (hadamard_metric_at_origin g p)
    (continuousK.const_mul (-2)) nonnegativeV half jacobi stable nonnegativeD bound

end Exponential

section Parametrization
open Set Function Bundle Manifold MeasureTheory Metric
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Weighted intrinsic Gaussian stability passes to a planar local
parametrization, with the weighted coordinate curvature potential. -/
theorem intrinsic_weighted_gaussian_stability_local_parametrization
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (c : ℝ)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*c*surfaceGaussianCurvature g x) f)
    {F : ℂ → M} {R : ℝ} (positiveR : 0<R)
    (localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F (ball (0:ℂ) (3*R)))
    {u : ℂ → ℝ} (smooth : ContDiff ℝ ∞ u) (compact : HasCompactSupport u)
    (support : tsupport u⊆ball (0:ℂ) R) :
    0≤planarMetricJacobiEnergy (pullbackMetricCoefficients g F)
      (fun z => c*(-2*coefficientSectional (pullbackMetricCoefficients g F) z 1 Complex.I)) u := by
  have continuousV : Continuous (fun x => -2*c*surfaceGaussianCurvature g x) :=
    continuous_const.mul (surfaceGaussianCurvature_continuous g)
  have inequality := intrinsic_stability_local_parametrization g
    continuousV stable positiveR localF smooth compact support
  have equalEnergy : planarMetricJacobiEnergy (pullbackMetricCoefficients g F)
      ((fun x => -2*c*surfaceGaussianCurvature g x) ∘ F) u=
      planarMetricJacobiEnergy (pullbackMetricCoefficients g F)
        (fun z => c*(-2*coefficientSectional (pullbackMetricCoefficients g F) z 1 Complex.I)) u := by
    apply planarMetricJacobiEnergy_congr_on_support (fun _ _ => rfl)
    intro z hz
    rw [local_diffeomorph_gaussian_curvature g
      (localF ⟨z,ball_subset_ball (by linarith : R≤3*R) (support hz)⟩)]
    simp only [Function.comp_apply]
    ring
  rwa [equalEnergy] at inequality

end Parametrization

section WithoutInjectivity
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory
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

/-- Weighted intrinsic stability passes to the finite exponential domain.
No injectivity of the exponential map is assumed. -/
theorem finite_exponential_weighted_stability_without_injectivity
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {R : ℝ} (positiveR : 0<R)
    (domain : ∀ z∈ball (0:ℂ) (3*R),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    (c : ℝ)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*c*surfaceGaussianCurvature g x) f)
    {f : ℂ → ℝ} (smooth : ContDiff ℝ ∞ f) (compact : HasCompactSupport f)
    (support : tsupport f⊆ball (0:ℂ) R) :
    0≤planarMetricJacobiEnergy (hadamardMetricCoefficients g p)
      (fun z => c*(-2*coefficientSectional (hadamardMetricCoefficients g p) z 1 I)) f := by
  have localDiffeo := (finite_exponential_metric_data g p isOpen_ball domain nonpositive).2.2.2.2
  exact intrinsic_weighted_gaussian_stability_local_parametrization g c stable positiveR
    localDiffeo smooth compact support

/-- Weighted form of `finite_intrinsic_stable_mass_without_injectivity`. -/
theorem finite_intrinsic_weighted_stable_mass_without_injectivity
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {n : ℕ} (positiveN : 0<n)
    (domain : ∀ z∈ball (0:ℂ) (3*(3*(8*(4:ℝ)^n))),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    {c : ℝ} (half : 1/2≤c)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*c*surfaceGaussianCurvature g x) f)
    {D : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D) :
    (∫ z : ℂ,(-2*coefficientSectional (hadamardMetricCoefficients g p) z 1 I)*
      metricCartesianAreaDensity (hadamardMetricCoefficients g p) z*(smoothRadialBump (1/4) z)^2)≤
      2592*Real.pi*D^2/(n:ℝ) := by
  apply finite_exponential_weighted_stable_curvature_mass g p positiveN domain nonpositive half
    ?_ nonnegativeD bound
  intro f smooth compact support
  exact finite_exponential_weighted_stability_without_injectivity g p (by positivity)
    (fun z hz => domain z (ball_subset_ball (by nlinarith [pow_pos (by norm_num : (0:ℝ)<4) n] :
      3*(4*(4:ℝ)^n)≤3*(3*(8*(4:ℝ)^n))) hz)) nonpositive c stable smooth compact support

/-- Weighted form of `finite_exponential_metric_patch_mass`: every
measurable central parameter patch has small actual curvature mass. -/
theorem finite_exponential_metric_patch_weighted_mass
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {n : ℕ} (positiveN : 0<n)
    (domain : ∀ z∈ball (0:ℂ) (3*(3*(8*(4:ℝ)^n))),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    {c : ℝ} (half : 1/2≤c)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*c*surfaceGaussianCurvature g x) f)
    {D : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D)
    (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (same : ∀ z∈ball (0:ℂ) 1,planarMetricCoefficients h z=hadamardMetricCoefficients g p z)
    {A : Set ℂ} (measurableA : MeasurableSet A) (inside : A⊆closedBall (0:ℂ) (1/4)) :
    (∫ z in A,-2*surfaceGaussianCurvature h z
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := ℂ) h)≤
      2592*Real.pi*D^2/(n:ℝ) := by
  let b := hadamardMetricCoefficients g p
  let W := fun z : ℂ => (-2*coefficientSectional b z 1 I)*metricCartesianAreaDensity b z
  have power : (1:ℝ)≤(4:ℝ)^n := one_le_pow₀ (by norm_num)
  have smallDomain (z : ℂ) (hz : z∈ball (0:ℂ) 3) : normalFrame g p z∈expDomain g p :=
    domain z (ball_subset_ball (by linarith : 3≤3*(3*(8*(4:ℝ)^n))) hz)
  have data := finite_exponential_metric_data g p isOpen_ball smallDomain nonpositive
  have continuousK := finite_exponential_gaussian_continuous g p
    (by norm_num : (0:ℝ)<3/4)
    (fun z hz => smallDomain z (ball_subset_ball (by norm_num : 3*((3:ℝ)/4)≤3) hz)) nonpositive
  have continuousB : ContinuousOn b (ball (0:ℂ) (3/4)) :=
    data.1.continuousOn.mono (ball_subset_ball (by norm_num))
  have continuousArea : ContinuousOn (metricCartesianAreaDensity b) (ball (0:ℂ) (3/4)) :=
    ((((continuousB.clm_apply continuousOn_const).clm_apply continuousOn_const).mul
      ((continuousB.clm_apply continuousOn_const).clm_apply continuousOn_const)).sub
      (((continuousB.clm_apply continuousOn_const).clm_apply continuousOn_const).pow 2)).sqrt
  have nonnegativeW (z : ℂ) (hz : z∈ball (0:ℂ) (3*(1/4))) : 0≤W z := by
    apply mul_nonneg _ (Real.sqrt_nonneg _)
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (finite_exponential_gaussian_nonpositive g p isOpen_ball smallDomain nonpositive
        (ball_subset_ball (by norm_num : 3*((1:ℝ)/4)≤3) hz))
  have central : (∫ z in A,W z)≤∫ z : ℂ,W z*(smoothRadialBump (1/4) z)^2 := by
    apply central_mass_le_weighted (by norm_num) _ nonnegativeW measurableA inside
    convert (continuousK.const_mul (-2)).mul continuousArea using 1
    norm_num
  have transformed : (∫ z in A,-2*surfaceGaussianCurvature h z
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := ℂ) h)=∫ z in A,W z := by
    rw [planar_riemannian_setIntegral h _ measurableA]
    apply setIntegral_congr_fun measurableA
    intro z hz
    change metricCartesianAreaDensity (planarMetricCoefficients h) z*
      (-2*surfaceGaussianCurvature h z)=W z
    have innerPoint : z∈ball (0:ℂ) 1 :=
      closedBall_subset_ball (by norm_num : (1:ℝ)/4<1) (inside hz)
    have germ : planarMetricCoefficients h=ᶠ[𝓝 z] b := by
      filter_upwards [isOpen_ball.mem_nhds innerPoint] with w hw
      exact same w hw
    rw [←planar_gaussian_curvature_coefficients h z,coefficientSectional_germ germ 1 I]
    have density : metricCartesianAreaDensity (planarMetricCoefficients h) z=
        metricCartesianAreaDensity b z := by
      simp only [metricCartesianAreaDensity,same z innerPoint]
      rfl
    rw [density]
    dsimp only [W]
    ring
  rw [transformed]
  exact central.trans (finite_intrinsic_weighted_stable_mass_without_injectivity g p positiveN
    domain nonpositive half stable nonnegativeD bound)

end WithoutInjectivity

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_radius_weighted_jacobi_potential_mass_bound
#print axioms TwoAxisHelicoid.local_weighted_jacobi_potential_mass_bound
#print axioms TwoAxisHelicoid.finite_exponential_weighted_stable_curvature_mass
#print axioms TwoAxisHelicoid.intrinsic_weighted_gaussian_stability_local_parametrization
#print axioms TwoAxisHelicoid.finite_intrinsic_weighted_stable_mass_without_injectivity
#print axioms TwoAxisHelicoid.finite_exponential_metric_patch_weighted_mass
