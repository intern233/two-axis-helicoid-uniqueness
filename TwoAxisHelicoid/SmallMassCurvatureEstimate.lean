import TwoAxisHelicoid.FiniteImmersedGaussChart
import TwoAxisHelicoid.FiniteGaussSurfaceMass
import TwoAxisHelicoid.FiniteExponentialDistance
import TwoAxisHelicoid.FiniteExponentialMetric
import TwoAxisHelicoid.InjectiveLocalPartialChart
import TwoAxisHelicoid.WeierstrassLocalSeparation
import TwoAxisHelicoid.MinimalFiniteGaussDifferential
import TwoAxisHelicoid.FiniteIntrinsicCentralIntegrability
import TwoAxisHelicoid.SurfaceJacobiScaling
import TwoAxisHelicoid.SurfaceGaussianScaling
import TwoAxisHelicoid.SurfacePositiveDilation
import TwoAxisHelicoid.CurvatureScaleDilation
import TwoAxisHelicoid.IntrinsicSurfaceMetric
import TwoAxisHelicoid.IntrinsicGaussianContinuity
import Mathlib.Analysis.Complex.Schwarz

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The radius of the concentric Gauss ball on which the immersion is injective. -/
def smallMassGaussRadius : ℝ := (1/4096)/512

/-- The radius of the central Gauss disk carrying a definite curvature mass. -/
def smallMassCentralRadius : ℝ := smallMassGaussRadius^2/(256*6)

/-- The universal curvature-mass threshold of the small-mass estimate. -/
def smallMassThreshold : ℝ := Real.pi*smallMassCentralRadius^2/(8*(1+(6:ℝ)^2)^2)

theorem smallMassGaussRadius_pos : 0< smallMassGaussRadius := by
  norm_num [smallMassGaussRadius]

theorem smallMassCentralRadius_pos : 0< smallMassCentralRadius := by
  have positive := smallMassGaussRadius_pos
  unfold smallMassCentralRadius
  positivity

theorem smallMassThreshold_pos : 0< smallMassThreshold := by
  have positive := smallMassCentralRadius_pos
  unfold smallMassThreshold
  positivity

/-- The finite Gauss triple is Lipschitz in a bounded Gauss value. -/
theorem finiteGaussTriple_component_sub_le {a b : ℂ} {B : ℝ} (one : 1≤ B)
    (ha : ‖a‖≤ B) (hb : ‖b‖≤ B) (j : Fin 3) :
    ‖finiteGaussTriple a 1 j-finiteGaussTriple b 1 j‖≤ B*‖a-b‖ := by
  have sum : ‖a+b‖≤2*B := (norm_add_le a b).trans (by linarith)
  have nonneg : 0≤‖a-b‖ := norm_nonneg _
  have product := mul_le_mul_of_nonneg_left sum nonneg
  have square : ‖a-b‖*‖a+b‖/2≤ B*‖a-b‖ := by linarith
  fin_cases j
  · change ‖(1-a^2)*1/2-(1-b^2)*1/2‖≤ B*‖a-b‖
    have identity : (1-a^2)*1/2-(1-b^2)*1/2=-((a-b)*(a+b))/2 := by ring
    rw [identity,norm_div,norm_neg,norm_mul,Complex.norm_two]
    exact square
  · change ‖I*(1+a^2)*1/2-I*(1+b^2)*1/2‖≤ B*‖a-b‖
    have identity : I*(1+a^2)*1/2-I*(1+b^2)*1/2=I*((a-b)*(a+b))/2 := by ring
    rw [identity,norm_div,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_two]
    exact square
  · change ‖a*1-b*1‖≤ B*‖a-b‖
    rw [mul_one,mul_one]
    nlinarith

/-- A Gauss chart with bounded Gauss map is injective on a definite
concentric ball: the Schwarz lemma controls the Gauss map, and the
Weierstrass box separation turns this into injectivity. -/
theorem finite_gauss_small_ball_injective {G : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ} {r s : ℝ}
    (positiveR : 0< r) (analytic : AnalyticOnNhd ℂ G (ball (0:ℂ) r))
    (bound : ∀ z∈ball (0:ℂ) r,‖G z‖≤6)
    (derivative : ∀ z∈ball (0:ℂ) r,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    (nonnegativeS : 0≤ s) (inside : s≤ r) (small : 3*(72*s/r)^2<1/4) :
    InjOn X (ball (0:ℂ) s) := by
  have center : (0:ℂ)∈ball (0:ℂ) r := mem_ball_self positiveR
  have maps : MapsTo G (ball (0:ℂ) r) (closedBall (G 0) 12) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    have triangle := norm_sub_le (G w) (G 0)
    linarith [bound w hw,bound 0 center]
  have gaussLipschitz (z : ℂ) (hz : z∈ball (0:ℂ) s) : ‖G z-G 0‖≤12*s/r := by
    have hz' : z∈ball (0:ℂ) r := ball_subset_ball inside hz
    have schwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball analytic.differentiableOn maps hz'
    rw [dist_eq_norm,dist_zero_right] at schwarz
    have zs : ‖z‖< s := mem_ball_zero_iff.mp hz
    calc ‖G z-G 0‖≤12/r*‖z‖ := schwarz
      _≤12/r*s := mul_le_mul_of_nonneg_left zs.le (by positivity)
      _=12*s/r := by ring
  have error (z : ℂ) (hz : z∈ball (0:ℂ) s) (j : Fin 3) :
      ‖finiteGaussTriple (G z) 1 j-finiteGaussTriple (G 0) 1 j‖≤72*s/r := by
    have hz' : z∈ball (0:ℂ) r := ball_subset_ball inside hz
    calc ‖finiteGaussTriple (G z) 1 j-finiteGaussTriple (G 0) 1 j‖≤6*‖G z-G 0‖ :=
          finiteGaussTriple_component_sub_le (by norm_num) (bound z hz') (bound 0 center) j
      _≤6*(12*s/r) := mul_le_mul_of_nonneg_left (gaussLipschitz z hz) (by norm_num)
      _=72*s/r := by ring
  have metric : 1/4≤ nullMetric (finiteGaussTriple (G 0) 1) := by
    rw [finiteGaussTriple_metric,Complex.normSq_one,one_mul]
    have nonnegative : 0≤ Complex.normSq (G 0) := Complex.normSq_nonneg _
    nlinarith
  exact weierstrass_box_injective (convex_ball 0 s)
    (fun z hz => derivative z (ball_subset_ball inside hz))
    (finiteGaussTriple_null (G 0) 1)
    (div_nonneg (mul_nonneg (by norm_num) nonnegativeS) positiveR.le) error
    (small.trans_le metric)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
private local instance smallMassMeasurableSpace : MeasurableSpace M := borel M
private local instance smallMassBorelSpace : BorelSpace M := ⟨rfl⟩

omit [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- Curvature mass is invariant under a constant dilation of the metric. -/
theorem surface_curvature_mass_scale
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {c : ℝ} (positive : 0< c)
    {S : Set M} (measurable : MeasurableSet S) :
    (∫ x in S,-2*surfaceGaussianCurvature (scaleMetric c positive g) x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) (scaleMetric c positive g))=
      ∫ x in S,-2*surfaceGaussianCurvature g x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g := by
  rw [←integral_indicator measurable,←integral_indicator measurable,
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul g (scaleMetric c positive g)]
  apply integral_congr_ae
  filter_upwards with x
  rw [surface_volumeDensity_scale g positive x,smul_eq_mul]
  have nonzero : c≠0 := positive.ne'
  by_cases hx : x∈S
  · simp only [indicator_of_mem hx,surface_gaussian_curvature_scale g positive x]
    field_simp
  · simp [hx]

/-- A curvature-normalized minimal surface carries the universal curvature
mass in its intrinsic unit ball. The Gauss chart comes from the exponential
map; on a concentric ball the immersion itself is injective, so the chart
descends to an actual partial diffeomorphism into the surface, and the
existing Gauss-mass lower bound applies on the surface itself. -/
theorem normalized_intrinsic_unit_ball_mass_lower
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (p : M) (one : surfaceCurvatureScale Y p=1)
    (compact : IsCompact {x | riemannianEDistOf g p x≤ ENNReal.ofReal 1})
    (curvature : ∀ x,riemannianEDistOf g p x≤ ENNReal.ofReal (1/32) →
      surfaceCurvatureScale Y x≤2) :
    smallMassThreshold≤∫ x in {x | riemannianEDistOf g p x≤ ENNReal.ofReal 1},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g := by
  have domain (z : ℂ) (hz : z∈ball (0:ℂ) 1) : normalFrame g p z∈expDomain g p :=
    framed_exp_domain_of_compact_distance_ball g p compact hz
  have distance (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
      riemannianEDistOf g p (framedExpMap g p z)≤ ENNReal.ofReal ‖z‖ :=
    finite_exponential_distance_le_norm g p domain hz
  obtain ⟨Φ,G,_,source,analytic,representation,normalization⟩ :=
    finite_normalized_immersed_gauss_chart g smooth isometric regular minimal p one
      (fun z hz => domain z (ball_subset_ball (by norm_num) hz)) nonpositive
      (fun z hz => curvature _ ((distance z (ball_subset_ball (by norm_num) hz)).trans
        (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hz).le)))
  have localExp := (finite_exponential_metric_data g p isOpen_ball domain nonpositive).2.2.2.2
  have positiveS : 0< smallMassGaussRadius := smallMassGaussRadius_pos
  have insideS : smallMassGaussRadius≤1/4096 := by norm_num [smallMassGaussRadius]
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) smallMassGaussRadius,isOpen_ball⟩
  have chartPoint (w : ℂ) (hw : w∈ball (0:ℂ) smallMassGaussRadius) :=
    representation w (ball_subset_ball insideS hw)
  let F : ℂ → M := framedExpMap g p ∘ (Φ : ℂ → ℂ)
  have localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F U := by
    intro x
    have hx : (x:ℂ)∈Φ.source := by
      rw [source]
      exact ball_subset_ball insideS x.property
    have image : Φ x∈ball (0:ℂ) 1 :=
      ball_subset_ball (by norm_num : (1:ℝ)/64≤1) (chartPoint x x.property).1
    exact IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ,ℂ)) (P := M) (Φ.isLocalDiffeomorphAt _ _ _ hx)
      (localExp ⟨Φ x,image⟩)
  have injectiveX : InjOn ((Y ∘ framedExpMap g p) ∘ (Φ : ℂ → ℂ)) (ball (0:ℂ) smallMassGaussRadius) :=
    finite_gauss_small_ball_injective (by norm_num : (0:ℝ)<1/4096) analytic
      (fun z hz => (representation z hz).2.1) (fun z hz => (representation z hz).2.2)
      positiveS.le insideS (by norm_num [smallMassGaussRadius])
  have injectiveF : InjOn F U := by
    intro a ha b hb same
    apply injectiveX ha hb
    change Y (F a)=Y (F b)
    rw [same]
  let Ψ := injectiveLocalPartialChart U localF injectiveF
  have smallρ : smallMassCentralRadius< min (smallMassGaussRadius/4) (smallMassGaussRadius^2/(128*6)) := by
    refine lt_min ?_ ?_ <;> norm_num [smallMassCentralRadius,smallMassGaussRadius]
  have ρs : smallMassCentralRadius< smallMassGaussRadius := by
    norm_num [smallMassCentralRadius,smallMassGaussRadius]
  have lower := actual_finite_gauss_surface_mass_lower g
    (coordinateToEuclidean.contDiff.contMDiff.comp smooth) isometric Ψ
    positiveS (by norm_num : (0:ℝ)<6) smallMassCentralRadius_pos smallρ (fun z hz => hz)
    (analytic.mono (ball_subset_ball insideS)) (fun z hz => (chartPoint z hz).2.1)
    (fun z hz => (chartPoint z hz).2.2) (fun z _ => rfl) normalization
  have image (w : ℂ) (hw : w∈closedBall (0:ℂ) smallMassCentralRadius) :
      Ψ w∈{x | riemannianEDistOf g p x≤ ENNReal.ofReal 1} := by
    have hw' : w∈ball (0:ℂ) smallMassGaussRadius := closedBall_subset_ball ρs hw
    have inUnit : Φ w∈ball (0:ℂ) 1 :=
      ball_subset_ball (by norm_num : (1:ℝ)/64≤1) (chartPoint w hw').1
    show riemannianEDistOf g p (framedExpMap g p (Φ w))≤ ENNReal.ofReal 1
    exact (distance _ inUnit).trans (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp inUnit).le)
  have finite := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := M) g
  have integrable : IntegrableOn (fun x => -2*surfaceGaussianCurvature g x)
      {x | riemannianEDistOf g p x≤ ENNReal.ofReal 1}
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) :=
    (continuous_const.mul (surfaceGaussianCurvature_continuous g)).continuousOn.integrableOn_compact
      compact
  refine lower.trans (setIntegral_mono_set integrable ?_ ?_)
  · exact Eventually.of_forall fun x => by
      change (0:ℝ)≤-2*surfaceGaussianCurvature g x
      linarith [surface_gaussian_nonpositive g nonpositive x]
  · have subset : Ψ '' closedBall (0:ℂ) smallMassCentralRadius ⊆
        {x | riemannianEDistOf g p x≤ ENNReal.ofReal 1} := by
      rintro x ⟨w,hw,rfl⟩
      exact image w hw
    exact subset.eventuallyLE

variable [PreconnectedSpace M]

/-- The small-curvature-mass estimate (the Choi--Schoen ε-regularity in
the curvature mass `∫ -2K`). No stability is assumed: the universal lower
bound of the stable chain is compared with the small-mass hypothesis
instead of the logarithmic cutoff upper bound. -/
theorem small_mass_curvature_estimate
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (q : M) {R : ℝ} (positiveR : 0< R)
    (compact : IsCompact {x | riemannianEDistOf g q x≤ ENNReal.ofReal (2*R)})
    (small : (∫ x in {x | riemannianEDistOf g q x≤ ENNReal.ofReal (2*R)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g)<
        smallMassThreshold) :
    R*surfaceCurvatureScale Y q≤1 := by
  by_contra no
  have excessive : 1< R*surfaceCurvatureScale Y q := lt_of_not_ge no
  have positiveCurvature : 0< surfaceCurvatureScale Y q :=
    (mul_pos_iff_of_pos_left positiveR).mp (zero_lt_one.trans excessive)
  obtain ⟨p,r,_,_,inside,lower,positiveA,upper⟩ :=
    intrinsic_surface_point_selection g positiveR compact
      (surfaceCurvatureScale_continuous regular minimal) positiveCurvature
  let a := surfaceCurvatureScale Y p
  let Z : M → Fin 3 → ℝ := fun x => a • (Y x-Y p)
  let h := scaleMetric (a^2) (sq_pos_of_pos positiveA) g
  have scaledRadius : 1≤ a*r := by
    dsimp only [a]
    rw [mul_comm]
    exact (excessive.trans_le lower).le
  have unitSubset : {x | riemannianEDistOf h p x≤ ENNReal.ofReal 1} ⊆
      {x | riemannianEDistOf g p x≤ ENNReal.ofReal r} :=
    scaled_intrinsic_surface_ball_subset g p positiveA scaledRadius
  have unitCompact : IsCompact {x | riemannianEDistOf h p x≤ ENNReal.ofReal 1} :=
    compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed h p zero_le_one)
      (unitSubset.trans inside)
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
  have curvature : ∀ x,riemannianEDistOf h p x≤ ENNReal.ofReal (1/32) →
      surfaceCurvatureScale Z x≤2 := by
    intro x hx
    have smallRadius : (1:ℝ)/32≤ a*r := (by norm_num : (1:ℝ)/32≤1).trans scaledRadius
    have member := scaled_intrinsic_surface_ball_subset g p positiveA smallRadius hx
    rw [positive_surface_dilation_curvature regular minimal positiveA]
    apply (div_le_iff₀ positiveA).mpr
    exact upper x member
  have massLower := normalized_intrinsic_unit_ball_mass_lower h smoothZ
    (positive_surface_dilation_metric g smooth isometric positiveA (Y p)) regularZ minimalZ
    (surface_nonpositive_curvature_scale g (sq_pos_of_pos positiveA) nonpositive) p one
    unitCompact curvature
  have massLower' : smallMassThreshold≤∫ x in {x | riemannianEDistOf h p x≤ ENNReal.ofReal 1},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g :=
    massLower.trans_eq (surface_curvature_mass_scale g (sq_pos_of_pos positiveA)
      (intrinsic_surface_closed_ball_isClosed h p zero_le_one).measurableSet)
  have finite := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := M) g
  have integrable : IntegrableOn (fun x => -2*surfaceGaussianCurvature g x)
      {x | riemannianEDistOf g q x≤ ENNReal.ofReal (2*R)}
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) :=
    (continuous_const.mul (surfaceGaussianCurvature_continuous g)).continuousOn.integrableOn_compact
      compact
  have monotone : (∫ x in {x | riemannianEDistOf h p x≤ ENNReal.ofReal 1},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g)≤
      ∫ x in {x | riemannianEDistOf g q x≤ ENNReal.ofReal (2*R)},
        -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g :=
    setIntegral_mono_set integrable
      (Eventually.of_forall fun x => by
        change (0:ℝ)≤-2*surfaceGaussianCurvature g x
        linarith [surface_gaussian_nonpositive g nonpositive x])
      (unitSubset.trans inside).eventuallyLE
  linarith

/-- The small-mass estimate holds with a uniform constant on the
concentric ball of half the radius. -/
theorem small_mass_curvature_estimate_on_ball
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (q : M) {R : ℝ} (positiveR : 0< R)
    (compact : IsCompact {x | riemannianEDistOf g q x≤ ENNReal.ofReal (2*R)})
    (small : (∫ x in {x | riemannianEDistOf g q x≤ ENNReal.ofReal (2*R)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g)<
        smallMassThreshold) :
    ∀ x,riemannianEDistOf g q x≤ ENNReal.ofReal R → R*surfaceCurvatureScale Y x≤2 := by
  intro x hx
  have ballSubset : {y | riemannianEDistOf g x y≤ ENNReal.ofReal (2*(R/2))} ⊆
      {y | riemannianEDistOf g q y≤ ENNReal.ofReal (2*R)} := by
    let := intrinsicSurfaceMetric g
    have close : dist q x≤ R := by
      rw [←edist_le_ofReal positiveR.le,intrinsicSurfaceMetric_edist]
      exact hx
    rw [←intrinsicSurfaceMetric_closedBall g x (by positivity),
      ←intrinsicSurfaceMetric_closedBall g q (by positivity)]
    apply closedBall_subset_closedBall'
    rw [dist_comm]
    linarith
  have compactX : IsCompact {y | riemannianEDistOf g x y≤ ENNReal.ofReal (2*(R/2))} :=
    compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g x (by positivity))
      ballSubset
  have finite := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := M) g
  have integrable : IntegrableOn (fun y => -2*surfaceGaussianCurvature g y)
      {y | riemannianEDistOf g q y≤ ENNReal.ofReal (2*R)}
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) :=
    (continuous_const.mul (surfaceGaussianCurvature_continuous g)).continuousOn.integrableOn_compact
      compact
  have monotone : (∫ y in {y | riemannianEDistOf g x y≤ ENNReal.ofReal (2*(R/2))},
      -2*surfaceGaussianCurvature g y ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g)≤
      ∫ y in {y | riemannianEDistOf g q y≤ ENNReal.ofReal (2*R)},
        -2*surfaceGaussianCurvature g y ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g :=
    setIntegral_mono_set integrable
      (Eventually.of_forall fun y => by
        change (0:ℝ)≤-2*surfaceGaussianCurvature g y
        linarith [surface_gaussian_nonpositive g nonpositive y])
      ballSubset.eventuallyLE
  have estimate := small_mass_curvature_estimate g smooth isometric regular minimal nonpositive x
    (half_pos positiveR) compactX (monotone.trans_lt small)
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finiteGaussTriple_component_sub_le
#print axioms TwoAxisHelicoid.finite_gauss_small_ball_injective
#print axioms TwoAxisHelicoid.surface_curvature_mass_scale
#print axioms TwoAxisHelicoid.normalized_intrinsic_unit_ball_mass_lower
#print axioms TwoAxisHelicoid.small_mass_curvature_estimate
#print axioms TwoAxisHelicoid.small_mass_curvature_estimate_on_ball
