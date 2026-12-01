import TwoAxisHelicoid.SmallMassCurvatureEstimate
import TwoAxisHelicoid.FiniteGaussCurvatureMass
import TwoAxisHelicoid.FiniteImmersedCurvatureChart

/-!
# The quantitative Choi--Schoen estimate (CM II (1.12))

`small_mass_curvature_estimate` is the threshold form of Choi--Schoen: curvature mass below
`ε₀ = smallMassThreshold` in `B_{2R}(q)` gives `R κ(q) ≤ 1`. Here the estimate is made linear
in the mass (`quantitative_small_mass_curvature_estimate`):

  `ε₀ (R κ(q))² ≤ ∫_{B_{2R}(q)} -2K`   whenever   `∫_{B_{2R}(q)} -2K < ε₀`,

i.e. `|A|²(q) ≤ C R⁻² ∫_{B_{2R}(q)} |A|²` (`quantitative_small_mass_curvature_bound`).

Proof. The threshold estimate gives `R κ ≤ 2` on `B_R(q)`. After the dilation by `1/R` the
curvature is at most `2` on the intrinsic unit ball, and the finite Gauss chart at `q` (no
normalization at `q`, `finite_immersed_gauss_chart_scale`) carries curvature mass at least
`ε₀ κ(q)²` (`intrinsic_unit_ball_curvature_mass_lower`): the mean value inequality for the
holomorphic `G′` in the chart (`actual_finite_gauss_surface_mass_curvature_lower`). Curvature
mass is dilation invariant.
-/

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

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
private local instance quantitativeSmallMassMeasurableSpace : MeasurableSpace M := borel M
private local instance quantitativeSmallMassBorelSpace : BorelSpace M := ⟨rfl⟩

/-- **The curvature mass of the intrinsic unit ball controls the center curvature.** If
`κ ≤ 2` on `B_{1/32}(p)` (no normalization at `p`), then
`smallMassThreshold * κ(p)² ≤ ∫_{B_1(p)} -2K`. -/
theorem intrinsic_unit_ball_curvature_mass_lower
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (p : M)
    (compact : IsCompact {x | riemannianEDistOf g p x≤ ENNReal.ofReal 1})
    (curvature : ∀ x,riemannianEDistOf g p x≤ ENNReal.ofReal (1/32) →
      surfaceCurvatureScale Y x≤2) :
    smallMassThreshold * surfaceCurvatureScale Y p ^ 2 ≤
      ∫ x in {x | riemannianEDistOf g p x≤ ENNReal.ofReal 1},
        -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g := by
  have domain (z : ℂ) (hz : z∈ball (0:ℂ) 1) : normalFrame g p z∈expDomain g p :=
    framed_exp_domain_of_compact_distance_ball g p compact hz
  have distance (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
      riemannianEDistOf g p (framedExpMap g p z)≤ ENNReal.ofReal ‖z‖ :=
    finite_exponential_distance_le_norm g p domain hz
  obtain ⟨Φ,G,_,source,analytic,representation,scale⟩ :=
    finite_immersed_gauss_chart_scale g smooth isometric regular minimal p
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
  have injectiveX : InjOn ((Y ∘ framedExpMap g p) ∘ (Φ : ℂ → ℂ))
      (ball (0:ℂ) smallMassGaussRadius) :=
    finite_gauss_small_ball_injective (by norm_num : (0:ℝ)<1/4096) analytic
      (fun z hz => (representation z hz).2.1) (fun z hz => (representation z hz).2.2)
      positiveS.le insideS (by norm_num [smallMassGaussRadius])
  have injectiveF : InjOn F U := by
    intro a ha b hb same
    apply injectiveX ha hb
    change Y (F a)=Y (F b)
    rw [same]
  let Ψ := injectiveLocalPartialChart U localF injectiveF
  have ρs : smallMassCentralRadius< smallMassGaussRadius := by
    norm_num [smallMassCentralRadius,smallMassGaussRadius]
  have ρs4 : smallMassCentralRadius< smallMassGaussRadius / 4 := by
    norm_num [smallMassCentralRadius,smallMassGaussRadius]
  have lower := actual_finite_gauss_surface_mass_curvature_lower g
    (coordinateToEuclidean.contDiff.contMDiff.comp smooth) isometric Ψ
    positiveS smallMassCentralRadius_pos ρs4 (fun z hz => hz)
    (analytic.mono (ball_subset_ball insideS)) (fun z hz => (chartPoint z hz).2.1)
    (fun z hz => (chartPoint z hz).2.2) (fun z _ => rfl) scale
    (surfaceCurvatureScale_nonnegative Y p)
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
  have threshold : smallMassThreshold * surfaceCurvatureScale Y p ^ 2 =
      Real.pi * smallMassCentralRadius ^ 2 * surfaceCurvatureScale Y p ^ 2 /
        (8 * (1 + 6 ^ 2) ^ 2) := by
    unfold smallMassThreshold
    ring
  rw [threshold]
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

/-- **Quantitative Choi--Schoen estimate** (CM II (1.12)). Curvature mass below the threshold
`ε₀ = smallMassThreshold` in `B_{2R}(q)` bounds the center curvature linearly in the mass. -/
theorem quantitative_small_mass_curvature_estimate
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
    smallMassThreshold * (R * surfaceCurvatureScale Y q) ^ 2 ≤
      ∫ x in {x | riemannianEDistOf g q x≤ ENNReal.ofReal (2*R)},
        -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g := by
  have onBall := small_mass_curvature_estimate_on_ball g smooth isometric regular minimal
    nonpositive q positiveR compact small
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / R := ⟨_, rfl⟩
  have positiveA : 0 < a := by rw [ha]; positivity
  have aR : a * R = 1 := by rw [ha]; exact one_div_mul_cancel positiveR.ne'
  let Z : M → Fin 3 → ℝ := fun x => a • (Y x - Y q)
  let h := scaleMetric (a^2) (sq_pos_of_pos positiveA) g
  have unitSubset : {x | riemannianEDistOf h q x ≤ ENNReal.ofReal 1} ⊆
      {x | riemannianEDistOf g q x ≤ ENNReal.ofReal R} :=
    scaled_intrinsic_surface_ball_subset g q positiveA aR.ge
  have doubleSubset : {x | riemannianEDistOf g q x ≤ ENNReal.ofReal R} ⊆
      {x | riemannianEDistOf g q x ≤ ENNReal.ofReal (2*R)} :=
    fun x hx => le_trans hx (ENNReal.ofReal_le_ofReal (by linarith))
  have unitCompact : IsCompact {x | riemannianEDistOf h q x ≤ ENNReal.ofReal 1} :=
    compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed h q zero_le_one)
      (unitSubset.trans doubleSubset)
  have smoothZ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Z := by
    have affine : ContDiff ℝ ∞ (fun v : Fin 3 → ℝ => a • (v-Y q)) :=
      (contDiff_id.sub contDiff_const).const_smul a
    exact affine.contMDiff.comp smooth
  have regularZ : ∀ x,RegularImmersionChart Z (chartAt ℂ x) :=
    fun x => regular_chart_positive_dilation (regular x) positiveA (Y q)
  have minimalZ : ∀ x,coordinateMeanCurvature (Z ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x)=0 :=
    fun x => coordinate_minimal_dilation_translation positiveA.ne' (Y q) (minimal x)
  have scaleZ (x : M) : surfaceCurvatureScale Z x = R * surfaceCurvatureScale Y x := by
    rw [positive_surface_dilation_curvature regular minimal positiveA, ha, div_div_eq_mul_div,
      div_one, mul_comm]
  have curvatureZ : ∀ x, riemannianEDistOf h q x ≤ ENNReal.ofReal (1/32) →
      surfaceCurvatureScale Z x ≤ 2 := by
    intro x hx
    have smallRadius : (1:ℝ)/32 ≤ a * R := by rw [aR]; norm_num
    have member := scaled_intrinsic_surface_ball_subset g q positiveA smallRadius hx
    rw [scaleZ]
    exact onBall x member
  have massLower := intrinsic_unit_ball_curvature_mass_lower h smoothZ
    (positive_surface_dilation_metric g smooth isometric positiveA (Y q)) regularZ minimalZ
    (surface_nonpositive_curvature_scale g (sq_pos_of_pos positiveA) nonpositive) q unitCompact
    curvatureZ
  have massLower' : smallMassThreshold * surfaceCurvatureScale Z q ^ 2 ≤
      ∫ x in {x | riemannianEDistOf h q x≤ ENNReal.ofReal 1},
        -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g :=
    massLower.trans_eq (surface_curvature_mass_scale g (sq_pos_of_pos positiveA)
      (intrinsic_surface_closed_ball_isClosed h q zero_le_one).measurableSet)
  have finite := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := M) g
  have integrable : IntegrableOn (fun x => -2*surfaceGaussianCurvature g x)
      {x | riemannianEDistOf g q x≤ ENNReal.ofReal (2*R)}
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) :=
    (continuous_const.mul (surfaceGaussianCurvature_continuous g)).continuousOn.integrableOn_compact
      compact
  have monotone : (∫ x in {x | riemannianEDistOf h q x≤ ENNReal.ofReal 1},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g)≤
      ∫ x in {x | riemannianEDistOf g q x≤ ENNReal.ofReal (2*R)},
        -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g :=
    setIntegral_mono_set integrable
      (Eventually.of_forall fun x => by
        change (0:ℝ)≤-2*surfaceGaussianCurvature g x
        linarith [surface_gaussian_nonpositive g nonpositive x])
      (unitSubset.trans doubleSubset).eventuallyLE
  rw [scaleZ] at massLower'
  linarith

/-- The quantitative Choi--Schoen estimate as a curvature bound:
`κ(q)² ≤ (∫_{B_{2R}(q)} -2K) / (ε₀ R²)`. -/
theorem quantitative_small_mass_curvature_bound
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
    surfaceCurvatureScale Y q ^ 2 ≤
      (∫ x in {x | riemannianEDistOf g q x≤ ENNReal.ofReal (2*R)},
        -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) /
        (smallMassThreshold * R ^ 2) := by
  have h := quantitative_small_mass_curvature_estimate g smooth isometric regular minimal
    nonpositive q positiveR compact small
  rw [le_div_iff₀ (mul_pos smallMassThreshold_pos (pow_pos positiveR 2))]
  calc surfaceCurvatureScale Y q ^ 2 * (smallMassThreshold * R ^ 2) =
      smallMassThreshold * (R * surfaceCurvatureScale Y q) ^ 2 := by ring
    _ ≤ _ := h

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.intrinsic_unit_ball_curvature_mass_lower
#print axioms TwoAxisHelicoid.quantitative_small_mass_curvature_estimate
#print axioms TwoAxisHelicoid.quantitative_small_mass_curvature_bound
