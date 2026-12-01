import TwoAxisHelicoid.LocalParametrizationIntrinsicStability
import TwoAxisHelicoid.CoefficientCurvatureGerm
import TwoAxisHelicoid.AlmostFlatSubsectorLength

/-!
# CM I §II.1: transferring stability from a surface to the parameter strip

* `almost_flat_local_isometry_stability`: the local form of
  `intrinsic_jacobi_stability_local_isometry`. Stability of `N` is only assumed
  for tests supported in an open set `U`, and the lifted test must have its
  image of support in `U`. No injectivity is assumed.
* `almost_flat_chart_stability`: if `Φ : ℂ → M` is a local diffeomorphism on an
  open `W` with pullback metric `dt² + J² ds²`, then weight-`c` stability of
  `M` on `U ⊇ Φ(S)` gives planar weight-`c` stability on `S` for the strip
  potential `almostFlatPotential J`. This is how stability reaches the strip
  without the normal exponential map being an embedding.
* `almost_flat_density_extension`: a density that is smooth and positive on an
  open set agrees, near a compact subset, with one smooth and positive on `ℂ`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Bundle Manifold MeasureTheory Metric
open scoped Manifold ContDiff Topology BigOperators TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
  DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section LocalLift

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ℂ M] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N]

private local instance almostFlatChartMeasurableM : MeasurableSpace M := borel M
private local instance almostFlatChartBorelM : BorelSpace M := ⟨rfl⟩
private local instance almostFlatChartMeasurableN : MeasurableSpace N := borel N
private local instance almostFlatChartBorelN : BorelSpace N := ⟨rfl⟩

/-- Local intrinsic Jacobi stability lifts through every smooth local
isometry: stability of `N` for tests supported in `U` gives stability of `M`
for tests whose support is mapped into `U`. -/
theorem almost_flat_local_isometry_stability
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    {F : M → N} (localF : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F)
    (isometric : ∀ x, ∀ v w : TangentSpace 𝓘(ℝ,ℂ) x, g.inner x v w =
      h.inner (F x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F x v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F x w))
    {V : N → ℝ} (continuousV : Continuous V) {U : Set N}
    (stable : ∀ v : N → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ v → HasCompactSupport v →
      tsupport v ⊆ U → 0 ≤ intrinsicJacobiEnergy h V v)
    {u : M → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u)
    (compact : HasCompactSupport u) (into : F '' tsupport u ⊆ U) :
    0 ≤ intrinsicJacobiEnergy g (V ∘ F) u := by
  classical
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
  let ν := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) h
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
  let S := localDiffeomorphFiberSum F (fun x => u x ^ 2)
  let E := localDiffeomorphFiberSum F (normGradSqFun g u)
  have squareSmooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun x => u x ^ 2) := by
    convert smooth.mul smooth using 1
    funext x
    exact pow_two _
  have squareCompact : HasCompactSupport (fun x => u x ^ 2) :=
    compact.comp_left (g := fun a : ℝ => a ^ 2) (by norm_num)
  have smoothS := localDiffeomorphFiberSum_smooth localF squareSmooth squareCompact
  have compactS :=
    localDiffeomorphFiberSum_compact localF.isLocalHomeomorph.continuous squareCompact
  have nonnegativeS (y : N) : 0 ≤ S y :=
    localDiffeomorphFiberSum_nonnegative F (fun x => sq_nonneg (u x)) y
  have smoothEnergy := normGradSqFun_contMDiff g smooth
  have compactEnergy := normGradSqFun_compact g compact
  have integrableEnergy : Integrable (normGradSqFun g u) μ :=
    smoothEnergy.continuous.integrable_of_hasCompactSupport compactEnergy
  have integralE : (∫ y, E y ∂ν) = ∫ x, normGradSqFun g u x ∂μ :=
    localDiffeomorphFiberSum_continuous_integral g h localF isometric smoothEnergy.continuous
      compactEnergy
  have integrableE : Integrable E ν :=
    (localDiffeomorphFiberSum_continuous localF smoothEnergy.continuous
      compactEnergy).integrable_of_hasCompactSupport
      (localDiffeomorphFiberSum_compact localF.isLocalHomeomorph.continuous compactEnergy)
  have squareSupport : tsupport (fun x => u x ^ 2) ⊆ tsupport u :=
    closure_mono (fun x hx hu => hx (by simp [hu]))
  have closedImage : IsClosed (F '' tsupport (fun x => u x ^ 2)) :=
    (squareCompact.image localF.isLocalHomeomorph.continuous).isClosed
  have inequality (δ : ℝ) (positiveδ : 0 < δ) :
      (∫ y, V y * (regularizedSqrt δ (S y)) ^ 2 ∂ν) ≤ ∫ x, normGradSqFun g u x ∂μ := by
    let v : N → ℝ := fun y => regularizedSqrt δ (S y)
    have smoothV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ v :=
      regularizedSqrt_smooth smoothS nonnegativeS positiveδ
    have compactV : HasCompactSupport v := regularizedSqrt_compact compactS positiveδ.le
    have supportV : tsupport v ⊆ U := by
      have sub : Function.support v ⊆ F '' tsupport (fun x => u x ^ 2) := by
        intro y hy
        apply localDiffeomorphFiberSum_support
        intro zero
        apply hy
        have hS : S y = 0 := zero
        change regularizedSqrt δ (S y) = 0
        rw [hS, regularizedSqrt_zero positiveδ.le]
      exact (closure_minimal sub closedImage).trans ((image_mono squareSupport).trans into)
    have gradIntegrable : Integrable (normGradSqFun h v) ν :=
      (normGradSqFun_continuous h smoothV).integrable_of_hasCompactSupport
        (normGradSqFun_compact h compactV)
    have compactV2 : HasCompactSupport (fun y => v y ^ 2) :=
      compactV.comp_left (g := fun a : ℝ => a ^ 2) (show (0:ℝ) ^ 2 = 0 by norm_num)
    have compactPotential : HasCompactSupport (fun y => V y * v y ^ 2) :=
      HasCompactSupport.mul_left (f := V) compactV2
    have potentialIntegrable : Integrable (fun y => V y * v y ^ 2) ν :=
      (continuousV.mul (smoothV.continuous.pow 2)).integrable_of_hasCompactSupport
        compactPotential
    have actual := stable v smoothV compactV supportV
    change 0 ≤ ∫ y, normGradSqFun h v y - V y * v y ^ 2 ∂ν at actual
    rw [integral_sub gradIntegrable potentialIntegrable] at actual
    have kato : (∫ y, normGradSqFun h v y ∂ν) ≤ ∫ y, E y ∂ν := by
      apply integral_mono gradIntegrable integrableE
      intro y
      exact local_isometry_fiber_kato g h localF isometric smooth compact positiveδ y
    rw [integralE] at kato
    exact (sub_nonneg.mp actual).trans kato
  have limit := regularizedSqrt_integral_limit (μ := ν) smoothS.continuous compactS nonnegativeS
    continuousV
  have bound : (∫ y, V y * S y ∂ν) ≤ ∫ x, normGradSqFun g u x ∂μ :=
    le_of_tendsto limit (Eventually.of_forall (fun n => inequality (1 / ((n:ℝ) + 1))
      (by positivity)))
  have potentialContinuous : Continuous (fun x => V (F x) * u x ^ 2) :=
    (continuousV.comp localF.isLocalHomeomorph.continuous).mul (smooth.continuous.pow 2)
  have potentialCompact : HasCompactSupport (fun x => V (F x) * u x ^ 2) :=
    squareCompact.mul_left
  have potentialIntegral := localDiffeomorphFiberSum_continuous_integral g h localF isometric
    potentialContinuous potentialCompact
  have fiberPotential : localDiffeomorphFiberSum F (fun x => V (F x) * u x ^ 2) =
      (fun y => V y * S y) := by
    funext y
    exact localDiffeomorphFiberSum_mul_base F (fun x => u x ^ 2) V y
  rw [fiberPotential] at potentialIntegral
  rw [potentialIntegral] at bound
  change 0 ≤ ∫ x, normGradSqFun g u x - V (F x) * u x ^ 2 ∂μ
  rw [integral_sub integrableEnergy
    (potentialContinuous.integrable_of_hasCompactSupport potentialCompact)]
  exact sub_nonneg.mpr bound

end LocalLift

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance almostFlatChartOpensSigmaCompact (S : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace S := by
  let : LocallyCompactSpace S := S.isOpen.locallyCompactSpace
  infer_instance

/-- Weight-`c` stability of the surface on `U` gives planar weight-`c`
stability of the strip metric `dt² + J² ds²` on every open `S` with
`Φ(S) ⊆ U`, for a local diffeomorphism `Φ` with that pullback metric. No
injectivity of `Φ` is assumed. -/
theorem almost_flat_chart_stability (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {c : ℝ}
    {U : Set M}
    (stable : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2 * c * surfaceGaussianCurvature g x) f)
    {Φ : ℂ → M} {W : Set ℂ} (openW : IsOpen W)
    (localΦ : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ W)
    {J : ℂ → ℝ} (smoothJ : ContDiff ℝ ∞ J) (positiveJ : ∀ z, 0 < J z)
    (pullback : ∀ z ∈ W, pullbackMetricCoefficients g Φ z = polarDiagonalBilinear J z)
    {S : Set ℂ} (openS : IsOpen S) (inside : S ⊆ W) (into : Φ '' S ⊆ U) :
    ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ S →
      0 ≤ planarMetricJacobiEnergy (polarDiagonalBilinear J)
        (fun z => c * almostFlatPotential J z) f := by
  intro f smoothF compactF supportF
  obtain ⟨h, coefficients⟩ := exists_planar_metric_of_coefficients (polarDiagonalBilinear J)
    (polarDiagonalBilinear_smooth smoothJ) (polarDiagonalBilinear_symmetric J)
    (fun z v hv => polarDiagonalBilinear_positive z (positiveJ z) v hv)
  let SO : TopologicalSpace.Opens ℂ := ⟨S, openS⟩
  have localS : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ SO :=
    fun x => localΦ ⟨x, inside x.property⟩
  have derivative (x : SO) :
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun z : SO => Φ z) x = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (x:ℂ) := by
    have chain := mfderiv_comp x ((localS x).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)).mdifferentiableAt (by simp))
    rw [mfderiv_subtype_val] at chain
    exact chain.trans (by ext v; rfl)
  have same (x : SO) (v w : TangentSpace 𝓘(ℝ,ℂ) x) :
      (h.restrictOpen SO).inner x v w = g.inner (Φ x)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun z : SO => Φ z) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun z : SO => Φ z) x w) := by
    rw [derivative, SmoothRiemannianMetric.restrictOpen_inner]
    exact (coefficients x v w).trans (congrArg (fun B => B v w)
      (pullback x (inside x.property))).symm
  have continuousV : Continuous (fun x => -2 * c * surfaceGaussianCurvature g x) :=
    continuous_const.mul (surfaceGaussianCurvature_continuous g)
  have mapsInto : (fun z : SO => Φ z) '' tsupport (f ∘ (Subtype.val : SO → ℂ)) ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    exact into ⟨x, x.property, rfl⟩
  have inequality := almost_flat_local_isometry_stability (h.restrictOpen SO) g
    (isLocalDiffeomorph_restrict_open SO localS) same continuousV stable
    (smoothF.contMDiff.comp (contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)))
    (compactSupport_restrict_to_containing_open SO compactF supportF) mapsInto
  change 0 ≤ intrinsicJacobiEnergy (h.restrictOpen SO)
    (((fun x => -2 * c * surfaceGaussianCurvature g x) ∘ Φ) ∘ Subtype.val)
    (f ∘ Subtype.val) at inequality
  rw [intrinsicJacobiEnergy_restrictOpen h SO _ smoothF.contMDiff supportF,
    ← planarMetricJacobiEnergy_eq_intrinsic] at inequality
  have equalEnergy : planarMetricJacobiEnergy (planarMetricCoefficients h)
      ((fun x => -2 * c * surfaceGaussianCurvature g x) ∘ Φ) f =
      planarMetricJacobiEnergy (polarDiagonalBilinear J)
        (fun z => c * almostFlatPotential J z) f := by
    apply planarMetricJacobiEnergy_congr_on_support
    · intro z _
      ext v w
      exact coefficients z v w
    · intro z hz
      have hzW : z ∈ W := inside (supportF hz)
      have curvature := local_diffeomorph_gaussian_curvature g (localΦ ⟨z, hzW⟩)
      have germ : pullbackMetricCoefficients g Φ =ᶠ[𝓝 z] polarDiagonalBilinear J :=
        Filter.eventually_of_mem (openW.mem_nhds hzW) (fun y hy => pullback y hy)
      rw [coefficientSectional_germ germ] at curvature
      simp only [Function.comp_apply, almostFlatPotential]
      rw [← curvature]
      ring
  rwa [equalEnergy] at inequality

end Chart

/-- A density smooth and positive on an open set agrees, on an open
neighbourhood of a compact subset, with a density smooth and positive on `ℂ`. -/
theorem almost_flat_density_extension {J : ℂ → ℝ} {W : Set ℂ} (openW : IsOpen W)
    (smooth : ContDiffOn ℝ ∞ J W) (positive : ∀ z ∈ W, 0 < J z) {K : Set ℂ}
    (compactK : IsCompact K) (inside : K ⊆ W) :
    ∃ J' : ℂ → ℝ, ContDiff ℝ ∞ J' ∧ (∀ z, 0 < J' z) ∧
      ∃ W' : Set ℂ, IsOpen W' ∧ K ⊆ W' ∧ W' ⊆ W ∧ Set.EqOn J' J W' := by
  obtain ⟨V₁, open₁, KV₁, closure₁, compact₁⟩ :=
    exists_open_between_and_isCompact_closure compactK openW inside
  obtain ⟨V₂, open₂, V₁V₂, closure₂, -⟩ :=
    exists_open_between_and_isCompact_closure compact₁ openW closure₁
  obtain ⟨χ, smoothχ, rangeχ, supportχ, oneχ⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) open₂ isClosed_closure V₁V₂
  have tsupp : tsupport χ ⊆ W := by
    rw [tsupport, supportχ]
    exact closure₂
  refine ⟨fun z => χ z * J z + (1 - χ z), ?_, ?_, V₁, open₁, KV₁,
    subset_closure.trans closure₁, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ W
    · exact (smoothχ.contDiffAt.mul (smooth.contDiffAt (openW.mem_nhds hz))).add
        (contDiffAt_const.sub smoothχ.contDiffAt)
    · have hz' : z ∉ tsupport χ := fun h => hz (tsupp h)
      have zero : χ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hz'
      have eq : (fun z => χ z * J z + (1 - χ z)) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
        filter_upwards [zero] with y hy
        rw [hy]
        ring
      exact contDiffAt_const.congr_of_eventuallyEq eq
  · intro z
    show 0 < χ z * J z + (1 - χ z)
    have r : χ z ∈ Icc (0 : ℝ) 1 := rangeχ ⟨z, rfl⟩
    by_cases hz : z ∈ W
    · have pz := positive z hz
      rcases lt_or_ge (χ z) 1 with small | large
      · have := mul_nonneg r.1 pz.le
        linarith
      · have one : χ z = 1 := le_antisymm r.2 large
        rw [one]
        linarith
    · have zero : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (tsupp h))
      simp [zero]
  · intro z hz
    have one : χ z = 1 := (oneχ z).mp (subset_closure hz)
    simp [one]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_local_isometry_stability
#print axioms TwoAxisHelicoid.almost_flat_chart_stability
#print axioms TwoAxisHelicoid.almost_flat_density_extension
