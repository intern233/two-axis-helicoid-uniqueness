import TwoAxisHelicoid.LocalDiffeomorphContinuousIntegral

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [T2Space N]

theorem localDiffeomorphFiberSum_ge_term {F : M → N} (localF : IsLocalHomeomorph F)
    {u : M → ℝ} (compact : HasCompactSupport u) (nonnegative : ∀ x,0≤u x) (x : M) :
    u x≤localDiffeomorphFiberSum F u (F x) := by
  classical
  have estimate := single_le_finsum x (localDiffeomorphFiberSum_finite localF compact (F x))
    (fun y => by split_ifs <;> simp_all)
  simpa [localDiffeomorphFiberSum] using estimate

variable [ChartedSpace ℂ M] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ N] [T2Space M] [SigmaCompactSpace M] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A compact source weight that covers every target point with weight
at least one bounds the actual target mass by the source mass. All
sheets are counted, so the statement needs no injectivity. -/
theorem local_isometry_mass_domination
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    {F : M → N} (localF : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F)
    (isometric : ∀ x,∀ v w : TangentSpace 𝓘(ℝ,ℂ) x,g.inner x v w=
      h.inner (F x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F x v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F x w))
    {V : N → ℝ} (continuousV : Continuous V) (nonnegativeV : ∀ y,0≤V y)
    {u : M → ℝ} (continuousU : Continuous u) (compact : HasCompactSupport u)
    (nonnegativeU : ∀ x,0≤u x) {A : Set N} (measurableA : MeasurableSet A)
    (covered : ∀ y∈A,∃ x,F x=y ∧ 1≤u x) :
    (∫ y in A,V y ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) h)≤
      ∫ x,V (F x)*u x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g := by
  classical
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
  let ν := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) h
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
  let S := localDiffeomorphFiberSum F u
  have continuousS := localDiffeomorphFiberSum_continuous localF continuousU compact
  have compactS := localDiffeomorphFiberSum_compact localF.isLocalHomeomorph.continuous compact
  have nonnegativeS (y : N) : 0≤S y := localDiffeomorphFiberSum_nonnegative F nonnegativeU y
  have weightCompact : HasCompactSupport (fun y => V y*S y) :=
    HasCompactSupport.mul_left (f := V) compactS
  have weightIntegrable : Integrable (fun y => V y*S y) ν :=
    (continuousV.mul continuousS).integrable_of_hasCompactSupport weightCompact
  have below (y : N) : A.indicator V y≤V y*S y := by
    by_cases inside : y∈A
    · rw [indicator_of_mem inside]
      obtain ⟨x,equal,weight⟩ := covered y inside
      have ge := localDiffeomorphFiberSum_ge_term localF.isLocalHomeomorph compact nonnegativeU x
      rw [equal] at ge
      exact le_mul_of_one_le_right (nonnegativeV y) (weight.trans ge)
    · rw [indicator_of_notMem inside]
      exact mul_nonneg (nonnegativeV y) (nonnegativeS y)
  have indicatorIntegrable : Integrable (A.indicator V) ν :=
    weightIntegrable.mono' (continuousV.aestronglyMeasurable.indicator measurableA)
      (Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs,abs_of_nonneg (indicator_nonneg (fun y _ => nonnegativeV y) y)]
        exact below y))
  have estimate := integral_mono indicatorIntegrable weightIntegrable below
  rw [integral_indicator measurableA] at estimate
  have inputCompact : HasCompactSupport (fun x => V (F x)*u x) :=
    HasCompactSupport.mul_left (f := V ∘ F) compact
  have inputContinuous : Continuous (fun x => V (F x)*u x) :=
    (continuousV.comp localF.isLocalHomeomorph.continuous).mul continuousU
  have actual := localDiffeomorphFiberSum_continuous_integral g h localF isometric
    inputContinuous inputCompact
  have same : localDiffeomorphFiberSum F (fun x => V (F x)*u x)=(fun y => V y*S y) := by
    funext y
    exact localDiffeomorphFiberSum_mul_base F u V y
  rw [same] at actual
  exact estimate.trans_eq actual

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.local_isometry_mass_domination
