import TwoAxisHelicoid.LocalIsometryFiberKato
import TwoAxisHelicoid.LocalDiffeomorphContinuousIntegral
import TwoAxisHelicoid.RegularizedSqrtIntegral

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ℂ M] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Intrinsic Jacobi stability lifts through every actual smooth local
isometry. No global injectivity, properness, finite multiplicity or
covering hypothesis is required. Finite compact-support branches,+regularized Kato tests and dominated convergence prove the lift. -/
theorem intrinsic_jacobi_stability_local_isometry
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    {F : M → N} (localF : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F)
    (isometric : ∀ x,∀ v w : TangentSpace 𝓘(ℝ,ℂ) x,g.inner x v w=
      h.inner (F x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F x v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F x w))
    {V : N → ℝ} (continuousV : Continuous V)
    (stable : ∀ v : N → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ v → HasCompactSupport v →
      0 ≤ intrinsicJacobiEnergy h V v)
    {u : M → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u)
    (compact : HasCompactSupport u) :
    0 ≤ intrinsicJacobiEnergy g (V ∘ F) u := by
  classical
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
  let ν := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) h
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
  let S := localDiffeomorphFiberSum F (fun x => u x^2)
  let E := localDiffeomorphFiberSum F (normGradSqFun g u)
  have squareSmooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun x => u x^2) := by
    convert smooth.mul smooth using 1
    funext x
    exact pow_two _
  have squareCompact : HasCompactSupport (fun x => u x^2) :=
    compact.comp_left (g := fun a : ℝ => a^2) (by norm_num)
  have smoothS := localDiffeomorphFiberSum_smooth localF squareSmooth squareCompact
  have compactS := localDiffeomorphFiberSum_compact localF.isLocalHomeomorph.continuous squareCompact
  have nonnegativeS (y : N) : 0≤S y :=
    localDiffeomorphFiberSum_nonnegative F (fun x => sq_nonneg (u x)) y
  have smoothEnergy := normGradSqFun_contMDiff g smooth
  have compactEnergy := normGradSqFun_compact g compact
  have integrableEnergy : Integrable (normGradSqFun g u) μ :=
    smoothEnergy.continuous.integrable_of_hasCompactSupport compactEnergy
  have integralE : (∫ y,E y ∂ν)=∫ x,normGradSqFun g u x ∂μ :=
    localDiffeomorphFiberSum_continuous_integral g h localF isometric smoothEnergy.continuous compactEnergy
  have integrableE : Integrable E ν :=
    (localDiffeomorphFiberSum_continuous localF smoothEnergy.continuous compactEnergy).integrable_of_hasCompactSupport
      (localDiffeomorphFiberSum_compact localF.isLocalHomeomorph.continuous compactEnergy)
  have inequality (δ : ℝ) (positiveδ : 0<δ) :
      (∫ y,V y*(regularizedSqrt δ (S y))^2 ∂ν)≤∫ x,normGradSqFun g u x ∂μ := by
    let v : N → ℝ := fun y => regularizedSqrt δ (S y)
    have smoothV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ v :=
      regularizedSqrt_smooth smoothS nonnegativeS positiveδ
    have compactV : HasCompactSupport v := regularizedSqrt_compact compactS positiveδ.le
    have gradIntegrable : Integrable (normGradSqFun h v) ν :=
      (normGradSqFun_continuous h smoothV).integrable_of_hasCompactSupport (normGradSqFun_compact h compactV)
    have compactV2 : HasCompactSupport (fun y => v y^2) :=
      compactV.comp_left (g := fun a : ℝ => a^2) (show (0:ℝ)^2=0 by norm_num)
    have compactPotential : HasCompactSupport (fun y => V y*v y^2) :=
      HasCompactSupport.mul_left (f := V) compactV2
    have potentialIntegrable : Integrable (fun y => V y*v y^2) ν :=
      (continuousV.mul (smoothV.continuous.pow 2)).integrable_of_hasCompactSupport compactPotential
    have actual := stable v smoothV compactV
    change 0≤∫ y,normGradSqFun h v y-V y*v y^2 ∂ν at actual
    rw [integral_sub gradIntegrable potentialIntegrable] at actual
    have kato : (∫ y,normGradSqFun h v y ∂ν)≤∫ y,E y ∂ν := by
      apply integral_mono gradIntegrable integrableE
      intro y
      exact local_isometry_fiber_kato g h localF isometric smooth compact positiveδ y
    rw [integralE] at kato
    exact (sub_nonneg.mp actual).trans kato
  have limit := regularizedSqrt_integral_limit (μ := ν) smoothS.continuous compactS nonnegativeS continuousV
  have bound : (∫ y,V y*S y ∂ν)≤∫ x,normGradSqFun g u x ∂μ :=
    le_of_tendsto limit (Eventually.of_forall (fun n => inequality (1/((n:ℝ)+1)) (by positivity)))
  have potentialContinuous : Continuous (fun x => V (F x)*u x^2) :=
    (continuousV.comp localF.isLocalHomeomorph.continuous).mul (smooth.continuous.pow 2)
  have potentialCompact : HasCompactSupport (fun x => V (F x)*u x^2) := squareCompact.mul_left
  have potentialIntegral := localDiffeomorphFiberSum_continuous_integral g h localF isometric
    potentialContinuous potentialCompact
  have fiberPotential : localDiffeomorphFiberSum F (fun x => V (F x)*u x^2)=(fun y => V y*S y) := by
    funext y
    exact localDiffeomorphFiberSum_mul_base F (fun x => u x^2) V y
  rw [fiberPotential] at potentialIntegral
  rw [potentialIntegral] at bound
  change 0≤∫ x,normGradSqFun g u x-V (F x)*u x^2 ∂μ
  rw [integral_sub integrableEnergy (potentialContinuous.integrable_of_hasCompactSupport potentialCompact)]
  exact sub_nonneg.mpr bound

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.intrinsic_jacobi_stability_local_isometry
