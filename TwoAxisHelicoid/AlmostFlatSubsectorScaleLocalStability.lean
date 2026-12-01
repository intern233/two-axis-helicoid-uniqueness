import TwoAxisHelicoid.LocalParametrizationIntrinsicStability
import TwoAxisHelicoid.AlmostFlatSubsectorChart

/-!
CM I §II.1, Package B2 (stability input of Corollary II.1.34): Jacobi
stability assumed only for tests supported in an open set `U` transfers to a
planar local parametrization `F : ℂ → M` (a local diffeomorphism on a disk,
not necessarily injective) whose central disk is mapped into `U`.

The two lemmas are copies-with-modification of
`TwoAxisHelicoid.intrinsic_stability_local_parametrization` and
`TwoAxisHelicoid.intrinsic_weighted_gaussian_stability_local_parametrization`
(`TwoAxisHelicoid/LocalParametrizationIntrinsicStability.lean`, `TwoAxisHelicoid/WeightedStableMass.lean`):
the lift through the local isometry uses Package A's localized lift
`TwoAxisHelicoid.almost_flat_local_isometry_stability` (`TwoAxisHelicoid/AlmostFlatSubsectorChart.lean`)
in place of `intrinsic_jacobi_stability_local_isometry`.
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

section Parametrization

private local instance almostFlatScaleStabilitySigmaCompact (U : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace U := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Stability for tests supported in `U` transfers to a planar local
parametrization whose central disk is mapped into `U`, even when the
parametrization is not injective. -/
theorem almost_flat_scale_local_parametrization_stability
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {V : M → ℝ} (continuousV : Continuous V) {U : Set M}
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f⊆U →
      0 ≤ intrinsicJacobiEnergy g V f)
    {F : ℂ → M} {R : ℝ} (positiveR : 0<R)
    (localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F (ball (0:ℂ) (3*R)))
    (into : ∀ z∈ball (0:ℂ) R,F z∈U)
    {u : ℂ → ℝ} (smooth : ContDiff ℝ ∞ u) (compact : HasCompactSupport u)
    (support : tsupport u⊆ball (0:ℂ) R) :
    0≤planarMetricJacobiEnergy (pullbackMetricCoefficients g F) (V ∘ F) u := by
  let b := pullbackMetricCoefficients g F
  have smoothB : ContDiffOn ℝ ∞ b (ball (0:ℂ) (3*R)) :=
    contDiffOn_pullback_metric_coefficients g isOpen_ball localF.contMDiffOn
  have symmetric (z : ℂ) (_ : z∈ball (0:ℂ) (3*R)) (v w : ℂ) : b z v w=b z w v := g.symm _ _ _
  have positive (z : ℂ) (hz : z∈ball (0:ℂ) (3*R)) (v : ℂ) (hv : v≠0) : 0<b z v v :=
    pullbackMetricCoefficients_pos g ((localF ⟨z,hz⟩).mfderivToContinuousLinearEquiv (by simp)).injective hv
  let c := radialMetricExtension b R
  obtain ⟨h,coefficients⟩ := exists_planar_metric_of_coefficients c
    (radialMetricExtension_smooth positiveR smoothB)
    (radialMetricExtension_symmetric positiveR symmetric)
    (radialMetricExtension_positive positiveR positive)
  let B : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) R,isOpen_ball⟩
  have localB : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F B :=
    fun x => localF ⟨x,ball_subset_ball (by linarith : R≤3*R) x.property⟩
  have derivative (x : B) :
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun z : B => F z) x=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (x:ℂ) := by
    have chain := mfderiv_comp x ((localB x).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)).mdifferentiableAt (by simp))
    rw [mfderiv_subtype_val] at chain
    exact chain.trans (by ext v; rfl)
  have same (x : B) (v w : TangentSpace 𝓘(ℝ,ℂ) x) :
      (h.restrictOpen B).inner x v w=g.inner (F x)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun z : B => F z) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun z : B => F z) x w) := by
    rw [derivative,SmoothRiemannianMetric.restrictOpen_inner]
    exact (coefficients x v w).trans (congrArg (fun A => A v w)
      (radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp x.property).le))
  have intoU : (fun z : B => F z) '' tsupport (u ∘ Subtype.val)⊆U := by
    rintro _ ⟨q,_,rfl⟩
    exact into q q.property
  have inequality := almost_flat_local_isometry_stability (h.restrictOpen B) g
    (isLocalDiffeomorph_restrict_open B localB) same continuousV stable
    (smooth.contMDiff.comp (contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)))
    (compactSupport_restrict_to_containing_open B compact support) intoU
  change 0 ≤ intrinsicJacobiEnergy (h.restrictOpen B) ((V ∘ F) ∘ Subtype.val)
    (u ∘ Subtype.val) at inequality
  rw [intrinsicJacobiEnergy_restrictOpen h B (V ∘ F) smooth.contMDiff support,
    ←planarMetricJacobiEnergy_eq_intrinsic] at inequality
  have equalEnergy : planarMetricJacobiEnergy (planarMetricCoefficients h) (V ∘ F) u=
      planarMetricJacobiEnergy b (V ∘ F) u := by
    apply planarMetricJacobiEnergy_congr_on_support
    · intro z hz
      ext v w
      exact (coefficients z v w).trans (congrArg (fun A => A v w)
        (radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp (support hz)).le))
    · intro z _
      rfl
  rwa [equalEnergy] at inequality

/-- Weighted Gaussian stability for tests supported in `U`, in an arbitrary
local parametrization whose central disk is mapped into `U`. -/
theorem almost_flat_scale_local_weighted_stability
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (c : ℝ) {U : Set M}
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f⊆U →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*c*surfaceGaussianCurvature g x) f)
    {F : ℂ → M} {R : ℝ} (positiveR : 0<R)
    (localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F (ball (0:ℂ) (3*R)))
    (into : ∀ z∈ball (0:ℂ) R,F z∈U)
    {u : ℂ → ℝ} (smooth : ContDiff ℝ ∞ u) (compact : HasCompactSupport u)
    (support : tsupport u⊆ball (0:ℂ) R) :
    0≤planarMetricJacobiEnergy (pullbackMetricCoefficients g F)
      (fun z => c*(-2*coefficientSectional (pullbackMetricCoefficients g F) z 1 Complex.I)) u := by
  have continuousV : Continuous (fun x => -2*c*surfaceGaussianCurvature g x) :=
    continuous_const.mul (surfaceGaussianCurvature_continuous g)
  have inequality := almost_flat_scale_local_parametrization_stability g
    continuousV stable positiveR localF into smooth compact support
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

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_scale_local_parametrization_stability
#print axioms TwoAxisHelicoid.almost_flat_scale_local_weighted_stability
