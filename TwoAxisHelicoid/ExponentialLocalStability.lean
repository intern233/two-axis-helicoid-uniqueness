import TwoAxisHelicoid.LocalIntrinsicStabilityChart
import TwoAxisHelicoid.ExponentialPolarArea
import TwoAxisHelicoid.BallChartIntrinsicStability

/-!
# Local `½`-stability in exponential coordinates

If an open set `Ω` of a nonpositively curved surface is `½`-stable for `|A|² = -2K`
(`0 ≤ ∫ |∇f|² - (-K) f²` for smooth tests supported in `Ω`, the conclusion of CM II Lemma 2.6
for the `Ω_j`), and `exp_p` is injective on `D_{3R}`, then in the exponential coordinates,
globalized by `radialMetricExtension` at radius `R`, the planar inequality holds for every
planar test supported in `D_R ∩ exp_p⁻¹(Ω)` (`exponential_local_stability_coordinates`).

This is the `stable` field of `HalfStableDecomposition` (CM II Lemma 3.1) for the exponential
metric, with `U = D_R ∩ exp_p⁻¹(Ω)`.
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

/-- **Local `½`-stability in exponential coordinates.** -/
theorem exponential_local_stability_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ} (positiveR : 0 < R)
    (domain : ∀ z ∈ ball (0:ℂ) (3 * R), normalFrame g p z ∈ expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v ≤ 0)
    (injective : InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R)))
    (Ω : TopologicalSpace.Opens M)
    (stable : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ Ω → 0 ≤ intrinsicJacobiEnergy g (fun x => -surfaceGaussianCurvature g x) f)
    {u : ℂ → ℝ} (smooth : ContDiff ℝ ∞ u) (compact : HasCompactSupport u)
    (support : tsupport u ⊆ ball (0:ℂ) R ∩ framedExpMap g p ⁻¹' (Ω : Set M)) :
    0 ≤ planarMetricJacobiEnergy (radialMetricExtension (hadamardMetricCoefficients g p) R)
      (fun z => -coefficientSectional
        (radialMetricExtension (hadamardMetricCoefficients g p) R) z 1 I) u := by
  let U₃ : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) (3 * R), isOpen_ball⟩
  have localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) U₃ :=
    (finite_exponential_metric_data g p isOpen_ball domain nonpositive).2.2.2.2
  let Φ := injectiveLocalPartialChart U₃ localF injective
  have hR3 : ball (0:ℂ) R ⊆ ball (0:ℂ) (3 * R) := ball_subset_ball (by linarith)
  obtain ⟨smoothC, symmetricC, positiveC, -, -⟩ :=
    exponential_radial_extension_data g p positiveR domain nonpositive
  obtain ⟨h, hh⟩ := exists_planar_metric_of_coefficients _ smoothC symmetricC positiveC
  have openU : IsOpen (ball (0:ℂ) R ∩ framedExpMap g p ⁻¹' (Ω : Set M)) :=
    (Φ.contMDiffOn_toFun.continuousOn.mono hR3).isOpen_inter_preimage isOpen_ball Ω.isOpen
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) R ∩ framedExpMap g p ⁻¹' (Ω : Set M), openU⟩
  have within : (U : Set ℂ) ⊆ Φ.source := fun z hz => hR3 hz.1
  have intoΩ : ∀ z ∈ (U : Set ℂ), Φ z ∈ Ω := fun z hz => hz.2
  have same : ∀ (x : U) (v w : ℂ), h.inner (x:ℂ) v w =
      g.inner (Φ x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (x:ℂ) v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (x:ℂ) w) := by
    intro x v w
    have inner : ‖(x:ℂ)‖ ≤ R := (mem_ball_zero_iff.mp x.property.1).le
    exact (hh x v w).trans (congrArg (fun B => B v w)
      (radialMetricExtension_eq_on_inner (hadamardMetricCoefficients g p) positiveR inner))
  have inequality := intrinsic_local_stability_partial_coordinate g
    (fun x => -surfaceGaussianCurvature g x) Ω stable Φ within intoΩ h same smooth compact
    support
  have equalEnergy : planarMetricJacobiEnergy (planarMetricCoefficients h)
      ((fun x => -surfaceGaussianCurvature g x) ∘ Φ) u =
      planarMetricJacobiEnergy (radialMetricExtension (hadamardMetricCoefficients g p) R)
        (fun z => -coefficientSectional
          (radialMetricExtension (hadamardMetricCoefficients g p) R) z 1 I) u := by
    apply planarMetricJacobiEnergy_congr_on_support
    · intro z _
      ext v w
      exact hh z v w
    · intro z hz
      have hzR : z ∈ ball (0:ℂ) R := (support hz).1
      have isLocal : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (Φ : ℂ → M) z :=
        ⟨Φ, hR3 hzR, fun _ _ => rfl⟩
      have k := local_diffeomorph_gaussian_curvature g isLocal
      have k2 := coefficientSectional_germ (exponential_radial_extension_germ g p positiveR hzR) 1 I
      exact (congrArg Neg.neg k).symm.trans (congrArg Neg.neg k2).symm
  rwa [equalEnergy] at inequality

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.exponential_local_stability_coordinates
