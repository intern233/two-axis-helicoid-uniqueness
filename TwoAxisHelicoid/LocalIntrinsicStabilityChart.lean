import TwoAxisHelicoid.PlanarJacobiPartialChart

/-!
# Transport of local stability to coordinates

CM II §2 produces `½`-stable *subdomains* `Ω_j` of the surface (Lemma 2.6 / 2.15), while
Lemma 3.1 is computed in exponential coordinates. This module transports stability of an open
set `Ω ⊆ M` (`0 ≤ ∫ |∇f|² - V f²` for smooth tests `f` supported in `Ω`) to stability of the
coordinate inequality for planar tests supported in a chart domain `U` with `Φ(U) ⊆ Ω`
(`intrinsic_local_stability_partial_coordinate`).

* `intrinsic_jacobi_local_stability_restrictOpen`: stability of `Ω` gives stability of every
  open submanifold `W ⊆ Ω` (tests on `W` are extended by zero; their support stays in `W`).
* the chart step reuses `intrinsic_jacobi_stability_pullback`, `partialChartMetric_inner`,
  `intrinsicJacobiEnergy_restrictOpen` and `planarMetricJacobiEnergy_eq_intrinsic`.

These follow the proof pattern of `intrinsic_jacobi_stability_restrictOpen` and
`intrinsic_stability_implies_partial_coordinate_stability`, with the stability hypothesis
localized to `Ω` (those lemmas assume stability of the whole surface).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance localStabilityOpensSigmaCompact (U : TopologicalSpace.Opens M) :
    SigmaCompactSpace U := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact ℂ M
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ,ℂ)
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

private local instance localStabilityComplexOpensSigmaCompact (U : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace U := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

/-- Stability of an open set `Ω` is inherited by every open submanifold `W ⊆ Ω`. -/
theorem intrinsic_jacobi_local_stability_restrictOpen
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Ω W : TopologicalSpace.Opens M) (inside : W ≤ Ω)
    (V : M → ℝ)
    (stable : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ Ω → 0 ≤ intrinsicJacobiEnergy g V f)
    {φ : W → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ) (compact : HasCompactSupport φ) :
    0 ≤ intrinsicJacobiEnergy (g.restrictOpen W) (V ∘ Subtype.val) φ := by
  let f : M → ℝ := (Subtype.val : W → M).extend φ 0
  have smoothF : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f := ContMDiff.extend_zero compact smooth
  have compactF : HasCompactSupport f := compact.extend_zero continuous_subtype_val
  have support : tsupport f ⊆ W :=
    (compact.tsupport_extend_zero_subset continuous_subtype_val).trans
      (Subtype.coe_image_subset _ _)
  have same : f ∘ Subtype.val = φ := Function.extend_comp Subtype.val_injective φ 0
  have inequality := stable f smoothF compactF (support.trans inside)
  rw [← intrinsicJacobiEnergy_restrictOpen g W V smoothF support, same] at inequality
  exact inequality

/-- **Local stability in a partial chart.** If `Ω ⊆ M` is stable and `Φ` maps the open chart
domain `U` into `Ω`, then the coordinate inequality holds for planar tests supported in `U`,
for any planar metric `h` that agrees with the chart metric on `U`. -/
theorem intrinsic_local_stability_partial_coordinate
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (V : M → ℝ) (Ω : TopologicalSpace.Opens M)
    (stable : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ Ω → 0 ≤ intrinsicJacobiEnergy g V f)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {U : TopologicalSpace.Opens ℂ} (within : (U : Set ℂ) ⊆ Φ.source)
    (intoΩ : ∀ z ∈ (U : Set ℂ), Φ z ∈ Ω)
    (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (same : ∀ (x : U) (v w : ℂ), h.inner (x:ℂ) v w =
      g.inner (Φ x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (x:ℂ) v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (x:ℂ) w))
    {u : ℂ → ℝ} (smooth : ContDiff ℝ ∞ u) (compact : HasCompactSupport u)
    (support : tsupport u ⊆ U) :
    0 ≤ planarMetricJacobiEnergy (planarMetricCoefficients h) (V ∘ Φ) u := by
  let W : TopologicalSpace.Opens M := ⟨Φ '' (U : Set ℂ), image_opens_isOpen Φ within⟩
  have inside : W ≤ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact intoΩ z hz
  let Ψ := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ within
  have chart : 0 ≤ intrinsicJacobiEnergy (partialChartMetric g Φ within)
      (fun x : U => V (Φ x)) (u ∘ (Subtype.val : U → ℂ)) :=
    intrinsic_jacobi_stability_pullback (g.restrictOpen W) Ψ (V ∘ Subtype.val)
      (fun _ hs hc => intrinsic_jacobi_local_stability_restrictOpen g Ω W inside V stable hs hc)
      (smooth.contMDiff.comp (contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)))
      (compactSupport_restrict_to_containing_open U compact support)
  have metricEquality : h.restrictOpen U = partialChartMetric g Φ within := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    exact (same x v w).trans (partialChartMetric_inner g Φ within x v w).symm
  rw [← metricEquality] at chart
  rw [planarMetricJacobiEnergy_eq_intrinsic,
    ← intrinsicJacobiEnergy_restrictOpen h U (V ∘ Φ) smooth.contMDiff support]
  exact chart

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.intrinsic_local_stability_partial_coordinate
