import TwoAxisHelicoid.ExponentialLocalStability
import TwoAxisHelicoid.HalfStableNormalGraphDomain
import TwoAxisHelicoid.GaussianCurvatureNaturality

/-!
# From CM II Lemma 2.6 to the exponential chart

Two pieces of bookkeeping that connect CM II Lemma 2.6 (proved in a conformal harmonic
parametrization, `positive_normal_graph_domain_half_stable`) with the Gauss-coordinate
form of CM II Lemma 3.1 (`HalfStableDecomposition`):

* `positive_normal_graph_chart_local_half_stable`: if a partial chart `Φ : ℂ → M` of an
  abstract surface `(M, g)` is isometric to the conformal harmonic parametrization `U` on an
  open `N` (the chart expression of an isometric immersion), and a positive small solution of
  the minimal normal-graph equation exists over `N`, then the open set `Φ(N) ⊆ M` is
  `½`-stable: `0 ≤ ∫ |∇f|² - (-K) f²` for every smooth test `f` supported in `Φ(N)`.
* `exponential_radial_extension_curvature_bounds`: intrinsic bounds `0 ≤ -2K ≤ κ` on
  `exp_p(D_R)` give the same bounds for the curvature of the radial extension of the
  exponential metric on `D_R` (the `curvature` hypothesis of Lemma 3.1).

`exponential_lemma_two_six_stable` combines the first with
`exponential_local_stability_coordinates`: it is the `stable` field of
`HalfStableDecomposition` with `U = D_R ∩ exp_p⁻¹(Φ(N))`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance surfaceTransferOpensSigmaCompact (W : TopologicalSpace.Opens M) :
    SigmaCompactSpace W := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact ℂ M
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ,ℂ)
  let : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  infer_instance

private local instance surfaceTransferComplexOpensSigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by
  let : LocallyCompactSpace N := N.isOpen.locallyCompactSpace
  infer_instance

/-- **CM II Lemma 2.6 on the abstract surface.** A positive small solution of the minimal
normal-graph equation over a conformal harmonic parametrization that is isometric to a partial
chart `Φ` of `(M, g)` makes `Φ(N)` `½`-stable for `g`. -/
theorem positive_normal_graph_chart_local_half_stable
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (N : TopologicalSpace.Opens ℂ) (within : (N : Set ℂ) ⊆ Φ.source)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)} (smooth : ContDiffOn ℝ ∞ U N)
    (harmonic : ∀ z ∈ N, HarmonicAt U z)
    (conformal : ∀ z ∈ N, ⟪fderiv ℝ U z 1, fderiv ℝ U z I⟫ = 0 ∧
      ‖fderiv ℝ U z 1‖ = ‖fderiv ℝ U z I‖)
    (regular : ∀ z ∈ N, Function.Injective (fderiv ℝ U z))
    (isometric : ∀ z ∈ N, ∀ v w : ℂ,
      g.inner (Φ z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z w) =
        ⟪fderiv ℝ U z v, fderiv ℝ U z w⟫)
    {u : ℂ → ℝ} (smoothU : ContDiffOn ℝ ∞ u N) (positiveU : ∀ z ∈ N, 0 < u z)
    (small : ∀ z ∈ N, |u z| * Real.sqrt (jacobiPotentialDensity (surfaceCartesianEquiv ∘ U) z /
        normalGraphChartMetric (surfaceCartesianEquiv ∘ U) z) +
      Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) /
        normalGraphChartMetric (surfaceCartesianEquiv ∘ U) z) ≤ 1 / 100)
    (minimal : ∀ z ∈ N, coordinateMeanCurvature (fun w => (surfaceCartesianEquiv ∘ U) w +
      u w • harmonicChartNormal (surfaceCartesianEquiv ∘ U) w) z = 0)
    {f : M → ℝ} (smoothf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f) (compactf : HasCompactSupport f)
    (supportf : tsupport f ⊆ Φ '' (N : Set ℂ)) :
    0 ≤ intrinsicJacobiEnergy g (fun x => -surfaceGaussianCurvature g x) f := by
  let W : TopologicalSpace.Opens M := ⟨Φ '' (N : Set ℂ), image_opens_isOpen Φ within⟩
  let Ψ := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ within
  have metricEq : euclideanChartMetric N U smooth regular = partialChartMetric g Φ within := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v w
    exact (euclideanChartMetric_inner N U smooth regular q v w).trans
      ((isometric q q.property v w).symm.trans (partialChartMetric_inner g Φ within q v w).symm)
  have supportW : tsupport f ⊆ W := supportf
  have compactRestrict : HasCompactSupport (f ∘ (Subtype.val : W → M)) := by
    have compactPreimage : IsCompact ((Subtype.val : W → M) ⁻¹' tsupport f) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' compactf
        (by simpa only [Subtype.range_coe] using supportW)
    apply HasCompactSupport.of_support_subset_isCompact compactPreimage
    intro x hx
    exact subset_closure hx
  have smoothRestrict : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (f ∘ (Subtype.val : W → M)) :=
    smoothf.comp (contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞))
  have smoothChart : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ ((f ∘ (Subtype.val : W → M)) ∘ Ψ) :=
    smoothRestrict.comp Ψ.contMDiff
  have compactChart : HasCompactSupport ((f ∘ (Subtype.val : W → M)) ∘ Ψ) :=
    compactRestrict.comp_homeomorph Ψ.toHomeomorph
  have stable := positive_normal_graph_domain_half_stable N smooth harmonic conformal regular
    smoothU positiveU small minimal smoothChart compactChart
  rw [metricEq] at stable
  have potential : (fun x => -surfaceGaussianCurvature (partialChartMetric g Φ within) x) =
      ((fun x => -surfaceGaussianCurvature g x) ∘ (Subtype.val : W → M)) ∘ Ψ := by
    funext q
    rw [partialChartMetric_gaussian_curvature g Φ within q]
    rfl
  rw [potential] at stable
  have energyChart := intrinsicJacobiEnergy_pullback (g.restrictOpen W) Ψ
    ((fun x => -surfaceGaussianCurvature g x) ∘ (Subtype.val : W → M))
    (f ∘ (Subtype.val : W → M)) smoothRestrict
  have energyRestrict := intrinsicJacobiEnergy_restrictOpen g W
    (fun x => -surfaceGaussianCurvature g x) smoothf supportW
  rw [← energyRestrict, ← energyChart]
  exact stable

omit [SigmaCompactSpace M] in
/-- The intrinsic curvature bounds `0 ≤ -2K ≤ κ` on `exp_p(D_R)` hold for the radial
extension of the exponential metric on `D_R`. -/
theorem exponential_radial_extension_curvature_bounds
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ} (positiveR : 0 < R)
    (domain : ∀ z ∈ ball (0:ℂ) (3 * R), normalFrame g p z ∈ expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v ≤ 0)
    {κ : ℝ} (bound : ∀ z ∈ ball (0:ℂ) R,
      -2 * surfaceGaussianCurvature g (framedExpMap g p z) ≤ κ) :
    ∀ z ∈ ball (0:ℂ) R,
      0 ≤ -2 * coefficientSectional
          (radialMetricExtension (hadamardMetricCoefficients g p) R) z 1 I ∧
        -2 * coefficientSectional
          (radialMetricExtension (hadamardMetricCoefficients g p) R) z 1 I ≤ κ := by
  intro z hz
  have hz3 : z ∈ ball (0:ℂ) (3 * R) := ball_subset_ball (by linarith) hz
  have localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) (ball (0:ℂ) (3 * R)) :=
    (finite_exponential_metric_data g p isOpen_ball domain nonpositive).2.2.2.2
  have isLocal : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) z := localF ⟨z, hz3⟩
  have k : coefficientSectional (hadamardMetricCoefficients g p) z 1 I =
      surfaceGaussianCurvature g (framedExpMap g p z) :=
    local_diffeomorph_gaussian_curvature g isLocal
  have k2 := coefficientSectional_germ (exponential_radial_extension_germ g p positiveR hz) 1 I
  rw [k2, k]
  exact ⟨by linarith [surface_gaussian_nonpositive g nonpositive (framedExpMap g p z)],
    bound z hz⟩

/-- **The `stable` field of `HalfStableDecomposition` from CM II Lemma 2.6**: with the data of
`positive_normal_graph_chart_local_half_stable` on a chart `Φ`, planar tests supported in
`D_R ∩ exp_p⁻¹(Φ(N))` satisfy the `½`-stability inequality of the radially extended
exponential metric. -/
theorem exponential_lemma_two_six_stable
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ} (positiveR : 0 < R)
    (domain : ∀ z ∈ ball (0:ℂ) (3 * R), normalFrame g p z ∈ expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v ≤ 0)
    (injective : InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R)))
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (N : TopologicalSpace.Opens ℂ) (within : (N : Set ℂ) ⊆ Φ.source)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)} (smooth : ContDiffOn ℝ ∞ U N)
    (harmonic : ∀ z ∈ N, HarmonicAt U z)
    (conformal : ∀ z ∈ N, ⟪fderiv ℝ U z 1, fderiv ℝ U z I⟫ = 0 ∧
      ‖fderiv ℝ U z 1‖ = ‖fderiv ℝ U z I‖)
    (regular : ∀ z ∈ N, Function.Injective (fderiv ℝ U z))
    (isometric : ∀ z ∈ N, ∀ v w : ℂ,
      g.inner (Φ z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z w) =
        ⟪fderiv ℝ U z v, fderiv ℝ U z w⟫)
    {u : ℂ → ℝ} (smoothU : ContDiffOn ℝ ∞ u N) (positiveU : ∀ z ∈ N, 0 < u z)
    (small : ∀ z ∈ N, |u z| * Real.sqrt (jacobiPotentialDensity (surfaceCartesianEquiv ∘ U) z /
        normalGraphChartMetric (surfaceCartesianEquiv ∘ U) z) +
      Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) /
        normalGraphChartMetric (surfaceCartesianEquiv ∘ U) z) ≤ 1 / 100)
    (minimal : ∀ z ∈ N, coordinateMeanCurvature (fun w => (surfaceCartesianEquiv ∘ U) w +
      u w • harmonicChartNormal (surfaceCartesianEquiv ∘ U) w) z = 0)
    {v : ℂ → ℝ} (smoothV : ContDiff ℝ ∞ v) (compactV : HasCompactSupport v)
    (supportV : tsupport v ⊆ ball (0:ℂ) R ∩
      framedExpMap g p ⁻¹' (Φ '' (N : Set ℂ))) :
    0 ≤ planarMetricJacobiEnergy (radialMetricExtension (hadamardMetricCoefficients g p) R)
      (fun z => -coefficientSectional
        (radialMetricExtension (hadamardMetricCoefficients g p) R) z 1 I) v :=
  exponential_local_stability_coordinates g p positiveR domain nonpositive injective
    ⟨Φ '' (N : Set ℂ), image_opens_isOpen Φ within⟩
    (fun _ hf hc hs => positive_normal_graph_chart_local_half_stable g Φ N within smooth harmonic
      conformal regular isometric smoothU positiveU small minimal hf hc hs)
    smoothV compactV supportV

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.positive_normal_graph_chart_local_half_stable
#print axioms TwoAxisHelicoid.exponential_radial_extension_curvature_bounds
#print axioms TwoAxisHelicoid.exponential_lemma_two_six_stable
