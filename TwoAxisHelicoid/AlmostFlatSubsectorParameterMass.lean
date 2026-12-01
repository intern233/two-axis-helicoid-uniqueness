import TwoAxisHelicoid.AlmostFlatSubsectorParameterBall
import TwoAxisHelicoid.PlanarOpenMetricIntegral
import TwoAxisHelicoid.AlmostFlatSubsectorEnergy

/-!
# CM I §II.1, step T6 (A6): intrinsic curvature mass versus the coordinate integral

The bridge between the two ways CM's proof measures total curvature:
* Choi–Schoen (`quantitative_small_mass_curvature_bound`) sees the curvature mass
  `∫_B -2K dvol` of an intrinsic ball `B` of a surface, for its Riemannian volume;
* Lemma II.1.1 and the selection (II.1.25) see the coordinate integral
  `almostFlatTotalCurvature J a b c d = ∫∫ V J dt ds` of a parameter box.

`almost_flat_parameter_box_setIntegral` writes the box total curvature as a set integral, and
`almost_flat_parameter_mass_le` shows that on an open parameter set `N` with the strip metric
the curvature mass of any subset lying over a closed box `[a, b] × [c, d] ⊆ N` is at most the
box total curvature (`V ≥ 0` on the box). The Riemannian volume of `(N, h)` is the coordinate
measure with density `J` (`planar_open_metric_setIntegral`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
  DifferentialGeometry.Geometry.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance almostFlatParameterMassMeasurable (N : TopologicalSpace.Opens ℂ) :
    MeasurableSpace N := borel N
private local instance almostFlatParameterMassBorel (N : TopologicalSpace.Opens ℂ) :
    BorelSpace N := ⟨rfl⟩
private local instance almostFlatParameterMassLocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance almostFlatParameterMassSigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by infer_instance

/-- The box total curvature as a coordinate set integral. -/
theorem almost_flat_parameter_box_setIntegral {J : ℂ → ℝ} (smoothJ : ContDiff ℝ ∞ J)
    (positiveJ : ∀ z, 0 < J z) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ z in Icc a b ×ℂ Icc c d, almostFlatPotential J z * J z) =
      almostFlatTotalCurvature J a b c d := by
  have closedQ : IsClosed (Icc a b ×ℂ Icc c d) := isClosed_Icc.reProdIm isClosed_Icc
  have compactQ : IsCompact (Icc a b ×ℂ Icc c d) := isCompact_Icc.reProdIm isCompact_Icc
  have continuousF : Continuous (fun z => almostFlatPotential J z * J z) :=
    (almost_flat_potential_smooth smoothJ positiveJ).continuous.mul smoothJ.continuous
  rw [← integral_indicator closedQ.measurableSet,
    almost_flat_integral_eq_iterated hab hcd
      ((continuousF.continuousOn.integrableOn_compact compactQ).indicator closedQ.measurableSet)
      (fun z hz => indicator_of_notMem hz _)]
  unfold almostFlatTotalCurvature
  apply intervalIntegral.integral_congr
  intro t ht
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hab] at ht
  rw [uIcc_of_le hcd] at hs
  have member : polarParameterCLM (t, s) ∈ Icc a b ×ℂ Icc c d := by
    rw [Complex.mem_reProdIm, polarParameterCLM_re, polarParameterCLM_im]
    exact ⟨ht, hs⟩
  simp only [indicator_of_mem member]

/-- **Bridge (A6).** On an open parameter set `N` with the strip metric, the curvature mass
`∫_B -2K dvol` of any subset `B` lying over a closed box `[a, b] × [c, d] ⊆ N` on which
`V ≥ 0` is at most the coordinate total curvature `∫∫ V J` of the box. -/
theorem almost_flat_parameter_mass_le {J : ℂ → ℝ} (smoothJ : ContDiff ℝ ∞ J)
    (positiveJ : ∀ z, 0 < J z) (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (coefficients : ∀ z v w, h.inner z v w = polarDiagonalBilinear J z v w)
    (N : TopologicalSpace.Opens ℂ) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (boxInside : Icc a b ×ℂ Icc c d ⊆ N)
    (nonneg : ∀ z ∈ Icc a b ×ℂ Icc c d, 0 ≤ almostFlatPotential J z)
    {B : Set N} (inBox : ∀ q ∈ B, (q : ℂ) ∈ Icc a b ×ℂ Icc c d) :
    (∫ q in B, -2 * surfaceGaussianCurvature (h.restrictOpen N) q
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) (h.restrictOpen N)) ≤
      almostFlatTotalCurvature J a b c d := by
  have closedQ : IsClosed (Icc a b ×ℂ Icc c d) := isClosed_Icc.reProdIm isClosed_Icc
  have potential (q : N) :
      -2 * surfaceGaussianCurvature (h.restrictOpen N) q = almostFlatPotential J q := by
    rw [almost_flat_parameter_gaussian h coefficients N q]
    ring
  have closedK : IsClosed ((Subtype.val : N → ℂ) ⁻¹' (Icc a b ×ℂ Icc c d)) :=
    closedQ.preimage continuous_subtype_val
  have measurableK := closedK.measurableSet
  have compactK : IsCompact ((Subtype.val : N → ℂ) ⁻¹' (Icc a b ×ℂ Icc c d)) := by
    rw [Subtype.isCompact_iff]
    have image : (Subtype.val '' ((Subtype.val : N → ℂ) ⁻¹' (Icc a b ×ℂ Icc c d))) =
        Icc a b ×ℂ Icc c d := by
      ext w
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · intro hw
        exact ⟨⟨w, boxInside hw⟩, hw, rfl⟩
    rw [image]
    exact isCompact_Icc.reProdIm isCompact_Icc
  have finite := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := N)
    (h.restrictOpen N)
  have continuousK : Continuous (fun q : N => -2 * surfaceGaussianCurvature (h.restrictOpen N) q) :=
    continuous_const.mul (surfaceGaussianCurvature_continuous _)
  have integrable : IntegrableOn (fun q : N => -2 * surfaceGaussianCurvature (h.restrictOpen N) q)
      ((Subtype.val : N → ℂ) ⁻¹' (Icc a b ×ℂ Icc c d))
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) (h.restrictOpen N)) :=
    continuousK.continuousOn.integrableOn_compact compactK
  have mono := setIntegral_mono_set integrable
    (by
      filter_upwards [ae_restrict_mem measurableK] with q hq
      rw [potential q]
      exact nonneg _ hq)
    (show B ⊆ (Subtype.val : N → ℂ) ⁻¹' (Icc a b ×ℂ Icc c d) from inBox).eventuallyLE
  refine mono.trans (le_of_eq ?_)
  rw [setIntegral_congr_fun measurableK (fun q _ => potential q),
    planar_open_metric_setIntegral N (h.restrictOpen N) h
      (fun _ _ _ => rfl)
      (almostFlatPotential J) closedQ.measurableSet boxInside,
    almost_flat_parameter_coefficients h coefficients,
    ← almost_flat_parameter_box_setIntegral smoothJ positiveJ hab hcd]
  apply setIntegral_congr_fun closedQ.measurableSet
  intro z _
  simp only
  rw [almost_flat_area_density (positiveJ z), mul_comm]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_parameter_box_setIntegral
#print axioms TwoAxisHelicoid.almost_flat_parameter_mass_le
