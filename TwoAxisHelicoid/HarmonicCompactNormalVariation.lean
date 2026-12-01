import TwoAxisHelicoid.HarmonicPatchAreaVariation

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Filter InnerProductSpace
open scoped ContDiff Topology

/-- A compactly supported normal field extends smoothly by zero even
when the immersion is regular only near its support. The normal is the
actual cross-product normal of the harmonic chart. -/
theorem harmonic_compact_normal_field_smooth {X : ℂ → Fin 3 → ℝ}
    {U : Set ℂ}
    (harmonic : ∀ z∈U, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z∈U, ConformalCoordinateDerivatives X z)
    (regular : ∀ z∈U, Function.Injective (fderiv ℝ X z))
    {v : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ v)
    (inside : tsupport (scalarComplexLift v)⊆U) :
    ContDiff ℝ ∞ (fun z => scalarComplexLift v z • harmonicChartNormal X z) := by
  have smoothV : ContDiff ℝ ∞ (scalarComplexLift v) :=
    smooth.comp Complex.equivRealProdCLM.contDiff
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z∈tsupport (scalarComplexLift v)
  · have analytic : AnalyticAt ℝ X z :=
      analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harmonic z (inside hz) j)
    exact smoothV.contDiffAt.smul
      (harmonicChartNormal_data analytic (conformal z (inside hz)) (regular z (inside hz))).1.contDiffAt
  · have germ : (fun w => scalarComplexLift v w • harmonicChartNormal X w) =ᶠ[𝓝 z]
        fun _ => (0 : Fin 3 → ℝ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
      simp only [hw,Pi.zero_apply,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq germ

/-- The actual spatial displacement has no support outside that of
the chosen scalar test. -/
theorem harmonic_compact_normal_field_support (X : ℂ → Fin 3 → ℝ) (v : ℝ × ℝ → ℝ) :
    tsupport (fun z => scalarComplexLift v z • harmonicChartNormal X z)⊆
      tsupport (scalarComplexLift v) :=
  tsupport_smul_subset_left _ _

/-- The entire deformed map agrees locally with the original off the
support. This controls the actual area density, including its derivatives. -/
theorem harmonic_normal_variation_density_off_support
    (X : ℂ → Fin 3 → ℝ) (v : ℝ × ℝ → ℝ) {z : ℂ}
    (outside : z∉tsupport (scalarComplexLift v)) (s : ℝ) :
    harmonicPlaneVariationDensity X v s z=coordinateAreaDensity X z := by
  apply coordinateAreaDensity_congr_local
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp outside] with w hw
  simp only [hw,Pi.zero_apply,zero_smul,smul_zero,add_zero]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.harmonic_compact_normal_field_smooth
#print axioms TwoAxisHelicoid.harmonic_normal_variation_density_off_support
