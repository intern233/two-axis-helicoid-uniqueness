import TwoAxisHelicoid.PaperSpinFourierSmoothParametricFamily
import TwoAxisHelicoid.PaperSpinBeltramiPlaneHomeomorphism

noncomputable section
namespace TwoAxisHelicoid.Paper
open UnitAddTorus Set Filter Topology
open scoped ContDiff

def spinTorusAmbientScreen (i : Fin 2) (F : SpinTorusFamilyInput → ℂ) (v : SpinTorusFamilyInput) : ℂ :=
  F v - ((2*(Real.pi : ℂ))^2)⁻¹*spinTorusAmbientPartial i (spinTorusAmbientPartial i F) v

theorem spinTorusAmbientScreen_smooth {F : SpinTorusFamilyInput → ℂ} (hF : ContDiff ℝ ∞ F) (i : Fin 2) :
    ContDiff ℝ ∞ (spinTorusAmbientScreen i F) :=
  hF.sub (contDiff_const.mul (spinTorusAmbientPartial_smooth (spinTorusAmbientPartial_smooth hF i) i))

def spinSmoothFamilyCoefficients {F : SpinTorusFamilyInput → ℂ} (hF : ContDiff ℝ ∞ F) (p : ℝ) : SpinWienerSeries :=
  spinTorusResolvent (spinTorusRestrict (spinTorusAmbientScreen_smooth (spinTorusAmbientScreen_smooth hF 0) 1).continuous p)

theorem spinSmoothFamilyCoefficients_continuous {F : SpinTorusFamilyInput → ℂ} (hF : ContDiff ℝ ∞ F) :
    Continuous (spinSmoothFamilyCoefficients hF) :=
  spinTorusResolvent.continuous.comp (spinTorusRestrict_continuous _)

theorem spinSmoothFamilyCoefficients_apply {F : SpinTorusFamilyInput → ℂ} (hF : ContDiff ℝ ∞ F) (p : ℝ)
    (k : SpinFourierFrequency) :
    spinSmoothFamilyCoefficients hF p k = spinTorusCoeff k (spinTorusRestrict hF.continuous p) := by
  exact spinTorusScreened_coefficient (spinTorusRestrict_partial hF 0 p)
    (spinTorusRestrict_partial (spinTorusAmbientPartial_smooth hF 0) 0 p)
    (spinTorusRestrict_partial (spinTorusAmbientScreen_smooth hF 0) 1 p)
    (spinTorusRestrict_partial (spinTorusAmbientPartial_smooth (spinTorusAmbientScreen_smooth hF 0) 1) 1 p) k

theorem spinSmoothFamilyCoefficients_synthesis {F : SpinTorusFamilyInput → ℂ} (hF : ContDiff ℝ ∞ F) (p : ℝ) :
    spinWienerSynthesis (spinSmoothFamilyCoefficients hF p) = spinTorusRestrict hF.continuous p := by
  let a := spinSmoothFamilyCoefficients hF p
  let f := spinTorusRestrict hF.continuous p
  have hc (k : SpinFourierFrequency) : a k = mFourierCoeff f k := spinSmoothFamilyCoefficients_apply hF p k
  have hs : Summable (mFourierCoeff f) := (spinWiener_summable a).of_norm.congr hc
  change (∑' k, a k • mFourier k) = f
  simp_rw [hc]
  exact (hasSum_mFourier_series_of_summable hs).tsum_eq

theorem spinSmoothFamilyCoefficients_zero {F : SpinTorusFamilyInput → ℂ} (hF : ContDiff ℝ ∞ F) {p : ℝ}
    (hz : ∀ x, F (p,spinTorusAngles x)=0) : spinSmoothFamilyCoefficients hF p = 0 := by
  have h : spinTorusRestrict hF.continuous p = 0 := by ext x; exact hz x
  apply Subtype.ext
  funext k
  change spinSmoothFamilyCoefficients hF p k = 0
  rw [spinSmoothFamilyCoefficients_apply,h,map_zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSmoothFamilyCoefficients_synthesis
