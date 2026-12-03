import TwoAxisHelicoid.PaperLocalLogRadialWeakEquation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Matrix MeasureTheory Laplacian InnerProductSpace
open scoped ContDiff Topology

/-- The actual slope part of the Euclidean weak Green identity has
compact support whenever its multiplier does. -/
theorem compact_test_dirichlet_flux_integrable {φ h:ℂ→ℝ} (sf:ContDiff ℝ ∞ φ)
    (cf:HasCompactSupport φ) (sh:∀ z∈tsupport φ,ContDiffAt ℝ 2 h z):
    Integrable (fun z=>planePartial 1 φ z*planePartial 1 h z + planePartial I φ z*planePartial I h z) := by
  have each(v:ℂ):Integrable (fun z=>planePartial v φ z*planePartial v h z):=by
    have cp:HasCompactSupport (planePartial v φ):=cf.fderiv_apply ℝ v
    have sub:tsupport (planePartial v φ)⊆tsupport φ:=by
      apply closure_minimal _ (isClosed_tsupport φ)
      intro z hz
      by_contra out
      apply hz
      simp [planePartial,fderiv_of_notMem_tsupport ℝ out]
    have cont:Continuous (fun z=>planePartial v φ z*planePartial v h z):=continuous_iff_continuousAt.mpr fun z=>by
      by_cases i:z∈tsupport (planePartial v φ)
      · exact (((sf.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt).mul
          (((sh z (sub i)).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const)
      · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp i] with w hw
        simp [hw]
    exact cont.integrable_of_hasCompactSupport cp.mul_right
  exact (each 1).add (each I)

theorem log_radius_chart_analytic {X:ℂ→Fin 3→ℝ} {z:ℂ}
    (harm:∀ k,HarmonicAt (fun w=>X w k) z):
    AnalyticAt ℝ (fun w=>Real.log (1+X w ⬝ᵥ X w)) z := by
  let T:=fun w=>1+X w ⬝ᵥ X w
  have a:AnalyticAt ℝ X z:=analyticAt_pi_iff.mpr fun k=>_root_.HarmonicAt.analyticAt (harm k)
  have b:AnalyticAt ℝ T z:=analyticAt_const.add ((spatialDotBilinear.analyticAt_bilinear (X z,X z)).comp₂ a a)
  have p:0<T z:=by
    have sn:0≤X z ⬝ᵥ X z:=by simpa only [star_trivial] using dotProduct_star_self_nonneg (X z)
    change 0<1+X z ⬝ᵥ X z
    linarith
  exact (analyticAt_log p).comp (f:=T) b

end TwoAxisHelicoid.Paper
