import TwoAxisHelicoid.PaperFCSMetricCutoff
import TwoAxisHelicoid.PaperFCSLipschitzTests
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Calculus.Cutoff.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter MeasureTheory Topology InnerProductSpace Laplacian Metric
open scoped Topology ContDiff NNReal

private theorem fcs_gradientSq_nonneg (f : ℂ→ℝ) (z : ℂ) : 0≤planeGradientSq f z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem fcs_gradientSq_measurable (f : ℂ→ℝ) : Measurable (planeGradientSq f) := by
  have d (v : ℂ) : Measurable (planePartial v f) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp (measurable_fderiv ℝ f)
  exact ((d 1).pow_const 2).add ((d I).pow_const 2)

private theorem fcs_gradientSq_continuousOn {U : Set ℂ} {h : ℂ→ℝ}
    (ah : ∀ z∈U,AnalyticAt ℝ h z) : ContinuousOn (planeGradientSq h) U := by
  intro z hz
  exact ((((planePartial_analyticAt (ah z hz) 1).continuousAt.pow 2).add
    ((planePartial_analyticAt (ah z hz) I).continuousAt.pow 2))).continuousWithinAt

/-- The integral of the squared Euclidean gradient of the reciprocal
density over every fixed interior compact set is bounded by
8 times the planar area divided by the square of the cutoff radius. -/
theorem fcs_disk_gradient_mass_bound {U : Set ℂ} (ou : IsOpen U) (area : volume U≠⊤)
    {h D : ℂ→ℝ} (regular : ∀ z∈U, AnalyticAt ℝ h z ∧ 0<h z)
    (proper : ∀ r : ℝ, IsCompact {z : ℂ | z∈U ∧ D z≤r})
    (slope : ∀ z∈U, ∃ O∈𝓝 z, ∀ x∈O, ∀ y∈O, dist (D x) (D y)≤(2/h z)*dist x y)
    (stable : ∀ v : ℂ→ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v⊆U →
      0≤∫ z, planeGradientSq v z+(Δ (fun w=>Real.log (h w))) z*(v z)^2)
    {K : Set ℂ} (kc : IsCompact K) (ku : K⊆U) {R : ℝ} (rp : 0<R)
    (inBall : ∀ z∈K, D z≤R) :
    (∫ z in K, planeGradientSq h z) ≤ volume.real U*(8/R^2) := by
  have ch : ContinuousOn h U := fun z hz => (regular z hz).1.continuousAt.continuousWithinAt
  have grad := fcs_gradientSq_continuousOn (fun z hz => (regular z hz).1)
  obtain ⟨f,⟨C,lip⟩,comp,sub,bounds,one,estimate⟩ :=
    fcs_distance_cutoff ou (fun z hz => (regular z hz).2) proper slope rp
  have smoothTest (g : ℂ→ℝ) (sg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) (gu : tsupport g⊆U) :
      0≤∫ z, (h z)^2*planeGradientSq g z-planeGradientSq h z*(g z)^2 := by
    let v := fun z => h z*g z
    have gv : tsupport v⊆tsupport g := closure_minimal (fun z member => by
      by_contra out
      exact member (by simp [v,image_eq_zero_of_notMem_tsupport out])) (isClosed_tsupport g)
    have smooth : ContDiff ℝ ∞ v := by
      simpa only [v,smul_eq_mul,mul_comm] using DifferentialGeometry.Analysis.contDiff_cutoff_smul ou sg gu
        (fun z hz => (regular z hz).1.contDiffAt.contDiffWithinAt)
    have s := stable v smooth (cg.of_isClosed_subset (isClosed_tsupport _) gv) (gv.trans gu)
    change 0≤∫ z, planeGradientSq (fun z=>h z*g z) z+(Δ (fun w=>Real.log (h w))) z*(h z*g z)^2 at s
    rw [fcs_ground_state_integral sg cg (fun z hz => regular z (gu hz))] at s
    simpa only [mul_comm (planeGradientSq h _) ((g _)^2)] using s
  have form := fcs_energy_on_lipschitz_tests ou (ch.pow 2) grad smoothTest lip (fun z => (bounds z).1) comp sub
  let P := fun z => h z^2*planeGradientSq f z
  let B := fun z => planeGradientSq h z*(f z)^2
  have pm : AEStronglyMeasurable P (volume.restrict U) :=
    ((ch.pow 2).aestronglyMeasurable ou.measurableSet).mul (fcs_gradientSq_measurable f).aestronglyMeasurable
  have nonnegP (z : ℂ) : 0≤P z := mul_nonneg (sq_nonneg _) (fcs_gradientSq_nonneg _ _)
  have pi : IntegrableOn P U := (integrableOn_const (C:=8/R^2) area).mono' pm (by
    filter_upwards [ae_restrict_mem ou.measurableSet] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (nonnegP z)]
    exact estimate z hz)
  have offP (z : ℂ) (hz : z∉U) : P z=0 := by
    have out : z∉tsupport f := fun mem => hz (sub mem)
    simp [P,planeGradientSq,planePartial,fderiv_of_notMem_tsupport ℝ out]
  have allPi : Integrable P := (integrableOn_iff_integrable_of_support_subset
    (fun z support => by by_contra out;exact support (offP z out))).mp pi
  have offB (z : ℂ) (out : z∉tsupport f) : B z=0 := by simp [B,image_eq_zero_of_notMem_tsupport out]
  have bc : Continuous B := continuous_iff_continuousAt.mpr fun z => by
    by_cases inside : z∈tsupport f
    · exact (grad.continuousAt (ou.mem_nhds (sub inside))).mul (lip.continuous.continuousAt.pow 2)
    · exact continuousAt_const.congr_of_eventuallyEq
        (mem_of_superset ((isClosed_tsupport f).isOpen_compl.mem_nhds inside) (fun w hw => offB w hw))
  have bi : Integrable B := bc.integrable_of_hasCompactSupport (HasCompactSupport.intro comp offB)
  have nonnegB (z : ℂ) : 0≤B z := mul_nonneg (fcs_gradientSq_nonneg _ _) (sq_nonneg _)
  change 0≤∫ z, P z-B z at form
  rw [integral_sub allPi bi,sub_nonneg] at form
  calc
    (∫ z in K, planeGradientSq h z) = ∫ z in K, B z := by
      apply setIntegral_congr_fun kc.measurableSet
      intro z hz
      simp [B,one z (ku hz) (inBall z hz)]
    _ ≤ ∫ z, B z := setIntegral_le_integral bi (Eventually.of_forall nonnegB)
    _ ≤ ∫ z, P z := form
    _ = ∫ z in U, P z := (setIntegral_eq_integral_of_forall_compl_eq_zero offP).symm
    _ ≤ ∫ _ in U, (8/R^2) := setIntegral_mono_on pi (integrableOn_const area) ou.measurableSet estimate
    _ = volume.real U*(8/R^2) := by rw [setIntegral_const,smul_eq_mul]

end TwoAxisHelicoid.Paper
