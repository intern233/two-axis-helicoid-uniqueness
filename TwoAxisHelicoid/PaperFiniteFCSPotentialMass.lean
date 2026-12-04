import TwoAxisHelicoid.PaperFiniteFCSMetricCutoff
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

/-- Weighted stability on test functions and compactness of a single distance ball control the entire nonnegative potential in every compact core of that ball. The area is Euclidean area in the parameter domain. -/
theorem finite_disk_weighted_potential_mass_bound {U:Set ℂ} (ou:IsOpen U) (area:volume U≠⊤)
    {h D W:ℂ→ℝ} (ch:ContinuousOn h U) (hp:∀ z∈U,0<h z) (cW:ContinuousOn W U) (nn:∀ z∈U,0≤W z)
    (slope:∀ z∈U,∃ O∈𝓝 z,∀ x∈O,∀ y∈O,dist (D x) (D y)≤(2/h z)*dist x y)
    (stable:∀ g:ℂ→ℝ, ContDiff ℝ ∞ g→HasCompactSupport g→tsupport g⊆U→
      0≤∫ z,h z^2*planeGradientSq g z-W z*(g z)^2)
    {K:Set ℂ} (kc:IsCompact K) (ku:K⊆U) {R:ℝ} (rp:0<R)
    (compact:IsCompact {z:ℂ|z∈U ∧ D z≤2*R}) (inBall:∀ z∈K,D z≤R):
    (∫ z in K,W z)≤volume.real U*(8/R^2) := by
  obtain ⟨f,⟨C,lip⟩,comp,sub,bounds,one,estimate⟩:=
    fcs_distance_cutoff_for_one_compact_ball ou hp slope rp compact
  have form := fcs_energy_on_lipschitz_tests ou (ch.pow 2) cW stable lip (fun z => (bounds z).1) comp sub
  let P := fun z => h z^2*planeGradientSq f z
  let B := fun z => W z*(f z)^2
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
    · exact (cW.continuousAt (ou.mem_nhds (sub inside))).mul (lip.continuous.continuousAt.pow 2)
    · exact continuousAt_const.congr_of_eventuallyEq
        (mem_of_superset ((isClosed_tsupport f).isOpen_compl.mem_nhds inside) (fun w hw => offB w hw))
  have bi : Integrable B := bc.integrable_of_hasCompactSupport (HasCompactSupport.intro comp offB)
  have nonnegB (z : ℂ) : 0≤B z := by
    by_cases u:z∈U
    · exact mul_nonneg (nn z u) (sq_nonneg _)
    · rw [offB z (fun mem=>u (sub mem))]
  change 0≤∫ z, P z-B z at form
  rw [integral_sub allPi bi,sub_nonneg] at form
  calc
    (∫ z in K, W z) = ∫ z in K, B z := by
      apply setIntegral_congr_fun kc.measurableSet
      intro z hz
      simp [B,one z (ku hz) (inBall z hz)]
    _ ≤ ∫ z, B z := setIntegral_le_integral bi (Eventually.of_forall nonnegB)
    _ ≤ ∫ z, P z := form
    _ = ∫ z in U, P z := (setIntegral_eq_integral_of_forall_compl_eq_zero offP).symm
    _ ≤ ∫ _ in U, (8/R^2) := setIntegral_mono_on pi (integrableOn_const area) ou.measurableSet estimate
    _ = volume.real U*(8/R^2) := by rw [setIntegral_const,smul_eq_mul]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_disk_weighted_potential_mass_bound
