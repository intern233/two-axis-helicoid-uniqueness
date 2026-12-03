import TwoAxisHelicoid.PaperOuterGaussGrowth
import TwoAxisHelicoid.NullGaussLogSymmetry
import TwoAxisHelicoid.PaperHarmonicLogNormGrowth
import TwoAxisHelicoid.PaperGaussMeromorphicAlternative
import TwoAxisHelicoid.PaperGaussPoleFromShape
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology

/-- The height and curvature estimates classify the actual end without
requiring an axis, a Gauss logarithm or any restriction on the winding. -/
theorem actual_gauss_alternative_of_height_and_outer_shape (Y : ℂ → Fin 3 → ℝ)
    (reg : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ Y z ∧ ConformalCoordinateDerivatives Y z)
    (analytic : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ (immersionGaussMap Y) z)
    (height : MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0)
    (order : meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = ((-2:ℤ):WithTop ℤ))
    {B T : ℝ} (bn : 0≤B) (shape : ∀ᶠ z in 𝓝[≠] (0:ℂ),
      T≤|Real.log ‖immersionGaussMap Y z‖| → ‖fderiv ℝ (euclideanUnitChartNormal Y) z 1‖ ≤ B*‖coordinateToEuclidean (fderiv ℝ Y z 1)‖) :
    MeromorphicAt (immersionGaussMap Y) 0 ∨ (MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
      meromorphicOrderAt (immersionGaussLogDerivative Y) 0 = ((-2:ℤ):WithTop ℤ)) := by
  let h := fun z => immersionComplexCoefficient Y z 2
  obtain ⟨u,au,_,fac⟩ := (meromorphicOrderAt_eq_int_iff height).mp order
  have eq : ∀ᶠ z in 𝓝[≠] (0:ℂ), h z=u z/z^2 := by
    filter_upwards [fac] with z e
    simpa [h,sub_zero,smul_eq_mul,zpow_neg,div_eq_mul_inv,mul_comm] using e
  let K := ‖u 0‖+1
  have kp : 0≤K := by dsimp [K]; positivity
  have ub : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖^2*‖h z‖≤K := by
    filter_upwards [eq,(au.continuousAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one ‖u 0‖))).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z e b nz
    rw [e,norm_div,norm_pow,mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (show z≠0 from nz)))]
    exact b.le
  have hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), h z≠0 := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero height).mp (by rw [order]; norm_num)
  have rg : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ Y w ∧ ConformalCoordinateDerivatives Y w ∧
      immersionComplexCoefficient Y w 2≠0 := by
    have near : ∀ᶠ w in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ Y w ∧ ConformalCoordinateDerivatives Y w ∧ immersionComplexCoefficient Y w 2 ≠ 0 :=
      (reg.and hn).mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
    have e := eventually_eventually_nhdsWithin.mpr near
    filter_upwards [e,self_mem_nhdsWithin] with z hz nz
    simpa only [isOpen_compl_singleton.nhdsWithin_eq nz] using hz
  let g := immersionGaussMap Y
  let u := fun z => Real.log ‖g z‖
  have data : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ g z ∧ g z≠0 ∧
      (T≤|u z| → ‖z‖^2 * ‖logDeriv g z‖ ≤ B*K*(Real.exp (u z)+Real.exp (-(u z)))^2) := by
    filter_upwards [analytic,rg,shape,ub] with z ag r sh b
    have nr : g z≠0 := nullGauss_ne_zero_of_height (immersionComplexCoefficient_null r.self_of_nhds.2.1) r.self_of_nhds.2.2
    refine ⟨ag,nr,?_⟩
    intro high
    have e := arbitrary_shape_controls_log_derivative r ag nr (sh high)
    let t := (Real.exp (u z)+Real.exp (-(u z)))^2
    have tpos : 0≤t := sq_nonneg _
    have ee : ‖logDeriv g z‖ ≤ B*‖h z‖*t := by
      change 4*‖logDeriv g z‖≤B*‖h z‖*t at e
      linarith [norm_nonneg (logDeriv g z)]
    apply (mul_le_mul_of_nonneg_left ee (sq_nonneg ‖z‖)).trans
    calc
      ‖z‖^2*(B*‖h z‖*t) = B*(‖z‖^2*‖h z‖)*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b bn) tpos
  obtain ⟨s,C,sp,cp,cap⟩ := puncture_log_norm_growth_of_outer_levels (mul_nonneg bn kp) data
  exact gauss_alternative_of_log_norm_growth sp cp
    (fun z n h => ⟨(cap z n h).1,(cap z n h).2.1⟩) (fun z n h => (cap z n h).2.2)

end TwoAxisHelicoid.Paper
