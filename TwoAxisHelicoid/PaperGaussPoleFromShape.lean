import TwoAxisHelicoid.PaperCoshGradientPole
import TwoAxisHelicoid.PaperArbitraryChartShape
import TwoAxisHelicoid.PaperActualGaussHalfplanePole

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology

/-- In any puncture coordinate a bounded physical shape operator and an actual
height double pole suffice for the log-Gauss double pole once there is a
single-valued logarithm and the Gauss norm is frequently arbitrarily large. -/
theorem actual_gauss_pole_of_height_and_shape (Y : ℂ → Fin 3 → ℝ)
    (reg : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ Y z ∧ ConformalCoordinateDerivatives Y z)
    (height : MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0)
    (order : meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = ((-2:ℤ):WithTop ℤ))
    (log : ∃ F : ℂ → ℂ, ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ F z ∧ immersionGaussMap Y z=exp (F z))
    (large : ∀ K : ℝ, ∃ᶠ z in 𝓝[≠] (0:ℂ), K<‖immersionGaussMap Y z‖)
    {B : ℝ} (bn : 0≤B) (shape : ∀ᶠ z in 𝓝[≠] (0:ℂ),
      ‖fderiv ℝ (euclideanUnitChartNormal Y) z 1‖ ≤ B*‖coordinateToEuclidean (fderiv ℝ Y z 1)‖) :
    MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
      meromorphicOrderAt (immersionGaussLogDerivative Y) 0 = ((-2:ℤ):WithTop ℤ) := by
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
  obtain ⟨F,logs⟩ := log
  have hg : immersionGaussMap Y =ᶠ[𝓝[≠] (0:ℂ)] (fun z => exp (F z)) := logs.mono fun _ h => h.2
  have rg : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ Y w ∧ ConformalCoordinateDerivatives Y w ∧
      immersionComplexCoefficient Y w 2≠0 := by
    have near : ∀ᶠ w in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ Y w ∧ ConformalCoordinateDerivatives Y w ∧ immersionComplexCoefficient Y w 2 ≠ 0 :=
      (reg.and hn).mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
    have e := eventually_eventually_nhdsWithin.mpr near
    filter_upwards [e,self_mem_nhdsWithin] with z hz nz
    simpa only [isOpen_compl_singleton.nhdsWithin_eq nz] using hz
  have g : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ F z ∧
      ‖z‖^2 * ‖deriv F z‖ ≤ B*K*(Real.exp (F z).re+Real.exp (-(F z).re))^2 := by
    filter_upwards [logs,rg,punctured_germ_eventually_local hg,shape,ub] with z l r lg sh b
    have e := shape_bound_controls_log_gauss_in_any_chart r l.1.differentiableAt lg sh
    let t := (Real.exp (F z).re+Real.exp (-(F z).re))^2
    have tpos : 0≤t := sq_nonneg _
    have ee : ‖deriv F z‖ ≤ B*‖h z‖*t := by
      change 4*‖deriv F z‖≤B*‖h z‖*t at e
      linarith [norm_nonneg (deriv F z)]
    refine ⟨l.1.differentiableAt,(mul_le_mul_of_nonneg_left ee (sq_nonneg ‖z‖)).trans ?_⟩
    calc
      ‖z‖^2*(B*‖h z‖*t) = B*(‖z‖^2*‖h z‖)*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b bn) tpos
  have high (c : ℝ) : ∃ᶠ z in 𝓝[≠] (0:ℂ), c<(F z).re :=
    ((large (Real.exp c)).and_eventually hg).mono (fun z h =>
      Real.exp_lt_exp.mp (by simpa only [h.2,Complex.norm_exp] using h.1))
  obtain ⟨_,_,md,od⟩ := simple_log_pole_of_cosh_gradient (mul_nonneg bn kp) g high
  have agrees : immersionGaussLogDerivative Y =ᶠ[𝓝[≠] (0:ℂ)] deriv F := by
    filter_upwards [logs,punctured_germ_eventually_local hg] with z h eq
    rw [immersionGaussLogDerivative,eq.deriv_eq,h.1.differentiableAt.hasDerivAt.cexp.deriv,eq.self_of_nhds]
    field_simp
  exact ⟨md.congr agrees.symm,(meromorphicOrderAt_congr agrees).trans od⟩

end TwoAxisHelicoid.Paper
