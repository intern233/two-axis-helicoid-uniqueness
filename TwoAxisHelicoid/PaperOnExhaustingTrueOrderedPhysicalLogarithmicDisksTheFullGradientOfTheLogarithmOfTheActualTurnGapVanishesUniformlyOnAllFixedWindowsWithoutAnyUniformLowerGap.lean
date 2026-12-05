import TwoAxisHelicoid.PaperOnEveryDeepLogarithmicDiskOfTwoOrderedTrueShallowPhysicalMinimalSheetsTheFullGradientOfTheirGapIsArbitrarilySmallRelativeToTheirOwnCentralSeparation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

theorem the_full_logarithmic_gradient_of_the_separation_divided_by_the_separation_itself_tends_to_zero_locally_uniformly_on_exhausting_actual_ordered_logarithmic_disks
    {ι:Type*}(l:Filter ι)(f g:ι→ℂ→ℝ)(w:ι→ℂ)
    (field:∀T:ℝ,∀ᶠ i in l,∀z∈ball (w i) T,
      (∀h∈({f i,g i}:Set (ℂ→ℝ)),ContDiffAt ℝ ∞ h z ∧ coordinateMeanCurvature (logarithmicGraph h) z=0 ∧
        SublinearSepLogMinimal h z ∧ sublinearSepGradSq h z≤Real.exp (2*z.re)/4) ∧ f i z<g i z)
    (R:ℝ):
    let gap:=fun i z=>g i z-f i z
    TendstoUniformlyOn (fun i z=>Real.sqrt (sublinearSepGradSq (gap i) (w i+z))/gap i (w i+z))
      (fun _=>0) l (closedBall (0:ℂ) R):=by
  intro gap
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  let θ:=angularVelocityOscillationFactor
  have fac:=actual_angular_velocity_oscillation_factor_belongs_to_the_open_unit_interval
  have Cpos:0<4*sublinearSepSheetGradientConstant:=mul_pos (by norm_num) sublinearSepSheetGradientConstant_pos
  have conv:Tendsto (fun k:ℕ=>θ^k) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one fac.1.le fac.2
  obtain ⟨k,rate⟩:=(conv.eventually_lt_const (div_pos ep Cpos)).exists
  have pay:4*sublinearSepSheetGradientConstant*θ^k<ε:=by
    have raw:=(lt_div_iff₀ Cpos).mp rate
    simpa only [mul_comm (θ^k) _] using raw
  let T:ℝ:=4^k
  have Tp:0<T:=by dsimp [T];positivity
  filter_upwards [field (T+R+1)] with i all z close
  let c:=w i+z
  have near:dist c (w i)≤R:=by simpa [c,dist_eq_norm] using mem_closedBall_zero_iff.mp close
  have subset:ball c T⊆ball (w i) (T+R+1):=by intro u inside;change dist u (w i)<_;linarith only [dist_triangle u c (w i),mem_ball.mp inside,near]
  have dp:0<gap i c:=sub_pos.mpr (all c (subset (mem_ball_self Tp))).2
  have est:=on_a_true_log_disk_of_radius_four_to_the_k_the_full_gradient_of_the_strictly_positive_actual_gap_is_bounded_by_a_universal_geometric_factor_to_the_k_times_the_gap_itself (f i) (g i) c k (fun h hh y hy=>(all y (subset hy)).1 h hh) (fun y hy=>(all y (subset hy)).2)
  let A:=4*sublinearSepSheetGradientConstant*θ^k
  have an:0≤A:=mul_nonneg Cpos.le (pow_nonneg fac.1.le _)
  have bound:Real.sqrt (sublinearSepGradSq (gap i) c)≤A*gap i c:=(Real.sqrt_le_iff).mpr ⟨mul_nonneg an dp.le,est⟩
  rw [Real.dist_eq]
  change |0-Real.sqrt (sublinearSepGradSq (gap i) c)/gap i c|<ε
  rw [zero_sub,abs_neg,abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) dp.le)]
  exact ((div_le_iff₀ dp).mpr bound).trans_lt pay
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_full_logarithmic_gradient_of_the_separation_divided_by_the_separation_itself_tends_to_zero_locally_uniformly_on_exhausting_actual_ordered_logarithmic_disks
