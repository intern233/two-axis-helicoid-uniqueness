import TwoAxisHelicoid.PaperOnOneActualAngularTurnOfEachMovingExteriorSpiralRadialWeightingSelectsTrueDefectPeaksWhoseDistanceFromItsOwnInnerCylinderDivergesAndControlsEveryOtherAngleOnThatTurn
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology
theorem a_radial_growth_budget_with_a_subcritical_exponent_and_a_vanishing_actual_inner_cylinder_charge_suffices_for_deep_relative_peak_selection_on_arbitrary_varying_fundamental_turns
    {ι P:Type*}{l:Filter ι}(K:ι→Set P)(p x:ι→P→ℝ)(s:ι→P)(B:ι→ℝ){θ α c:ℝ}
    (ap:0≤α)(ad:α≤θ)(cp:0<c)(bn:∀i,0≤B i)(domain:∀i,s i∈K i)(hit:∀i,c≤p i (s i))
    (budget:∀i,∀z∈K i,p i z≤ B i*Real.exp (α*x i z))
    (charge:Tendsto (fun i=>B i*Real.exp (-θ*x i (s i))) l (𝓝 0)):
    ∃w:ι→P,(∀i,w i∈K i ∧ c/2<p i (w i)) ∧ Tendsto (fun i=>x i (w i)) l atTop ∧
        ∀i,∀z∈K i,p i z≤2*p i (w i)*Real.exp (θ*dist (x i z) (x i (w i))):=by
  have tn:0≤θ:=ap.trans ad
  apply one_radial_weight_on_each_moving_material_strip_selects_genuine_deep_relative_peaks_and_compares_against_all_points_of_the_very_same_strip_without_any_angular_boundary_charge K p x s tn cp domain hit
  · intro i
    refine ⟨B i*Real.exp (α*x i (s i)),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    let d:=dist (x i z) (x i (s i))
    have grow:x i z-x i (s i)≤d:=le_abs_self _
    have power:α*x i z-θ*d≤α*x i (s i):=by nlinarith only [mul_le_mul_of_nonneg_left grow ap,mul_le_mul_of_nonneg_right ad (dist_nonneg (x:=x i z) (y:=x i (s i)))]
    apply (mul_le_mul_of_nonneg_right (budget i z hz) (Real.exp_pos _).le).trans
    rw [mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [power])) (bn i)
  · intro M
    have vanish:Tendsto (fun i=>B i*Real.exp (-θ*x i (s i))*Real.exp ((α+θ)*M)) l (𝓝 0):=by simpa only [zero_mul] using charge.mul_const (Real.exp ((α+θ)*M))
    filter_upwards [vanish.eventually_lt_const (half_pos cp)] with i small z hz low
    let d:=dist (x i z) (x i (s i))
    have left:x i (s i)-x i z≤d:=by simpa only [d,Real.dist_eq,abs_sub_comm] using (le_abs_self (x i (s i)-x i z))
    have power:α*x i z+(-θ*d)≤-θ*x i (s i)+(α+θ)*M:=by
      nlinarith only [mul_le_mul_of_nonneg_left left tn,mul_le_mul_of_nonneg_left low (add_nonneg ap tn)]
    apply ((mul_le_mul_of_nonneg_right (budget i z hz) (Real.exp_pos _).le).trans ?_).trans_lt small
    rw [mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr power) (bn i)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_radial_growth_budget_with_a_subcritical_exponent_and_a_vanishing_actual_inner_cylinder_charge_suffices_for_deep_relative_peak_selection_on_arbitrary_varying_fundamental_turns
