import TwoAxisHelicoid.PaperLogDifferenceCoefficientAlgebra
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem actual_linearized_angular_principal_and_drift_deviations_are_bounded_by_squared_normalized_slope_and_its_product_with_normalized_hessian
    (h:ℂ→ℝ)(z:ℂ){s B:ℝ}(sn:0≤s)(bn:0≤B)
    (sl:∀j,|parabolicD j h z|≤s*Real.exp z.re)(he:∀i j,|parabolicD i (parabolicD j h) z|≤B*Real.exp z.re):
    (∀i j,|logSheetPrincipal h z i j-(if i=j then 1 else 0)|≤s^2) ∧
    ∀i,|logSheetDrift h h z i|≤4*s*(B+s):=by
  obtain ⟨pa,dr⟩:=physical_difference_coefficients_size (mul_nonneg sn (Real.exp_pos _).le) (mul_nonneg bn (Real.exp_pos _).le) sl sl he
  have inv:Real.exp (-2*z.re)*Real.exp z.re^2=1:=by
    rw [sq,←Real.exp_add,←Real.exp_add,show -2*z.re+(z.re+z.re)=0 by ring,Real.exp_zero]
  constructor
  · intro i j
    exact (pa i j).trans_eq (by calc _=s^2*(Real.exp (-2*z.re)*Real.exp z.re^2):=by ring
                                     _=_:=by rw [inv,mul_one])
  · intro i
    exact (dr i).trans_eq (by calc _=(4*s*(B+s))*(Real.exp (-2*z.re)*Real.exp z.re^2):=by ring
                                   _=_:=by rw [inv,mul_one])
theorem vanishing_true_scale_normalized_first_logarithmic_jets_and_bounded_normalized_second_jets_make_the_actual_angular_operator_euclidean_at_every_convergent_sequence_of_material_marks
    (l:Ultrafilter ℕ)(h:ℕ→ℂ→ℝ)(w:ℕ→ℂ)
    (jets:∀R:ℝ,∃B:ℝ,0≤B ∧ ∀s>0,∀ᶠ t in (l:Filter ℕ),∀z∈ball (0:ℂ) R,
      (∀j,|parabolicD j (h t) (w t+z)|≤s*Real.exp (w t+z).re) ∧
         ∀i j,|parabolicD i (parabolicD j (h t)) (w t+z)|≤B*Real.exp (w t+z).re)
    (p:ℕ→ℂ)(z:ℂ)(lim:Tendsto p (l:Filter ℕ) (𝓝 z)):
    (∀i j,Tendsto (fun t=>logSheetPrincipal (h t) (w t+p t) i j) (l:Filter ℕ) (𝓝 (if i=j then 1 else 0))) ∧
    ∀i,Tendsto (fun t=>logSheetDrift (h t) (h t) (w t+p t) i) (l:Filter ℕ) (𝓝 0):=by
  let R:=‖z‖+1
  have inside:∀ᶠ t in (l:Filter ℕ),p t∈ball (0:ℂ) R:=lim (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_add_one _)))
  obtain ⟨B,bn,bd⟩:=jets R
  have dev(ε:ℝ)(ep:0<ε):∀ᶠ t in (l:Filter ℕ), (∀i j,|logSheetPrincipal (h t) (w t+p t) i j-(if i=j then 1 else 0)|<ε) ∧
        ∀i,|logSheetDrift (h t) (h t) (w t+p t) i|<ε:=by
    let s:=min 1 (ε/(8*(B+1)))
    have den:0<8*(B+1):=by positivity
    have sp:0<s:=lt_min (by norm_num) (div_pos ep den)
    have one:s≤1:=min_le_left _ _
    have fee:s*(8*(B+1))≤ε:=(le_div_iff₀ den).mp (min_le_right _ _)
    have sq:s^2≤s:=by nlinarith only [mul_nonneg sp.le (sub_nonneg.mpr one)]
    have prod:s*B≥0:=mul_nonneg sp.le bn
    filter_upwards [inside,bd s sp] with t mem obs
    obtain ⟨a,b⟩:=actual_linearized_angular_principal_and_drift_deviations_are_bounded_by_squared_normalized_slope_and_its_product_with_normalized_hessian (h t) (w t+p t) sp.le bn (obs _ mem).1 (obs _ mem).2
    exact ⟨fun i j=>(a i j).trans_lt (by nlinarith only [sq,fee,prod,sp]),fun i=>(b i).trans_lt (by nlinarith only [sq,fee,prod,sp])⟩
  exact ⟨fun i j=>Metric.tendsto_nhds.mpr (fun ε ep=>(dev ε ep).mono (fun _ obs=>by simpa only [Real.dist_eq] using obs.1 i j)),fun i=>Metric.tendsto_nhds.mpr (fun ε ep=>(dev ε ep).mono (fun _ obs=>by simpa only [Real.dist_eq,sub_zero] using obs.2 i))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.vanishing_true_scale_normalized_first_logarithmic_jets_and_bounded_normalized_second_jets_make_the_actual_angular_operator_euclidean_at_every_convergent_sequence_of_material_marks
