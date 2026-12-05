import TwoAxisHelicoid.PaperAUniversalFixedAngularWidthIsEnoughForTheSeparationOfTwoOrderedActualMinimalLogarithmicGraphsToGrowByAtMostTheFourthRootOfTheirRadiusRatioAlongAnyRadialSegment
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

theorem on_a_logarithmic_wedge_of_one_fixed_universal_width_two_ordered_true_minimal_graphs_with_linear_separation_at_a_shrinking_radius_have_vanishing_separation_at_each_fixed_outer_radius_on_the_same_ray :
    ∃W>0,∀{l:Filter ℕ}{a:ℕ→ℝ},(∀i,0<a i)→Tendsto a l (𝓝 0) →
    ∀{R B:ℝ},0<R→0≤B→∀{u v:ℕ→ℂ→ℝ}{U:ℕ→Set ℂ}{θ:ℕ→ℝ},
    let x:=fun i:ℕ=>(⟨Real.log (a i),θ i⟩:ℂ)
    let z:=fun i:ℕ=>(⟨Real.log R,θ i⟩:ℂ)
    (∀ᶠ i in l,CMLogSeparationPair (u i) (v i) (U i) ∧
      (∀p∈segment ℝ (x i) (z i),closedBall p W⊆U i) ∧ v i (x i)-u i (x i) ≤ B*a i) →
    Tendsto (fun i=>v i (z i)-u i (z i)) l (𝓝 0):=by
  obtain ⟨W,wp,compare⟩:=a_universal_fixed_width_of_logarithmic_disks_controls_the_separation_of_two_ordered_actual_minimal_graphs_along_an_arbitrarily_long_radial_segment_by_the_fourth_root_of_its_physical_radius_ratio
  refine ⟨W,wp,?_⟩
  intro l a ap az R B Rp Bn u v U θ x z bounds
  let C:=minimalGraphSeparationHarnackConstant^2
  have cn:0≤C:=sq_nonneg _
  have decay:Tendsto (fun i=>(C*B)*Real.sqrt (R*a i)) l (𝓝 0):=by simpa only [mul_zero,Real.sqrt_zero] using (((az.const_mul R).sqrt).const_mul (C*B))
  apply squeeze_zero' (bounds.mono ?_) _ decay
  · intro i b
    exact (sub_pos.mpr (b.1.ordered _ (b.2.1 _ (right_mem_segment ℝ _ _) (mem_closedBall_self wp.le)))).le
  filter_upwards [bounds,az.eventually_lt_const Rp] with i ⟨pair,win,inner⟩ small
  have lx:Real.log (a i)<Real.log R:=Real.log_lt_log (ap i) small
  have norm:‖x i-z i‖=Real.log R-Real.log (a i):=by
    have eq:x i-z i=((Real.log (a i)-Real.log R:ℝ):ℂ):=by apply Complex.ext <;> simp [x,z]
    rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr lx),neg_sub]
  have raw:=compare pair (convex_segment (x i) (z i)) win (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  rw [norm] at raw
  let L:=Real.log R-Real.log (a i)
  have mul:Real.exp (L/2)*a i=Real.sqrt (R*a i):=by
    have sq:(Real.exp (L/2)*a i)^2=R*a i:=by
      rw [mul_pow,←Real.exp_nat_mul];push_cast;rw [show (2:ℝ)*(L/2)=L by ring]
      dsimp only [L];rw [Real.exp_sub,Real.exp_log Rp,Real.exp_log (ap i)]
      field_simp
    rw [←sq,Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (ap i).le)]
  have part:Real.exp (L/4)≤Real.exp (L/2):=Real.exp_le_exp.mpr (by dsimp only [L];linarith only [lx])
  have upper: v i (z i)-u i (z i)≤C*Real.exp (L/4)*(B*a i):=raw.trans (mul_le_mul_of_nonneg_left inner (mul_nonneg cn (Real.exp_pos _).le))
  calc
    _ ≤ C*Real.exp (L/4)*(B*a i):=upper
    _ ≤ C*Real.exp (L/2)*(B*a i):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left part cn) (mul_nonneg Bn (ap i).le)
    _ = C*B*Real.sqrt (R*a i):=by rw [←mul];ring
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.on_a_logarithmic_wedge_of_one_fixed_universal_width_two_ordered_true_minimal_graphs_with_linear_separation_at_a_shrinking_radius_have_vanishing_separation_at_each_fixed_outer_radius_on_the_same_ray
