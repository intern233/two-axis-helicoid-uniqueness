import TwoAxisHelicoid.PaperOnOneWideFixedLogarithmicWedgeAnOrderedPairOfActualMinimalGraphsWithOnlyLinearSeparationAtAShrinkingRadiusMustCollapseAtEveryFixedInteriorRadiusAlongTheSameRay
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex
open scoped Topology

theorem the_fourth_power_of_the_actual_outer_height_of_a_positive_minimal_logarithmic_graph_above_a_plane_is_bounded_by_the_cube_of_any_admissible_inner_radius
    :∃W>0,∃C>0,∀{v:ℂ→ℝ}{U:Set ℂ},CMLogSeparationPair (fun _=>0) v U →
      ∀{a R B θ:ℝ},0<a → a≤R → 0≤B →
      let x:ℂ:=⟨Real.log a,θ⟩
      let z:ℂ:=⟨Real.log R,θ⟩
      (∀p∈segment ℝ x z,closedBall p W⊆U) → v x≤B*a →
      (v z)^4≤C*B^4*R*a^3:=by
  obtain ⟨W,wp,cmp⟩:=a_universal_fixed_width_of_logarithmic_disks_controls_the_separation_of_two_ordered_actual_minimal_graphs_along_an_arbitrarily_long_radial_segment_by_the_fourth_root_of_its_physical_radius_ratio
  let H:=minimalGraphSeparationHarnackConstant^2
  have hp:0<H:=pow_pos (zero_lt_one.trans_le sector_harnack_constant_one_le) _
  refine ⟨W,wp,H^4,pow_pos hp _,?_⟩
  intro v U pair a R B θ ap ar _ x z inside ih
  have Rp:=ap.trans_le ar
  let d:=Real.log R-Real.log a
  have p:0≤d:=sub_nonneg.mpr (Real.log_le_log ap ar)
  have dx:‖x-z‖=d:=by
    have eq:x-z=((Real.log a-Real.log R:ℝ):ℂ):=by apply Complex.ext <;> simp [x,z]
    rw [eq,norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith only [p]:Real.log a-Real.log R≤0)]
    dsimp [d];ring
  have vary:=cmp pair (convex_segment x z) inside (right_mem_segment ℝ x z) (left_mem_segment ℝ x z)
  change v z-0≤H*Real.exp (‖x-z‖/4)*(v x-0) at vary
  rw [sub_zero,sub_zero,dx] at vary
  have vz:0≤v z:=(pair.ordered z (inside z (right_mem_segment ℝ x z) (mem_closedBall_self wp.le))).le
  have high:=vary.trans (mul_le_mul_of_nonneg_left ih (mul_nonneg hp.le (Real.exp_pos _).le))
  have fourth:=pow_le_pow_left₀ vz high 4
  have e:Real.exp (d/4)^4=R/a:=by
    rw [←Real.exp_nat_mul,show (4:ℕ)*(d/4)=d by push_cast;ring]
    dsimp only [d];rw [Real.exp_sub,Real.exp_log Rp,Real.exp_log ap]
  rw [mul_pow,mul_pow,mul_pow,e] at fourth
  calc (v z)^4≤H^4*(R/a)*(B^4*a^4):=fourth
       _=H^4*B^4*R*a^3:=by field_simp
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.the_fourth_power_of_the_actual_outer_height_of_a_positive_minimal_logarithmic_graph_above_a_plane_is_bounded_by_the_cube_of_any_admissible_inner_radius
