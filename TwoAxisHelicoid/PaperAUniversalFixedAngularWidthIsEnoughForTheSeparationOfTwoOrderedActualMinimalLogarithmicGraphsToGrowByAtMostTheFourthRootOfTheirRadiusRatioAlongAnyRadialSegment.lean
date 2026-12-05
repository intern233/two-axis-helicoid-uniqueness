import TwoAxisHelicoid.PaperAnOrderedPairOfActualMinimalGraphsOnALogarithmicRectangleControlsConsecutiveSeparationUniformlyUpToItsOuterAngularCollar
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

theorem a_universal_fixed_width_of_logarithmic_disks_controls_the_separation_of_two_ordered_actual_minimal_graphs_along_an_arbitrarily_long_radial_segment_by_the_fourth_root_of_its_physical_radius_ratio :
    ∃W>0,∀{u v:ℂ→ℝ}{U:Set ℂ},CMLogSeparationPair u v U →
    ∀{K:Set ℂ},Convex ℝ K→(∀p∈K,closedBall p W⊆U)→∀{z w:ℂ},z∈K→w∈K →
      v z-u z ≤ minimalGraphSeparationHarnackConstant^2*Real.exp (‖w-z‖/4)*(v w-u w):=by
  let C:=minimalGraphSeparationHarnackConstant
  have c1:1≤C:=sector_harnack_constant_one_le
  have cp:0<C:=zero_lt_one.trans_le c1
  let H:=Real.log C+1
  have ln:0≤Real.log C:=Real.log_nonneg c1
  have hp:0<H:=by dsimp only [H];linarith
  let W:=16*H
  have wp:0<W:=mul_pos (by norm_num) hp
  refine ⟨W,wp,?_⟩
  intro u v U pair K cv win z w zin wsin
  let L:=‖w-z‖
  let d:=L/(4*H)
  have nn:0≤d:=div_nonneg (norm_nonneg _) (mul_pos (by norm_num) hp).le
  let m:ℕ:=⌈d⌉₊+1
  have lo:d<(m:ℝ):=by dsimp only [m];push_cast;linarith only [Nat.le_ceil d]
  have hi:(m:ℝ)≤d+2:=by dsimp only [m];push_cast;linarith only [Nat.ceil_lt_add_one nn]
  have eq:4*H*d=L:=by dsimp only [d];field_simp
  have steps:2*‖w-z‖<(m:ℝ)*W:=by
    change 2*L<(m:ℝ)*(16*H)
    nlinarith only [eq,mul_lt_mul_of_pos_right lo hp,mul_nonneg hp.le nn]
  have bound:=sector_harnack_log_segment pair.isOpen pair.lowSmooth pair.highSmooth pair.lowMinimal pair.highMinimal pair.lowSlope pair.highSlope cv wp win (fun p hp z hz=>pair.ordered z (win p hp (ball_subset_closedBall hz))) zin wsin steps
  have power:C^m≤C^2*Real.exp (L/4):=by
    have ex:C^m=Real.exp ((m:ℝ)*Real.log C):=by rw [mul_comm,Real.exp_mul,Real.exp_log cp,Real.rpow_natCast]
    have ex2:C^2=Real.exp (2*Real.log C):=by rw [two_mul,Real.exp_add,Real.exp_log cp,pow_two]
    rw [ex,ex2,←Real.exp_add,Real.exp_le_exp]
    have hd:d*Real.log C≤L/4:=by dsimp only [H] at eq;nlinarith only [eq,nn]
    nlinarith only [mul_le_mul_of_nonneg_right hi ln,hd]
  exact bound.trans (mul_le_mul_of_nonneg_right power (sub_pos.mpr (pair.ordered w (win w wsin (mem_closedBall_self wp.le)))).le)
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.a_universal_fixed_width_of_logarithmic_disks_controls_the_separation_of_two_ordered_actual_minimal_graphs_along_an_arbitrarily_long_radial_segment_by_the_fourth_root_of_its_physical_radius_ratio
