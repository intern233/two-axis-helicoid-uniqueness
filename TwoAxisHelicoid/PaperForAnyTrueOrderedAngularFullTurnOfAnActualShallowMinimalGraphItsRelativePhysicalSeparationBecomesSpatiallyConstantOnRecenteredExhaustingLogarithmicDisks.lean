import TwoAxisHelicoid.PaperTheTrueSeparationOfTwoOrderedShallowPhysicalMinimalLogarithmicSheetsOnExhaustingDisksConvergesLocallyUniformlyToOneAfterDivisionByItsActualCentralGapAlone
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem the_actual_relative_turn_increment_on_any_ordered_genuine_shallow_minimal_sheet_converges_to_one_uniformly_on_each_fixed_closed_logarithmic_disk
    (l:Ultrafilter ℕ)(h:ℕ→ℂ→ℝ)(w:ℕ→ℂ)(T:ℝ)
    (field:∀R:ℝ,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,
      ContDiffAt ℝ 2 (h i) (w i+z) ∧ coordinateMeanCurvature (logarithmicGraph (h i)) (w i+z)=0 ∧
      sublinearSepGradSq (h i) (w i+z)≤Real.exp (2*(w i+z).re)/4 ∧ h i (w i+z)<h i (w i+z+T • I)):
    let D:=fun i z=>h i (w i+z+T • I)-h i (w i+z)
    ∀R>0,TendstoUniformlyOn (fun i z=>D i z / D i 0) (fun _=>1) (l:Filter ℕ) (closedBall (0:ℂ) R):=by
  intro D R rp
  let g(i:ℕ)(q:ℂ):=h i (q+T • I)
  let true(i:ℕ)(x:ℂ):=ContDiffAt ℝ 2 (h i) x ∧ SublinearSepLogMinimal (h i) x ∧ sublinearSepGradSq (h i) x≤Real.exp (2*x.re)/4
  have good(R:ℝ):∀ᶠ i in (l:Filter ℕ),∀q∈ball (w i) R,true i q ∧
    (ContDiffAt ℝ 2 (g i) q ∧ SublinearSepLogMinimal (g i) q ∧ sublinearSepGradSq (g i) q≤Real.exp (2*q.re)/4) ∧ h i q<g i q:=by
    filter_upwards [field (R+|T|+1)] with i bound q hq
    have hp:‖q-w i‖<R:=by simpa only [mem_ball,dist_eq_norm] using hq
    have atQ(z':ℂ)(hz':‖z'-w i‖<R+|T|+1):true i z' ∧ h i z'<h i (z'+T • I):=by
      have mot:=bound (z'-w i) (mem_ball_zero_iff.mpr hz')
      rw [show w i+(z'-w i)=z' by abel] at mot
      exact ⟨⟨mot.1,the_logarithmic_minimal_graph_equation_at_one_point_follows_from_its_rescaled_spatial_mean_curvature_at_that_point mot.1 mot.2.1,mot.2.2.1⟩,mot.2.2.2⟩
    have qv:=atQ q (by linarith only [hp,abs_nonneg T])
    have tri:=norm_add_le (q-w i) (T • I)
    rw [norm_smul,Real.norm_eq_abs,Complex.norm_I,mul_one] at tri
    have shift:=atQ (q+T • I) (by rw [show q+T • I-w i=(q-w i)+T • I by abel];linarith only [hp,tri])
    obtain ⟨s,eq,bd⟩:=all_angular_offsets_and_vertical_translations_preserve_the_exact_logarithmic_minimal_graph_jets_and_true_cartesian_gradient_bound (h i) T 0 q shift.1
    simp only [add_zero] at s eq bd
    exact ⟨qv.1,⟨s,eq,bd⟩,qv.2⟩
  have unif:=the_ratio_of_the_actual_separation_of_ordered_true_shallow_minimal_sheets_to_its_own_central_separation_converges_to_one_uniformly_on_every_fixed_logarithmic_disk l h g w good rp
  simpa only [D,g,add_zero] using unif
theorem the_actual_relative_height_increment_across_one_ordered_turn_of_each_genuine_shallow_physical_graph_converges_to_one_at_every_fixed_offset_on_its_recentered_logarithmic_disks
    (l:Ultrafilter ℕ)(h:ℕ→ℂ→ℝ)(w:ℕ→ℂ)(T:ℝ)
    (field:∀R:ℝ,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,
      ContDiffAt ℝ 2 (h i) (w i+z) ∧ coordinateMeanCurvature (logarithmicGraph (h i)) (w i+z)=0 ∧
      sublinearSepGradSq (h i) (w i+z)≤Real.exp (2*(w i+z).re)/4 ∧ h i (w i+z)<h i (w i+z+T • I)):
    let D:=fun i z=>h i (w i+z+T • I)-h i (w i+z)
    ∀z:ℂ,Tendsto (fun i=>D i z / D i 0) (l:Filter ℕ) (𝓝 1):=by
  intro D z
  exact (the_actual_relative_turn_increment_on_any_ordered_genuine_shallow_minimal_sheet_converges_to_one_uniformly_on_each_fixed_closed_logarithmic_disk l h w T field (‖z‖+1) (by positivity)).tendsto_at (x:=z) (mem_closedBall_zero_iff.mpr (le_of_lt (lt_add_one ‖z‖)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_relative_height_increment_across_one_ordered_turn_of_each_genuine_shallow_physical_graph_converges_to_one_at_every_fixed_offset_on_its_recentered_logarithmic_disks
