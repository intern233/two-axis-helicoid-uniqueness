import TwoAxisHelicoid.PaperThePositiveActualFullTurnComplexDifferenceHasAQuantitativeInteriorOscillationAndDerivativeBoundOnEveryEmbeddedLogarithmicDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Metric Topology
open scoped Topology
theorem the_full_complex_derivative_of_a_positive_holomorphic_turn_difference_on_a_logarithmic_disk_is_bounded_by_four_times_its_center_real_gap_divided_by_radius
    (D:ℂ→ℂ){c:ℂ}{R:ℝ}(rp:0<R)(df:DifferentiableOn ℂ D (ball c R))(pos:∀z∈ball c R,0<(D z).re):
    ‖deriv D c‖ ≤ 4*(D c).re/R:=by
  let G(z:ℂ):=D z-D c
  have dG:DifferentiableOn ℂ G (ball c R):=df.sub_const _
  have hz:0<R/2:=half_pos rp
  have hd:DiffContOnCl ℂ G (ball c (R/2)):=dG.diffContOnCl_ball (closedBall_subset_ball (half_lt_self rp))
  have bound(w:ℂ)(hw:w∈sphere c (R/2)):‖G w‖ ≤ 2*(D c).re:=by
    have d:dist w c=R/2:=hw
    apply (a_holomorphic_positive_real_increment_on_an_actual_disk_has_on_its_central_half_a_linear_complex_oscillation_bound_in_terms_of_its_own_marked_real_value D rp df pos d.le).trans_eq
    rw [d];field_simp;ring
  have m:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hz hd bound
  have eq:deriv G c=deriv D c:=by dsimp only [G];rw [deriv_sub_const]
  rw [eq] at m
  exact m.trans_eq (by ring)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_full_complex_derivative_of_a_positive_holomorphic_turn_difference_on_a_logarithmic_disk_is_bounded_by_four_times_its_center_real_gap_divided_by_radius
