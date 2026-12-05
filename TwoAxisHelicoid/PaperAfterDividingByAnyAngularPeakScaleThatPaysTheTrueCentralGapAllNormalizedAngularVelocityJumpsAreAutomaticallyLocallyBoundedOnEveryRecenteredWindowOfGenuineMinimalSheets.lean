import TwoAxisHelicoid.PaperTheTrueAngularVelocityDifferenceAcrossAnOrderedFullTurnOfEveryShallowPhysicalMinimalLogarithmicGraphIsBoundedByAUniversalConstantTimesThatTurnGapOnAUnitNeighborhood
import TwoAxisHelicoid.PaperEachLocallyBoundedNormalizationOfTheAngularVelocityOfActualShallowPhysicalMinimalGraphsOnMovingLogarithmicWindowsHasAContinuousLocallyUniformLimitWithoutAssumingAnyAngularDerivativeBoundsOfHigherOrder
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem when_the_true_central_gap_is_paid_by_the_chosen_angular_normalization_all_angular_velocity_jumps_on_compact_logarithmic_windows_are_uniformly_bounded_directly_from_the_actual_ordered_minimal_graph
    (l:Ultrafilter ℕ)(h:ℕ→ℂ→ℝ)(w:ℕ→ℂ)(a:ℕ→ℝ)(pos:∀i,0<a i)(L:ℝ):
    let T:=2*Real.pi
    let p:=T • I
    let D(i:ℕ)(z:ℂ):=h i (w i+z+p)-h i (w i+z)
    let F(i:ℕ):=normalizedMaterialAngularVelocity (h i) (w i) (a i)
    (∀ᶠ i in (l:Filter ℕ),D i 0/a i≤L) →
    (∀R:ℝ,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,
      ContDiffAt ℝ ∞ (h i) (w i+z) ∧ coordinateMeanCurvature (logarithmicGraph (h i)) (w i+z)=0 ∧
      sublinearSepGradSq (h i) (w i+z)≤Real.exp (2*(w i+z).re)/4 ∧ 0<D i z) →
    ∀R:ℝ,∃K:ℝ,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,|F i (z+p)-F i z|≤K:=by
  intro T p D F paid field R
  have rel:∀S>0,TendstoUniformlyOn (fun i z=>D i z/D i 0) (fun _=>1) (l:Filter ℕ) (closedBall (0:ℂ) S):=the_actual_relative_turn_increment_on_any_ordered_genuine_shallow_minimal_sheet_converges_to_one_uniformly_on_each_fixed_closed_logarithmic_disk l h w T (fun S=>(field S).mono (fun _ f z hz=>⟨(f _ hz).1.of_le (by norm_num),(f _ hz).2.1,(f _ hz).2.2.1,sub_pos.mp (f _ hz).2.2.2⟩))
  let S:=|R|+1
  have sp:0<S:=by dsimp only [S];positivity
  have larger:R≤S:=by dsimp only [S];linarith only [le_abs_self R]
  let Q:=S+‖p‖+2
  have qp:0<Q:=by dsimp only [Q];positivity
  let C:=2*|sublinearSepSheetGradientConstant|
  have cn:0≤C:=by dsimp only [C];positivity
  refine ⟨C*(2*L),?_⟩
  filter_upwards [paid,field Q,Metric.tendstoUniformlyOn_iff.mp (rel S sp) 1 zero_lt_one] with i pay fd ratio z hz
  have u:= (fd 0 (mem_ball_self qp)).2.2.2
  have oz:=ratio z (ball_subset_closedBall (ball_subset_ball larger hz))
  change |1-D i z/D i 0|<1 at oz
  have two:D i z≤2*D i 0:=(div_le_iff₀ u).mp (by linarith only [(abs_lt.mp oz).1])
  have bounds(q:ℂ)(hq:q∈ball (w i+z) 1):‖q-w i‖<S+1:=by
    have tri:=dist_triangle q (w i+z) (w i)
    rw [dist_eq_norm q (w i),show dist (w i+z) (w i)=‖z‖ by rw [dist_eq_norm,add_sub_cancel_left]] at tri
    linarith only [mem_ball_zero_iff.mp hz,mem_ball.mp hq,tri,larger]
  have atq(q:ℂ)(hq:‖q-w i‖<Q): (ContDiffAt ℝ ∞ (h i) q ∧ coordinateMeanCurvature (logarithmicGraph (h i)) q=0 ∧ sublinearSepGradSq (h i) q≤Real.exp (2*q.re)/4) ∧ h i q<h i (q+p):=by
    have zq:=fd _ (mem_ball_zero_iff.mpr hq)
    dsimp only [D] at zq
    rw [show w i+(q-w i)=q by abel] at zq
    exact ⟨⟨zq.1,zq.2.1,zq.2.2.1⟩,sub_pos.mp zq.2.2.2⟩
  have jump:=the_actual_angular_derivative_jump_across_a_positive_ordered_full_turn_is_bounded_by_a_universal_constant_times_its_own_true_height_gap_using_only_the_local_physical_minimal_graph_equation (h i) (w i+z) (fun q hq=>by
    have bd:=bounds q hq
    have near:=atq q (by dsimp only [Q];linarith only [bd,norm_nonneg p])
    have t:=norm_add_le (q-w i) p
    have shifted:=atq (q+p) (by rw [show q+p-w i=(q-w i)+p by abel];dsimp only [Q];linarith only [bd,t])
    exact ⟨near.1,shifted.1,near.2⟩)
  change |fderiv ℝ (h i) (w i+(z+p)) I/a i-fderiv ℝ (h i) (w i+z) I/a i|≤C*(2*L)
  rw [←add_assoc,←sub_div,abs_div,abs_of_pos (pos i)]
  apply (div_le_iff₀ (pos i)).mpr
  change |_-_|≤C*(D i z) at jump
  exact jump.trans ((mul_le_mul_of_nonneg_left (two.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ (pos i)).mp pay) (by norm_num : (0:ℝ)≤2))) cn).trans_eq (by ring))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.when_the_true_central_gap_is_paid_by_the_chosen_angular_normalization_all_angular_velocity_jumps_on_compact_logarithmic_windows_are_uniformly_bounded_directly_from_the_actual_ordered_minimal_graph
