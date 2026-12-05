import TwoAxisHelicoid.PaperPositiveSeparationOfTwoPhysicalHeightGraphsSurvivesAlignmentAtTheSameTrueCorrectedHorizontalCoordinateWithConstructedUniqueLocalInverse
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology
/-- Genuine normalized logarithmic lifts exist simultaneously on any target set whose unit-neighborhoods have small correction. They are pinned to their own location, unique in the whole unit ball and locally two-Lipschitz on the target. The target may have curved boundary and need not be convex. -/
theorem a_small_logarithmic_projection_perturbation_on_the_unit_neighborhoods_of_an_arbitrary_target_has_a_single_continuous_true_inverse_with_local_two_lipschitz_control
    (S:ℂ→ℂ)(V:Set ℂ)
    (small:∀w∈V,‖S w‖≤1/8)(lip:∀w∈V,∀x∈closedBall w 1,∀y∈closedBall w 1,‖S x-S y‖≤‖x-y‖/2):
    ∃G:ℂ→ℂ, ContinuousOn G V ∧ (∀w∈V,G w-S (G w)=w ∧ ‖G w-w‖≤2*‖S w‖ ∧ ∀q∈closedBall w 1,q-S q=w→q=G w) ∧
      ∀w∈V,∀u∈V,‖u-w‖≤1/2→‖G u-G w‖≤2*‖u-w‖:=by
  classical
  have liftAt(w:ℂ)(hw:w∈V):∃q:ℂ,q-S q=w ∧ ‖q-w‖≤2*‖S w‖ ∧ ∀t∈closedBall w 1,t-S t=w→t=q:=by
    obtain ⟨q,_,eq,ne,_,uniq⟩:=two_physical_graphs_have_a_unique_corrected_projection_match_in_the_closed_local_disk_and_retain_their_positive_height_separation (fun _=>0) S (fun _=>1) (fun _=>0) w (d:=‖S w‖) (r:=1) (H:=0) (norm_nonneg _) (by linarith [small w hw]) (by norm_num) (by simp) (lip w hw) (by simp) (by simp)
    exact ⟨q,by simpa only [sub_zero] using eq,ne,fun t ht e=>uniq t ht (by simpa only [sub_zero] using e)⟩
  let G(w:ℂ):=if h:w∈V then (liftAt w h).choose else w
  have data(w:ℂ)(hw:w∈V):G w-S (G w)=w ∧ ‖G w-w‖≤2*‖S w‖ ∧ ∀q∈closedBall w 1,q-S q=w→q=G w:=by
    simpa only [G,dite_eq_left hw] using (liftAt w hw).choose_spec
  have bound(w:ℂ)(hw:w∈V):‖G w-w‖≤1/4:=by linarith [(data w hw).2.1,small w hw]
  have close(w:ℂ)(hw:w∈V)(u:ℂ)(hu:u∈V)(gap:‖u-w‖≤1/2):‖G u-G w‖≤2*‖u-w‖:=by
    have g1:G w∈closedBall w 1:=by rw [mem_closedBall,dist_eq_norm];linarith [bound w hw]
    have g2:G u∈closedBall w 1:=by
      rw [mem_closedBall,dist_eq_norm]
      linarith [norm_sub_le_norm_sub_add_norm_sub (G u) u w,bound u hu]
    have h:=lip w hw _ g2 _ g1
    have eq:G u-G w=(u-w)+(S (G u)-S (G w)):=by linear_combination (norm:=abel) (data u hu).1-(data w hw).1
    have t:=norm_add_le (u-w) (S (G u)-S (G w))
    rw [←eq] at t
    linarith
  refine ⟨G,?_,data,close⟩
  intro w hw
  apply Metric.continuousWithinAt_iff.mpr
  intro ε ep
  refine ⟨min (ε/2) (1/2),lt_min (half_pos ep) (by norm_num),?_⟩
  intro u hu near
  rw [dist_eq_norm] at near ⊢
  have e:=lt_min_iff.mp near
  linarith [close w hw u hu e.2.le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_small_logarithmic_projection_perturbation_on_the_unit_neighborhoods_of_an_arbitrary_target_has_a_single_continuous_true_inverse_with_local_two_lipschitz_control
