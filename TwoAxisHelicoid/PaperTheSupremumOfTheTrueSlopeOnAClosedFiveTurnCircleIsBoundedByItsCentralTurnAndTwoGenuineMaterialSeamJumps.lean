import TwoAxisHelicoid.PaperOnAThreeTurnWindowTheTrueCartesianSlopeOfMinimalSpiralsHasVanishingRelativeCircleOscillationAtSubcriticalRadialPeaksWithNegligibleMaterialTurnSeam
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology

/-- A point on any of the five turns lies at most two actual deck steps from
the retained central turn, with no assumption that the physical graph is periodic. -/
theorem every_mark_on_five_turns_lies_within_two_actual_turn_jumps_of_a_mark_on_the_central_turn
    (p:ℝ→ℂ){k d:ℝ}(kp:0<k)(dp:0≤d)
    (gap:∀t∈Icc (-2*k) (2*k),‖p (t+k)-p t‖≤d)
    (t:ℝ)(ht:t∈Icc (-2*k) (3*k)):
    ∃s∈Icc 0 k,‖p t-p s‖≤2*d:=by
  have step (x y z:ℂ)(h₁:‖x-y‖≤d)(h₂:‖y-z‖≤d):‖x-z‖≤2*d:=by
    have tr:=dist_triangle x y z
    simp only [dist_eq_norm] at tr
    linarith only [tr,h₁,h₂]
  by_cases l:t < -k
  · have a:=gap t ⟨ht.1,by linarith⟩
    have b:=gap (t+k) ⟨by linarith only [ht.1,kp],by linarith only [l,kp]⟩
    obtain ⟨lo,hi⟩:=ht
    exact ⟨t+k+k,⟨by linarith,by linarith⟩,step (p t) (p (t+k)) (p (t+k+k)) (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])⟩
  by_cases l':t<0
  · have tt:=gap t ⟨ht.1,by linarith⟩
    exact ⟨t+k,⟨by linarith,by linarith⟩,(by rwa [norm_sub_rev] : ‖p t-p (t+k)‖≤d).trans (by linarith)⟩
  by_cases c:t≤k
  · exact ⟨t,⟨le_of_not_gt l',c⟩,by simp;linarith⟩
  by_cases r:t≤2*k
  · have a:=gap (t-k) ⟨by linarith,by linarith⟩
    rw [sub_add_cancel] at a
    exact ⟨t-k,⟨by linarith,by linarith⟩,a.trans (by linarith)⟩
  have hi:=ht.2
  have a:=gap (t-k) ⟨by linarith,by linarith⟩
  have b:=gap (t-k-k) ⟨by linarith,by linarith⟩
  rw [sub_add_cancel] at a b
  exact ⟨t-k-k,⟨by linarith,by linarith⟩,step _ _ _ a b⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_mark_on_five_turns_lies_within_two_actual_turn_jumps_of_a_mark_on_the_central_turn
