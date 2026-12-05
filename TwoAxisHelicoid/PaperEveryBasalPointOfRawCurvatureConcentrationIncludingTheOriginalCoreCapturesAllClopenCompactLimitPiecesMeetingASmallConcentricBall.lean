import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralHarmonicCharts
import TwoAxisHelicoid.PaperOnEveryUnmarkedOriginalSurfaceUniformPhysicalAccessToTheCoreForcesEveryRelativelyOpenCompactPortionOfTheRawLimitThatComesNearTheOriginToContainTheOrigin
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Metric Topology
def captureRadius (w:E3):ℝ:=if w=0 then 1 else ‖w‖/2
theorem captureRadius_pos (w:E3):0<captureRadius w:=by
  unfold captureRadius
  split_ifs with h
  · norm_num
  · exact half_pos (norm_pos_iff.mpr h)
theorem every_genuine_basal_singularity_including_the_origin_captures_each_compact_relatively_open_limit_piece_meeting_its_uniform_proportional_inner_ball (s:PaperSurface):
    ∃ε>0,∀{a:ℕ→ℝ}(D:RawEndLimit s a){w:E3},w∈D.P → ∀{r:ℝ},0<r → r≤captureRadius w →
      ∀{K:Set E3},IsCompact K → (∀y∈K∩closedBall w r,∀ᶠ z in 𝓝 y,z∈D.L → z∈K) →
      ∀{x:E3},x∈D.L → x∈K → dist x w<ε*r → w∈K:=by
  obtain ⟨e,ep,nonzero⟩:=at_any_nonzero_original_singularity_every_compact_portion_of_true_limit_support_relatively_open_in_a_closed_ball_that_reaches_its_smaller_ball_must_contain_the_singularity
  obtain ⟨d,dp,origin⟩:=on_any_unmarked_original_surface_every_compact_region_relatively_open_in_a_raw_limit_ball_reaching_a_small_fixed_fraction_of_the_ball_must_contain_the_origin s
  refine ⟨min e d,lt_min ep dp,?_⟩
  intro a D w ws r rp far K ck loc x xl xk near
  by_cases eq:w=0
  · subst w
    exact origin D rp ck loc xl xk (by rw [dist_zero_right] at near;exact near.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) rp.le))
  · exact nonzero D ws eq rp (by simpa only [captureRadius,ite_eq_right eq] using far) ck loc xl xk (near.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) rp.le))
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_genuine_basal_singularity_including_the_origin_captures_each_compact_relatively_open_limit_piece_meeting_its_uniform_proportional_inner_ball
