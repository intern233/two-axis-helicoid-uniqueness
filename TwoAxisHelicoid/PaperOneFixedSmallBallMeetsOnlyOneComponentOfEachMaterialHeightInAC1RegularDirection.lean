import TwoAxisHelicoid.PaperUniformDirectionalHeightControlConnectsTheWholeLevelInsideASmallMaterialParameterBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

theorem locally_uniform_positive_directional_control_gives_one_component_in_a_fixed_small_ball
    {ι:Type*}(l:Filter ι)(F:ι→ℂ→ℝ)(U:Set ℂ)(z v:ℂ)(b:ℝ)
    (reg:∀j w,w∈U→DifferentiableAt ℝ (F j) w)
    (value:∀e:ℝ,0<e→∃r:ℝ,0<r ∧ ∀ᶠ j in l,∀w∈ball z r,|F j w-b|<e)
    (slope:∃R:ℝ,0<R ∧ ball z R⊆U ∧ ∀ᶠ j in l,∀w∈ball z R,|1-fderiv ℝ (F j) w v|≤1/2):
    ∃δ:ℝ,0<δ ∧ ball z δ⊆U ∧ ∀ᶠ j in l,∀p∈ball z δ,∀q∈ball z δ,F j q=F j p→
      q∈connectedComponentIn {w:ℂ|w∈U ∧ F j w=F j p} p:=by
  obtain ⟨R,Rp,inU,sl⟩:=slope
  let a:=R/(4*(1+‖v‖))
  have np:0<1+‖v‖:=by positivity
  have ap:0<a:=div_pos Rp (by positivity)
  have rel:a*(1+‖v‖)=R/4:=by dsimp [a];field_simp
  have small:a*‖v‖<R/4:=by linarith
  obtain ⟨r,rp,near⟩:=value (a/4) (by positivity)
  let δ:=min (R/4) (r/2)
  have ds:δ≤R/4:=min_le_left _ _
  have dr:δ≤r/2:=min_le_right _ _
  have dp:0<δ:=lt_min (by positivity) (by positivity)
  refine ⟨δ,dp,Subset.trans (ball_subset_ball (by linarith:δ≤R)) inU,?_⟩
  filter_upwards [near,sl] with j hv hd
  intro p hp q hq eq
  have inr:closedBall z δ⊆ball z r:=closedBall_subset_ball (by linarith)
  have ins(t:ℝ)(ht:t∈Icc (-a) a)(y:ℂ)(hy:y∈closedBall z δ):y+t • v∈ball z R:=by
    have normt:‖t • v‖≤a*‖v‖:=by rw [norm_smul,Real.norm_eq_abs];exact mul_le_mul_of_nonneg_right (abs_le.mpr ht) (norm_nonneg _)
    have step:=dist_triangle (y+t • v) y z
    have ds1:dist (y+t • v) y=‖t • v‖:=by rw [dist_eq_norm,add_sub_cancel_left]
    rw [ds1] at step
    exact mem_ball.mpr (by linarith only [step,normt,small,ds,mem_closedBall.mp hy,Rp])
  have cent(y:ℂ)(hy:y∈closedBall z δ):|(F j y-F j p)/(1:ℝ)|≤a/2:=by
    have hy1:=abs_lt.mp (hv y (inr hy))
    have hp1:=abs_lt.mp (hv p (inr (ball_subset_closedBall hp)))
    rw [div_one,abs_le];constructor <;> linarith
  apply connectedComponentIn_mono p (show {w:ℂ|w∈ball z R ∧ F j w=F j p}⊆{w:ℂ|w∈U ∧ F j w=F j p} from fun w h=>⟨inU h.1,h.2⟩)
  apply directional_height_control_connects_all_equal_value_points_of_a_compact_connected_base (F j) (ball z R)
    (closedBall z δ) (isCompact_closedBall _ _) (convex_closedBall z δ).isPreconnected v ap one_ne_zero ins (fun w hw=>reg j w (inU hw))
    (fun w hw=>by simpa using hd w hw) cent p q (ball_subset_closedBall hp) (ball_subset_closedBall hq) rfl eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.locally_uniform_positive_directional_control_gives_one_component_in_a_fixed_small_ball
