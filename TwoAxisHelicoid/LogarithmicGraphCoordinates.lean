import TwoAxisHelicoid.GraphPhysicalGeometry
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology Matrix
open scoped Topology ContDiff

/-- A genuine spatial multivalued graph, parametrized on the logarithmic
cover of the punctured horizontal plane. This defines the map only; it
does not assert that an arbitrary minimal disk admits such a map. -/
noncomputable def logarithmicGraph (u : ℂ → ℝ) (z : ℂ) : Fin 3 → ℝ :=
  ![(exp z).re,(exp z).im,u z]

noncomputable def logarithmicGraphStep : ℂ := 2*Real.pi*I

theorem logarithmicGraphStep_ne_zero : logarithmicGraphStep≠0 := by
  exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

theorem logarithmicGraph_horizontal_period (z : ℂ) : exp (z+logarithmicGraphStep)=exp z := by
  rw [exp_add]
  simp only [logarithmicGraphStep,exp_two_pi_mul_I,mul_one]

/-- Embeddedness gives a strict and consistent order of consecutive
sheets on each connected overlap. The order is derived from the actual
spatial map, rather than supplied as an extra field. -/
theorem embedded_logarithmic_graph_sheet_order {u : ℂ → ℝ} {U : Set ℂ}
    (connected : IsPreconnected U)
    (continuous : ContinuousOn u (U ∪ (fun z => z+logarithmicGraphStep) '' U))
    (embedded : InjOn (logarithmicGraph u) (U ∪ (fun z => z+logarithmicGraphStep) '' U)) :
    (∀ z∈U, u z<u (z+logarithmicGraphStep)) ∨
      (∀ z∈U, u (z+logarithmicGraphStep)<u z) := by
  let w := fun z => u (z+logarithmicGraphStep)-u z
  have first : ContinuousOn (fun z => u (z+logarithmicGraphStep)) U :=
    continuous.comp (continuous_id.add continuous_const).continuousOn
      (fun z hz => Or.inr ⟨z,hz,rfl⟩)
  have cw : ContinuousOn w U := first.sub (continuous.mono subset_union_left)
  have nonzero (z : ℂ) (hz : z∈U) : w z≠0 := by
    intro zero
    have height := sub_eq_zero.mp zero
    have same : logarithmicGraph u (z+logarithmicGraphStep)=logarithmicGraph u z := by
      simp only [logarithmicGraph,logarithmicGraph_horizontal_period,height]
    have equality := embedded (Or.inr ⟨z,hz,rfl⟩) (Or.inl hz) same
    exact logarithmicGraphStep_ne_zero (add_left_cancel (equality.trans (add_zero z).symm))
  rcases connected.mapsTo_Ioi_or_Iio cw nonzero with upper|lower
  · left
    intro z hz
    exact sub_pos.mp (upper hz)
  · right
    intro z hz
    exact sub_neg.mp (lower hz)

/-- An explicit inverse branch of the horizontal exponential. -/
noncomputable def logarithmicGraphBranch (a w : ℂ) : ℂ :=
  a+log (1+w/exp a)

theorem logarithmicGraphBranch_center (a : ℂ) : logarithmicGraphBranch a 0=a := by
  simp [logarithmicGraphBranch]

/-- A horizontal disk of radius half the distance to the axis lifts into
a log-coordinate disk of radius one. All coordinate regularity is proved. -/
theorem logarithmicGraphBranch_control {a w : ℂ}
    (inside : w∈ball 0 (‖exp a‖/2)) :
    logarithmicGraphBranch a w∈ball a 1 ∧
      AnalyticAt ℂ (logarithmicGraphBranch a) w ∧
      exp (logarithmicGraphBranch a w)=exp a+w := by
  have positive : 0<‖exp a‖ := norm_pos_iff.mpr (exp_ne_zero a)
  have small : ‖w/exp a‖<1/2 := by
    rw [norm_div]
    apply (div_lt_iff₀ positive).mpr
    have h := mem_ball_zero_iff.mp inside
    linarith
  have slit : 1+w/exp a∈slitPlane := mem_slitPlane_of_norm_lt_one (by linarith)
  refine ⟨?_,?_,?_⟩
  · rw [mem_ball,dist_eq_norm]
    change ‖(a+log (1+w/exp a))-a‖<1
    rw [add_sub_cancel_left]
    exact (norm_log_one_add_half_le_self small.le).trans_lt (by linarith)
  · exact analyticAt_const.add ((analyticAt_const.add analyticAt_id.div_const).clog slit)
  · rw [logarithmicGraphBranch,exp_add,exp_log (slitPlane_ne_zero slit)]
    field_simp [exp_ne_zero a]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.embedded_logarithmic_graph_sheet_order
#print axioms TwoAxisHelicoid.logarithmicGraphBranch_control
