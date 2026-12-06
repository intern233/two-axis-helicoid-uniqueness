import TwoAxisHelicoid.BoundedHarmonicStripMinimum
import TwoAxisHelicoid.PaperActualCentralGaussCone

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Bornology InnerProductSpace
noncomputable section

/-- The logarithmic barrier at infinity works for an arbitrary, possibly
disconnected, open exterior region. No boundary regularity is required. -/
theorem an_upper_bounded_harmonic_function_on_an_arbitrary_exterior_plane_region_does_not_exceed_its_frontier_bound
    {U : Set ℂ} (op : IsOpen U) (away : ∀ z∈closure U, 1≤‖z‖)
    {u : ℂ→ℝ} {c M : ℝ} (harm : ∀ z∈closure U, HarmonicAt u z)
    (upper : ∀ z∈U, u z≤M) (wall : ∀ z∈frontier U, u z≤c) :
    ∀ z∈U, u z≤c := by
  intro z hz
  by_contra! high
  let δ := (u z-c)/(2*(|Real.log ‖z‖|+1))
  have den : 0<2*(|Real.log ‖z‖|+1) := by positivity
  have dp : 0<δ := div_pos (sub_pos.mpr high) den
  let v := fun w : ℂ=>u w-c-δ*Real.log ‖w‖
  have vh (w : ℂ) (hw : w∈closure U) : HarmonicAt v w := by
    have nw : w≠0 := by
      intro eq
      have bad := away w hw
      rw [eq,norm_zero] at bad
      linarith
    have ha := (show AnalyticAt ℂ (fun t : ℂ=>t) w by fun_prop).harmonicAt_log_norm nw
    exact ((harm w hw).sub (harmonicAt_const c)).sub (show HarmonicAt (δ • (fun x : ℂ=>Real.log ‖x‖)) w from ha.const_smul)
  have vz : 0<v z := by
    have eq : δ*(2*(|Real.log ‖z‖|+1))=u z-c := by
      dsimp [δ]
      field_simp
    dsimp [v]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (Real.log ‖z‖)) dp.le,
      mul_nonneg dp.le (abs_nonneg (Real.log ‖z‖))]
  let V : Set ℂ := {w | w∈U ∧ 0<v w}
  have sub : V⊆U := fun _ h=>h.1
  have vo : IsOpen V := isOpen_iff_mem_nhds.mpr fun w hw=>by
    have k := (vh w (subset_closure hw.1)).1.continuousAt.eventually (Ioi_mem_nhds hw.2)
    filter_upwards [op.mem_nhds hw.1,k] with t ht hk using ⟨ht,hk⟩
  have bounded : IsBounded V := (isBounded_closedBall (x:=(0:ℂ)) (r:=Real.exp ((M-c)/δ))).subset (by
    intro w hw
    have posw : 0<‖w‖ := lt_of_lt_of_le zero_lt_one (away w (subset_closure hw.1))
    have hp := hw.2
    change 0<u w-c-δ*Real.log ‖w‖ at hp
    have hlog : Real.log ‖w‖≤(M-c)/δ := (le_div_iff₀ dp).mpr (by nlinarith [upper w hw.1])
    simpa [mem_closedBall,Real.exp_log posw] using Real.exp_le_exp.mpr hlog)
  let K := closure V
  have compact : IsCompact K := bounded.isCompact_closure
  have hk : K⊆closure U := closure_mono sub
  have bd (w : ℂ) (hw : w∈K) (wi : w∉interior K) : v w≤0 := by
    by_contra! pos
    have wu : w∈U := by
      by_contra bad
      have side := wall w ⟨hk hw,fun hi=>bad (interior_subset hi)⟩
      have logp := Real.log_nonneg (away w (hk hw))
      dsimp [v] at pos
      linarith [mul_nonneg dp.le logp]
    exact wi (interior_mono subset_closure (vo.interior_eq.symm ▸ (show w∈V from ⟨wu,pos⟩)))
  have bound := compact_boundary_maximum_principle compact
    (fun w hw=>(vh w (hk hw)).1.continuousAt.continuousWithinAt) bd
    (fun w hw _ mx=>harmonic_eventually_constant_at_local_max (vh w (hk (interior_subset hw))) mx)
  exact (not_lt_of_ge (bound z (subset_closure (show z∈V from ⟨hz,vz⟩)))) vz

end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_upper_bounded_harmonic_function_on_an_arbitrary_exterior_plane_region_does_not_exceed_its_frontier_bound
