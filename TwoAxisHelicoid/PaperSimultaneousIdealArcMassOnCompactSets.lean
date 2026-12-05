import TwoAxisHelicoid.PaperMarkedNormalizedAreaConcentration
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal
/-- Joint compactness gives one scale event valid for every angular center
and every spatial ball center at the same time, with a fixed positive margin
in each ball radius. -/
theorem compact_angle_and_position_windows_simultaneously_have_large_mass
    (s:PaperSurface) (T:Set ℂ→Set s.carrier) (mono:Monotone T) (a:ℕ→ℝ) (l:Filter ℕ)
    {K:Set E3} (ck:IsCompact K) {J:Set ℂ} (cj:IsCompact J)
    (mass:∀x∈K,∀u∈J,∀V∈𝓝 u,x∈areaConcentrationSet (s.rescaledAreaFrom (T V) a) l)
    {ε η:ℝ} (ep:0<ε) (hp:0<η) (B:ℝ≥0∞) (finite:B<⊤):
    ∀ᶠ i in l,∀x∈K,∀u∈J,B<s.rescaledAreaFrom (T (ball u η)) a i (ball x ε):=by
  obtain ⟨F,subF,finF,coverF⟩:=ck.finite_cover_balls (half_pos ep)
  obtain ⟨G,subG,finG,coverG⟩:=cj.finite_cover_balls (half_pos hp)
  have all:∀ᶠ i in l,∀x∈F,∀u∈G,B<s.rescaledAreaFrom (T (ball u (η/2))) a i (ball x (ε/2)):=by
    apply finF.eventually_all.mpr
    intro x hx
    apply finG.eventually_all.mpr
    intro u hu
    exact (mass x (subF hx) u (subG hu) _ (ball_mem_nhds u (half_pos hp))
      _ (ball_mem_nhds x (half_pos ep))).eventually (Ioi_mem_nhds finite)
  filter_upwards [all] with i bound
  intro x hx u hu
  obtain ⟨v,hv⟩:=mem_iUnion.mp (coverF hx)
  obtain ⟨vf,near⟩:=mem_iUnion.mp hv
  obtain ⟨w,hw⟩:=mem_iUnion.mp (coverG hu)
  obtain ⟨wg,close⟩:=mem_iUnion.mp hw
  have grow {E:Type} [PseudoMetricSpace E] {x y:E} {t:ℝ} (s:x∈ball y (t/2)):ball y (t/2)⊆ball x t:=by
    intro z hz
    exact mem_ball.mpr (by linarith [dist_triangle z y x,mem_ball.mp hz,show dist y x<t/2 by rwa [dist_comm,←mem_ball] ])
  apply (bound v vf w wg).trans_le
  exact mul_le_mul_of_nonneg_left (measure_mono
    (inter_subset_inter (mono (grow close)) (preimage_mono (grow near)))) bot_le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_angle_and_position_windows_simultaneously_have_large_mass
