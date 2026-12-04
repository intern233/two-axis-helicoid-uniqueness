import TwoAxisHelicoid.PaperHalfspaceAnchoredExhaustion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Compact positive-height pieces exhausting the open Euclidean
halfspace, uniformly on each of its compact subsets. -/
def positiveHalfspaceCore (m:E3) (n:ℕ):Set E3:=
  closedBall 0 ((n:ℝ)+1)∩{y:E3|(1:ℝ)/((n:ℝ)+1) ≤ inner ℝ y m}

theorem positiveHalfspaceCore_compact (m:E3) (n:ℕ):IsCompact (positiveHalfspaceCore m n):=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_id.inner continuous_const))

theorem positiveHalfspaceCore_inside (m:E3) (n:ℕ):positiveHalfspaceCore m n⊆{v:E3|0 < inner ℝ v m}:=by
  intro v hv
  exact (by positivity : (0:ℝ)<1/((n:ℝ)+1)).trans_le hv.2

theorem positiveHalfspaceCore_contains_compacts {m:E3} {E:Set E3} (compact:IsCompact E)
    (inside:E⊆{v:E3|0 < inner ℝ v m}) :
    ∀ᶠ n:ℕ in atTop,E⊆positiveHalfspaceCore m n:=by
  rcases E.eq_empty_or_nonempty with emp|non
  · rw [emp];exact Eventually.of_forall fun _=>empty_subset _
  have ct:Continuous (fun v:E3=>inner ℝ v m):=continuous_id.inner continuous_const
  obtain ⟨u,uin,least⟩:=compact.exists_isMinOn non ct.continuousOn
  obtain ⟨v,_,most⟩:=compact.exists_isMaxOn non (continuous_norm (E:=E3)).continuousOn
  have hp:0 < inner ℝ u m:=inside uin
  have large:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  filter_upwards [large (eventually_gt_atTop ‖v‖),large (eventually_gt_atTop (1/inner ℝ u m))] with n hn hn' x xin
  change ‖v‖<(n:ℝ) at hn
  change 1/inner ℝ u m<(n:ℝ) at hn'
  refine ⟨?_,?_⟩
  · change dist x 0≤(n:ℝ)+1
    rw [dist_zero_right]
    have high:‖x‖≤‖v‖:=most xin
    linarith
  · have low:inner ℝ u m ≤ inner ℝ x m:=least xin
    have p:(0:ℝ)<(n:ℝ)+1:=by positivity
    have grow:= (div_lt_iff₀ hp).mp hn'
    apply le_trans _ low
    apply (div_le_iff₀ p).mpr
    nlinarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positiveHalfspaceCore_contains_compacts
