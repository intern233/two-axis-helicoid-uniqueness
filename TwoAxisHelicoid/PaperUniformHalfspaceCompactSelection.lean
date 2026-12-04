import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
import TwoAxisHelicoid.PaperPositiveHalfspaceExhaustion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology RealInnerProductSpace

/-- If every choice of endpoints has an interior spatial limit along the
same filter, eventually all endpoints, including choices varying with
the index, are trapped in one compact subset of the open halfspace. -/
theorem eventual_uniform_halfspace_compact_of_selected_limits
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (m:E3) (E:ℕ→Set E3)
    (limits:∀ u:ℕ→E3,(∀ᶠ j in (l:Filter ℕ),u j∈E j) →
      ∃ y:E3,0 < inner ℝ y m ∧ Tendsto u (l:Filter ℕ) (𝓝 y)) :
    ∃ n:ℕ,∀ᶠ j in (l:Filter ℕ),E j⊆positiveHalfspaceCore m n:=by
  classical
  by_contra bad
  have each(n:ℕ):∀ᶠ j in (l:Filter ℕ),∃ v∈E j,v∉positiveHalfspaceCore m n:=by
    have fail : ¬ (∀ᶠ j in (l:Filter ℕ),E j⊆positiveHalfspaceCore m n):=fun h=>bad ⟨n,h⟩
    have often : ∃ᶠ j in (l:Filter ℕ),¬ E j⊆positiveHalfspaceCore m n:=by simpa only [Filter.Frequently,not_not] using fail
    have avoid:=often.eventually
    filter_upwards [avoid] with j hj
    exact Set.not_subset.mp hj
  obtain ⟨k,grows,sel⟩:=diverging_diagonal_of_eventually_each finer _ each
  let u(j:ℕ):E3:=if h:∃ v∈E j,v∉positiveHalfspaceCore m (k j) then h.choose else 0
  have good:∀ᶠ j in (l:Filter ℕ),u j∈E j ∧ u j∉positiveHalfspaceCore m (k j):=by
    filter_upwards [sel] with j ok
    simpa only [u,dite_eq_left ok] using ok.choose_spec
  obtain ⟨y,yp,lim⟩:=limits u (good.mono (fun _ h=>h.1))
  have op:IsOpen {w:E3|0 < inner ℝ w m}:=isOpen_lt continuous_const (continuous_id.inner continuous_const)
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds yp)
  let F:=closedBall y (r/2)
  have inc:F⊆{w:E3|0 < inner ℝ w m}:=(closedBall_subset_ball (half_lt_self rp)).trans sub
  have incl:∀ᶠ j in (l:Filter ℕ),F⊆positiveHalfspaceCore m (k j):=grows (positiveHalfspaceCore_contains_compacts (isCompact_closedBall y (r/2)) inc)
  have uv:∀ᶠ j in (l:Filter ℕ),u j∈F:=lim (closedBall_mem_nhds _ (half_pos rp))
  obtain ⟨j,hit,near,miss⟩:=(incl.and (uv.and good)).exists
  exact miss.2 (hit near)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.eventual_uniform_halfspace_compact_of_selected_limits
