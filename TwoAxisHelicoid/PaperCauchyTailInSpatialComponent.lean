import TwoAxisHelicoid.PaperMetricBallInSpatialComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric

theorem cauchy_tail_in_spatial_ball_component {M:Type*} [MetricSpace M]
    (X:M→E3) (lip:∀ q y,dist (X q) (X y)≤dist q y)
    (pc:∀ q:M,∀ r:ℝ,0<r → IsPreconnected (ball q r))
    {u:ℕ→M} (cu:CauchySeq u) {b:E3} (cv:Tendsto (X ∘ u) atTop (𝓝 b))
    {ρ:ℝ} (rp:0<ρ) : ∃ c:M,∀ᶠ n in atTop,u n∈connectedComponentIn (X ⁻¹' ball b ρ) c := by
  have dp:0<ρ/4:=by positivity
  obtain ⟨n,close⟩:=Metric.cauchySeq_iff.mp cu _ dp
  obtain ⟨m,arrive⟩:=eventually_atTop.mp (cv.eventually (ball_mem_nhds b dp))
  let j:=max n m
  let c:=u j
  have here:dist (X c) b<ρ/4:=arrive j (le_max_right _ _)
  have h:c∈X ⁻¹' ball b ρ:=by change dist (X c) b<ρ;linarith
  have sub:=intrinsic_closed_ball_in_spatial_component X pc lip b ρ c c (mem_connectedComponentIn h) dp (by linarith)
  refine ⟨c,eventually_atTop.mpr ⟨j,?_⟩⟩
  intro k hk
  exact sub (le_of_lt (close k ((le_max_left n m).trans hk) j (le_max_left n m)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cauchy_tail_in_spatial_ball_component
