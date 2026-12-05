import TwoAxisHelicoid.PaperAUniformMaterialNormalChordEstimateDeterminesOneContinuousSignedNormalLimitForEveryActualSpatialSampleOnTheSamePointedTrace
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- A single marked sample and the actual normal chord bound control the prescribed original
normal at every material point in an entire spatial neighborhood. -/
theorem uniform_signed_normal_control_near_one_actual_spatial_limit_from_one_marked_material_sample
    {I M:Type*}{l:Filter I}(Z:I→M→E3)(N:M→E3)
    (lips:∀T>0,∃δ>0,∀ᶠ i in l,∀p v:M,‖Z i p‖<T → dist (Z i v) (Z i p)<δ → ‖N v-N p‖≤8*dist (Z i v) (Z i p))
    (w:I→M){x n:E3}(xc:Tendsto (fun i=>Z i (w i)) l (𝓝 x))(nc:Tendsto (N ∘ w) l (𝓝 n)){ε:ℝ}(ep:0<ε):
    ∃d>0,∀ᶠ i in l,∀v:M,dist (Z i v) x<d → dist (N v) n<ε:=by
  obtain ⟨δ,dp,ctrl⟩:=lips (‖x‖+1) (by positivity)
  let d:=min (δ/4) (ε/64)
  have pos:0<d:=lt_min (by positivity) (by positivity)
  have dr:d≤δ/4:=min_le_left _ _
  have de:d≤ε/64:=min_le_right _ _
  refine ⟨d,pos,?_⟩
  filter_upwards [ctrl,xc (ball_mem_nhds x pos),nc (ball_mem_nhds n (half_pos ep)),xc.norm.eventually_lt_const (show ‖x‖<‖x‖+1 by linarith)] with i bound hi near narrow v vp
  have da:dist (Z i v) (Z i (w i))<2*d:=by
    have tri:=dist_triangle (Z i v) x (Z i (w i))
    rw [dist_comm x (Z i (w i))] at tri
    linarith only [vp,mem_ball.mp hi,tri]
  have bd:=bound (w i) v narrow (da.trans_le (by linarith))
  rw [←dist_eq_norm] at bd
  have ct:dist (N (w i)) n<ε/2:=mem_ball.mp near
  linarith only [dist_triangle (N v) (N (w i)) n,bd,da,de,ct,ep]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_signed_normal_control_near_one_actual_spatial_limit_from_one_marked_material_sample
