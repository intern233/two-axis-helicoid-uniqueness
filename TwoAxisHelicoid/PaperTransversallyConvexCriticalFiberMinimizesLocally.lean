import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.MetricSpace.Pseudo.Pi
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric

/-- Positive second derivative along vertical fibers makes the nearby
stationary graph the minimizing point on each fiber, uniformly in the
transverse coordinate. -/
theorem stationary_vertical_graph_minimizes_on_adjacent_fibers
    {f g:ℝ×ℝ→ℝ}{p:ℝ×ℝ}{φ:ℝ→ℝ}(φlim:Tendsto φ (𝓝 p.1) (𝓝 p.2))
    (df:∀ᶠ z in 𝓝 p,HasDerivAt (fun t=>f (z.1,t)) (g z) z.2)
    (dg:∀ᶠ z in 𝓝 p,∃A:ℝ,0<A ∧ HasDerivAt (fun t=>g (z.1,t)) A z.2)
    (stationary:∀ᶠ t in 𝓝 p.1,g (t,φ t)=0):
    ∀ᶠ z in 𝓝 p,f (z.1,φ z.1)≤f z:=by
  obtain ⟨d,dp,all⟩:=Metric.mem_nhds_iff.mp (df.and dg)
  let I:=ball p.2 d
  have vicinity:∀x∈ball p.1 d,∀t∈I,(x,t)∈ball p d:=by
    intro x xc t tc
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (mem_ball.mp xc) (mem_ball.mp tc)
  have ix:∀ᶠ z in 𝓝 p,z.1∈ball p.1 d:=continuous_fst.continuousAt.eventually (ball_mem_nhds _ dp)
  have iy:∀ᶠ z in 𝓝 p,z.2∈I:=continuous_snd.continuousAt.eventually (ball_mem_nhds _ dp)
  have iz:∀ᶠ z in 𝓝 p,φ z.1∈I:=continuous_fst.continuousAt.eventually (φlim.eventually (ball_mem_nhds _ dp))
  filter_upwards [ix,iy,iz,continuous_fst.continuousAt.eventually stationary] with z hx hz hφ zero
  let F:=fun t=>f (z.1,t)
  let H:=fun t=>g (z.1,t)
  have Fd(t:ℝ)(ht:t∈I):HasDerivAt F (H t) t:=(all (vicinity _ hx _ ht)).1
  have Hd(t:ℝ)(ht:t∈I):∃A:ℝ,0<A ∧ HasDerivAt H A t:=(all (vicinity _ hx _ ht)).2
  have mono:MonotoneOn H I:=monotoneOn_of_deriv_nonneg (convex_ball _ _)
    (fun t ht=>(Hd t ht).choose_spec.2.continuousAt.continuousWithinAt)
    (fun t ht=>(Hd t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt)
    (fun t ht=>by obtain ⟨A,ap,dd⟩:=Hd t (interior_subset ht);rw [dd.deriv];exact ap.le)
  have convex:ConvexOn ℝ I F:=MonotoneOn.convexOn_of_deriv (convex_ball _ _)
    (fun t ht=>(Fd t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(Fd t (interior_subset ht)).differentiableAt.differentiableWithinAt) (by
      intro t ht u hu comp
      rw [(Fd t (interior_subset ht)).deriv,(Fd u (interior_subset hu)).deriv]
      exact mono (interior_subset ht) (interior_subset hu) comp)
  have center:HasDerivWithinAt F 0 I (φ z.1):=by simpa only [H,zero] using (Fd _ hφ).hasDerivWithinAt
  change F (φ z.1)≤F z.2
  rcases lt_trichotomy (φ z.1) z.2 with before|same|after
  · exact (slope_nonneg_iff_of_le before.le).mp (convex.le_slope_of_hasDerivWithinAt hφ hz before center)
  · rw [same]
  · exact (slope_nonpos_iff_of_le after.le).mp (convex.slope_le_of_hasDerivWithinAt hz hφ after center)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.stationary_vertical_graph_minimizes_on_adjacent_fibers

