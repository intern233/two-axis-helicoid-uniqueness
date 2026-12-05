import TwoAxisHelicoid.PaperAntiholomorphicRoundEndBoundaryLimits
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology
abbrev RoundEndIdealCircle (r:ℝ):={z:ℂ // ‖z‖=r}

/-- Each boundary point of a positive-radius round collar is approached
from its exterior, including radially along that point's actual ray. -/
theorem round_ideal_outer_neBot {r:ℝ}(rp:0<r)(p:RoundEndIdealCircle r):
    NeBot (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)):=by
  let a(x:ℝ):ℂ:=(1+x) • (p:ℂ)
  have ca:Continuous a:=by dsimp [a];fun_prop
  have av:a 0=(p:ℂ):=by simp [a]
  have conv:Tendsto a (𝓝[>] (0:ℝ)) (𝓝 (p:ℂ)):=av ▸ ca.continuousAt.continuousWithinAt.tendsto
  have out:∀ᶠ x in 𝓝[>] (0:ℝ),a x∈{z:ℂ|r<‖z‖}:=by
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0<x at hx
    change r<‖(1+x) • (p:ℂ)‖
    rw [norm_smul,Real.norm_of_nonneg (by linarith),p.property]
    nlinarith [mul_pos hx rp]
  exact (tendsto_nhdsWithin_iff.mpr ⟨conv,out⟩).neBot

/-- Existence of full outer limits at all points makes the resulting
map continuous on the whole boundary circle. -/
theorem round_ideal_boundary_values_continuous {r:ℝ}(rp:0<r)
    (f:ℂ→ℂ)(b:RoundEndIdealCircle r→RoundEndIdealCircle r)
    (lim:∀p:RoundEndIdealCircle r,Tendsto f (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (b p:ℂ))):Continuous b:=by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.continuousAt_iff.mpr
  intro ε ep
  have near:= (lim p).eventually (Metric.ball_mem_nhds (b p:ℂ) (half_pos ep))
  obtain ⟨δ,dp,hit⟩:=Metric.mem_nhdsWithin_iff.mp near
  refine ⟨δ/2,half_pos dp,?_⟩
  intro q close
  let :=round_ideal_outer_neBot rp q
  have d:dist (q:ℂ) (p:ℂ)<δ/2:=close
  have eventuallyNear:∀ᶠ z in 𝓝[{v:ℂ|r<‖v‖}] (q:ℂ),dist (f z) (b p:ℂ)<ε/2:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (q:ℂ) (half_pos dp))] with z rz nearq
    have dz:dist z (q:ℂ)<δ/2:=nearq
    exact hit ⟨by change dist z (p:ℂ)<δ;linarith [dist_triangle z (q:ℂ) (p:ℂ)],rz⟩
  have eq:Tendsto (fun z:ℂ=>dist (f z) (b p:ℂ)) (𝓝[{v:ℂ|r<‖v‖}] (q:ℂ)) (𝓝 (dist (b q:ℂ) (b p:ℂ))):=
    (lim q).dist tendsto_const_nhds
  exact (le_of_tendsto eq (eventuallyNear.mono fun _ h=>h.le)).trans_lt (half_lt_self ep)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.round_ideal_boundary_values_continuous
