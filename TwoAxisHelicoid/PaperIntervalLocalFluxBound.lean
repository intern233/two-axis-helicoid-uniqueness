import TwoAxisHelicoid.PaperPositiveRadialCurveFlux

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology

/-- A uniform pointwise local chord estimate on a real path controls
its full endpoint increment. The test only uses chords based at the
given point and therefore applies to nonsmooth Lipschitz paths. -/
theorem unit_interval_flux_bound_of_local_chords (f:unitInterval→ℝ)(hf:Continuous f)(K:ℝ)
    (loc:∀t:unitInterval,∀ᶠ s in 𝓝 t,|f s-f t|≤K*dist s t):|f 1-f 0|≤K:=by
  have side(g:unitInterval→ℝ)(cg:Continuous g)(local₁:∀t:unitInterval,∀ᶠ s in 𝓝 t,g t-g s≤K*dist s t):
      g 1-g 0≤K:=by
    by_contra! bad
    let c:=(g 1-g 0+K)/2
    have big:K<c:=by dsimp [c];linarith
    have small:c<g 1-g 0:=by dsimp [c];linarith
    let h(t:unitInterval):=g t-c*(t:ℝ)
    have ch:Continuous h:=cg.sub (continuous_const.mul continuous_subtype_val)
    obtain ⟨t,_,peak⟩:=isCompact_univ.exists_isMaxOn (Set.univ_nonempty: (univ:Set unitInterval).Nonempty) ch.continuousOn
    have positive:0<(t:ℝ):=by
      by_contra! notpos
      have z:t=0:=Subtype.ext (le_antisymm notpos t.property.1)
      have top:=peak (mem_univ (1:unitInterval))
      rw [z] at top
      change g 1-c*1≤g 0-c*0 at top
      linarith
    obtain ⟨r,rp,nb⟩:=Metric.mem_nhds_iff.mp (local₁ t)
    let u:=(t:ℝ)-min (t:ℝ) r/2
    have mp:=lt_min positive rp
    have left:u<(t:ℝ):=by dsimp [u];linarith
    have un:0≤u:=by dsimp [u];linarith [min_le_left (t:ℝ) r]
    let s:unitInterval:=⟨u,un,left.le.trans t.property.2⟩
    have d:dist s t=(t:ℝ)-u:=by
      change dist u (t:ℝ)=_;rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr left.le)];ring
    have near:s∈ball t r:=by
      rw [mem_ball,d];dsimp [u];linarith [min_le_right (t:ℝ) r]
    have le:=nb near
    change g t-g s≤K*dist s t at le
    rw [d] at le
    have max₁:=peak (mem_univ s)
    change g s-c*u≤g t-c*(t:ℝ) at max₁
    nlinarith [mul_pos (sub_pos.mpr big) (sub_pos.mpr left)]
  have up:=side f hf (fun t=>(loc t).mono (fun s h=>by linarith [(abs_le.mp h).1]))
  have down:=side (fun t=> -f t) hf.neg (fun t=>(loc t).mono (fun s h=>by linarith [(abs_le.mp h).2]))
  exact abs_le.mpr ⟨by linarith,up⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unit_interval_flux_bound_of_local_chords
