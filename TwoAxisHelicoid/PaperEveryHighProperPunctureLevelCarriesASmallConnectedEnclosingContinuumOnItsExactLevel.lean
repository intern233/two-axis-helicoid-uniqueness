import TwoAxisHelicoid.PaperAConnectedOuterBoundaryWithinAnySmallPlanarPunctureNeighborhoodSeparatesZeroFromTheExterior
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- For every high level of a proper real exhaustion at a puncture, a
single connected compact subset of that exact level separates the puncture.
The enclosing domain can be taken inside any prescribed coordinate disk. -/
theorem every_high_level_of_a_continuous_puncture_exhaustion_has_a_connected_small_enclosing_continuum
    {R:ℝ}(rp:0<R)(f:ℂ→ℝ)(cont:ContinuousOn f {z:ℂ|z≠0 ∧ ‖z‖<R})
    (esc:Tendsto f (𝓝[≠] (0:ℂ)) atTop) {δ:ℝ}(dp:0<δ):
    ∃b:ℝ,∀t>b,∃D B:Set ℂ,IsOpen D ∧ 0∈D ∧ closure D⊆ball 0 δ ∧ IsCompact B ∧ IsConnected B ∧
      frontier D⊆B ∧ ∀z∈B,z≠0 ∧ ‖z‖<min δ R ∧ f z=t:=by
  let r:=min δ R/2
  have pos:0<r:=half_pos (lt_min dp rp)
  have small:r<min δ R:=half_lt_self (lt_min dp rp)
  have rδ:r<δ:=small.trans_le (min_le_left _ _)
  have rR:r<R:=small.trans_le (min_le_right _ _)
  let Ω: Set ℂ:={z|z≠0 ∧ ‖z‖<R}
  have openΩ:IsOpen Ω:=isOpen_compl_singleton.inter (isOpen_lt continuous_norm continuous_const)
  have onSphere: sphere (0:ℂ) r⊆Ω:=by
    intro z h
    have e:=mem_sphere_zero_iff_norm.mp h
    exact ⟨norm_pos_iff.mp (e.symm ▸ pos),e ▸ rR⟩
  obtain ⟨b,bound⟩:=((isCompact_sphere (0:ℂ) r).image_of_continuousOn (cont.mono onSphere)).bddAbove
  refine ⟨b,?_⟩
  intro t top
  let O:Set ℂ:={z|‖z‖<r ∧ (z=0 ∨ t<f z)}
  have zero:(0:ℂ)∈O:=⟨by simpa using pos,Or.inl rfl⟩
  have opened:IsOpen O:=by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have disk:ball (0:ℂ) r∈𝓝 z:=isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz.1)
    by_cases eq:z=0
    · subst z
      have he:∀ᶠ w:ℂ in 𝓝[≠] (0:ℂ),t<f w:=esc.eventually (eventually_gt_atTop t)
      have full:∀ᶠ w:ℂ in 𝓝 (0:ℂ),w≠0→t<f w:=eventually_nhdsWithin_iff.mp he
      filter_upwards [disk,full] with w wr hw
      exact ⟨mem_ball_zero_iff.mp wr,or_iff_not_imp_left.mpr hw⟩
    · have zz:z∈Ω:=⟨eq,hz.1.trans rR⟩
      have cf:=cont.continuousAt (openΩ.mem_nhds zz)
      filter_upwards [disk,cf.eventually (Ioi_mem_nhds (hz.2.resolve_left eq))] with w wr hw
      exact ⟨mem_ball_zero_iff.mp wr,Or.inr hw⟩
  have sub:closure O⊆closedBall 0 r:=closure_minimal
    (fun _ h=>mem_closedBall_zero_iff.mpr h.1.le) isClosed_closedBall
  obtain ⟨D,B,od,owns,cd,kb,connected,edge,actual⟩:=
    a_bounded_planar_neighborhood_of_zero_has_a_connected_enclosing_continuum_in_its_actual_frontier opened zero pos sub
  refine ⟨D,B,od,owns,cd.trans (closedBall_subset_ball rδ),kb,connected,edge,?_⟩
  intro z zb
  have front:=actual zb
  have notO:z∉O:=fun zo=>front.2 (opened.interior_eq.symm ▸ zo)
  have zn:z≠0:=fun e=>notO (e ▸ zero)
  have rz:=mem_closedBall_zero_iff.mp (sub front.1)
  have az:z∈Ω:=⟨zn,rz.trans_lt rR⟩
  have cf:=cont.continuousAt (openΩ.mem_nhds az)
  have lower:t≤f z:=by
    by_contra! lt
    have nz:∀ᶠ w in 𝓝 z,w≠0:=isOpen_compl_singleton.mem_nhds zn
    have nb:∀ᶠ w in 𝓝 z,w≠0 ∧ f w<t:=nz.and (cf.eventually (Iio_mem_nhds lt))
    obtain ⟨w,hw,wo⟩:=mem_closure_iff_nhds.mp front.1 _ nb
    exact (wo.2.resolve_left hw.1).not_ge hw.2.le
  have strict:‖z‖<r:=lt_of_le_of_ne rz (by
    intro eq
    have h:=bound (mem_image_of_mem f (mem_sphere_zero_iff_norm.mpr eq))
    linarith)
  exact ⟨zn,strict.trans small,le_antisymm (le_of_not_gt (fun hi=>notO ⟨strict,Or.inr hi⟩)) lower⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_high_level_of_a_continuous_puncture_exhaustion_has_a_connected_small_enclosing_continuum
