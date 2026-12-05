import TwoAxisHelicoid.PaperRoundIdealCircleBoundaryContinuity
import Mathlib.Topology.Perfect
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology

/-- Removing two marked ends still leaves a nonempty open subwindow in
every nonempty open subset of a positive-radius ideal circle. -/
theorem actual_round_ideal_window_avoids_any_two_ray_ends
    {r:ℝ}(rp:0<r)(u v:RoundEndIdealCircle r){W:Set (RoundEndIdealCircle r)}
    (openW:IsOpen W)(nw:W.Nonempty):
    ∃V:Set (RoundEndIdealCircle r),IsOpen V ∧ V.Nonempty ∧ V⊆W ∧ u∉V ∧ v∉V:=by
  have circle:IsConnected {z:ℂ|‖z‖=r}:=by
    have dim:1<Module.rank ℝ ℂ:=by rw [Complex.rank_real_complex]; norm_num
    have eq:{z:ℂ|‖z‖=r}=sphere 0 r:=Set.ext (fun _=>mem_sphere_zero_iff_norm.symm)
    rw [eq];exact isConnected_sphere dim (0:ℂ) rp.le
  let _ : ConnectedSpace (RoundEndIdealCircle r):=isConnected_iff_connectedSpace.mp circle
  let u':RoundEndIdealCircle r:=⟨-(u:ℂ),by rw [norm_neg,u.property]⟩
  have diff:u≠u':=by
    intro h
    have val:(u:ℂ)= -(u:ℂ):=congrArg Subtype.val h
    have zero:(u:ℂ)=0:=by linear_combination (1/2:ℂ)*val
    have rr:=u.property;rw [zero,norm_zero] at rr;exact rp.ne' rr.symm
  let _ : Nontrivial (RoundEndIdealCircle r):=⟨⟨u,u',diff⟩⟩
  have cut(a:RoundEndIdealCircle r)(U:Set (RoundEndIdealCircle r))(o:IsOpen U)(ne:U.Nonempty):
      (U \ {a}).Nonempty:=by
    by_cases h:a∈U
    · have near:∀ᶠ p in 𝓝[≠] a,p∈U:=mem_nhdsWithin_of_mem_nhds (o.mem_nhds h)
      exact (near.and self_mem_nhdsWithin).exists
    · obtain ⟨x,hx⟩:=ne
      exact ⟨x,hx,fun eq=>h ((Set.mem_singleton_iff.mp eq) ▸ hx)⟩
  let U:=W \ {u}
  have ou:IsOpen U:=openW.sdiff isClosed_singleton
  refine ⟨U \ {v},ou.sdiff isClosed_singleton,cut v U ou (cut u W openW nw),fun _ h=>h.1.1,?_,?_⟩
  · intro h;exact h.1.2 rfl
  · intro h;exact h.2 rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_round_ideal_window_avoids_any_two_ray_ends
