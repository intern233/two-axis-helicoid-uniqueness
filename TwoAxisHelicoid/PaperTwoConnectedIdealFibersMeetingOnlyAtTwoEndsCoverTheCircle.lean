import TwoAxisHelicoid.PaperRealCoordinateOffTwoIdealEndpoints
import Mathlib.Topology.Order.IntermediateValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology Complex
open scoped Topology
/-- Two connected subsets of a circle that meet in exactly two points
cover the circle. Deleting a missing point would turn their images into
real intervals, whose intersection contains every intermediate point. -/
theorem two_connected_ideal_fibers_meeting_only_at_two_distinct_ends_cover_the_round_circle
    {r:ℝ}(rp:0<r){A B:Set ℂ}(ca:IsPreconnected A)(cb:IsPreconnected B)
    (ra:∀z∈A,‖z‖=r)(rb:∀z∈B,‖z‖=r){u v:ℂ}(uv:u≠v)
    (ua:u∈A)(ub:u∈B)(va:v∈A)(vb:v∈B)(only:∀z∈A,z∈B → z=u ∨ z=v):
    ∀w:ℂ,‖w‖=r → w∈A∪B:=by
  intro w wh
  by_contra miss
  have wn:w≠0:=norm_ne_zero_iff.mp (wh ▸ rp.ne')
  have uw:u≠w:=by rintro rfl;exact miss (Or.inl ua)
  obtain ⟨_,_,inv⟩:=round_boundary_real_coordinate_inverse wn uw ((ra u ua).trans wh.symm)
  let f:=roundBoundaryReal u w
  have one{z:ℂ}(hz:‖z‖=r)(nz:z≠w):
      roundBoundaryRealInverse u w (f z)=z ∧ ContinuousAt f z:=inv z (hz.trans wh.symm) nz
  have ac:ContinuousOn f A:=fun z hz=>(one (ra z hz) (fun eq=>miss (eq ▸ Or.inl hz))).2.continuousWithinAt
  have bc:ContinuousOn f B:=fun z hz=>(one (rb z hz) (fun eq=>miss (eq ▸ Or.inr hz))).2.continuousWithinAt
  have inject {x y:ℂ}(hx:x∈A∪B)(hy:y∈A∪B)(eq:f x=f y):x=y:=by
    have circ(z:ℂ)(h:z∈A∪B):‖z‖=r:=h.elim (ra z) (rb z)
    exact (one (circ x hx) (fun e=>miss (e ▸ hx))).1.symm.trans
      ((congrArg (roundBoundaryRealInverse u w) eq).trans (one (circ y hy) (fun e=>miss (e ▸ hy))).1)
  have ne:f u≠f v:=fun h=>uv (inject (Or.inl ua) (Or.inl va) h)
  let t:ℝ:=(f u+f v)/2
  have mid:t∈uIcc (f u) (f v):=by
    rcases lt_or_gt_of_ne ne with h|h
    · rw [uIcc_of_le h.le];constructor <;> dsimp [t] <;> linarith
    · rw [uIcc_of_ge h.le];constructor <;> dsimp [t] <;> linarith
  have inA:= (ca.image f ac).ordConnected.uIcc_subset (mem_image_of_mem f ua) (mem_image_of_mem f va) mid
  have inB:= (cb.image f bc).ordConnected.uIcc_subset (mem_image_of_mem f ub) (mem_image_of_mem f vb) mid
  obtain ⟨x,xa,xt⟩:=inA;obtain ⟨y,yb,yt⟩:=inB
  have same:=inject (Or.inl xa) (Or.inr yb) (xt.trans yt.symm)
  subst y
  rcases only x xa yb with rfl|rfl <;> dsimp [t] at xt <;> apply ne <;> linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_connected_ideal_fibers_meeting_only_at_two_distinct_ends_cover_the_round_circle
