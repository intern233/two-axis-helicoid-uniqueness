import TwoAxisHelicoid.PaperRealCoordinateOffTwoIdealEndpoints
import TwoAxisHelicoid.PaperEveryRoundIdealNeighborhoodContainsAnOpenWindowAvoidingTwoMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric
open scoped Topology
/-- Two closed sets covering a positive-radius circle and having
exclusive points cannot have a singleton overlap. -/
theorem two_distinct_round_ideal_points_belong_to_both_sides_of_a_closed_cover
    {r:ℝ}(rp:0<r)(u v:RoundEndIdealCircle r){A B:Set (RoundEndIdealCircle r)}
    (ac:IsClosed A)(bc:IsClosed B)(cover:∀p,p∈A ∨ p∈B)
    (ua:u∈A)(ub:u∉B)(va:v∉A)(vb:v∈B):
    ∃w₁ w₂:RoundEndIdealCircle r,w₁≠w₂ ∧ w₁∈A ∧ w₁∈B ∧ w₂∈A ∧ w₂∈B:=by
  have circle:IsConnected {z:ℂ|‖z‖=r}:=by
    have dim:1<Module.rank ℝ ℂ:=by rw [Complex.rank_real_complex];norm_num
    have eq:{z:ℂ|‖z‖=r}=sphere 0 r:=Set.ext (fun _=>mem_sphere_zero_iff_norm.symm)
    rw [eq];exact isConnected_sphere dim (0:ℂ) rp.le
  let _:ConnectedSpace (RoundEndIdealCircle r):=isConnected_iff_connectedSpace.mp circle
  obtain ⟨w,_,wa,wb⟩:=(isPreconnected_closed_iff.mp (isPreconnected_univ (α:=RoundEndIdealCircle r))) A B ac bc
    (fun p _=>cover p) ⟨u,mem_univ _,ua⟩ ⟨v,mem_univ _,vb⟩
  have wu:(u:ℂ)≠(w:ℂ):=by intro e;exact ub (Subtype.ext e ▸ wb)
  have wv:(v:ℂ)≠(w:ℂ):=by intro e;exact va (Subtype.ext e ▸ wa)
  have wn:(w:ℂ)≠0:=norm_pos_iff.mp (w.property.symm ▸ rp)
  obtain ⟨cont,inside,inv⟩:=round_boundary_real_coordinate_inverse wn wu (u.property.trans w.property.symm)
  let f(t:ℝ):RoundEndIdealCircle r:=⟨roundBoundaryRealInverse u w t,(inside t).1.trans w.property⟩
  have cf:Continuous f:=cont.subtype_mk _
  have all(p:RoundEndIdealCircle r)(ne:(p:ℂ)≠(w:ℂ)):p∈range f:=
    ⟨roundBoundaryReal u w p,Subtype.ext (inv p (p.property.trans w.property.symm) ne).1⟩
  have line:IsPreconnected (range f):=isPreconnected_range cf
  obtain ⟨w',⟨t,rt⟩,xa,xb⟩:=(isPreconnected_closed_iff.mp line) A B ac bc (fun p _=>cover p)
    ⟨u,all u wu,ua⟩ ⟨v,all v wv,vb⟩
  refine ⟨w,w',?_,wa,wb,xa,xb⟩
  intro same
  exact (inside t).2.1 (congrArg Subtype.val (rt.trans same.symm))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_distinct_round_ideal_points_belong_to_both_sides_of_a_closed_cover
