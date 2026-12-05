import TwoAxisHelicoid.PaperFirstReconnectionOccursInTheActualClosedSublevel
import TwoAxisHelicoid.RegularBallComponentBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology

/-- The exact first radius connecting two initially detached material
points of a proper exhaustion contains an attachment point. Every
neighborhood of that point meets both the open core component and the
closed critical sublevel outside the closure of that component. -/
theorem original_first_reconnection_radius_has_actual_attachment_point
    {M:Type*}[TopologicalSpace M][T4Space M][LocallyPathConnectedSpace M][PathConnectedSpace M]
    (ρ:M→ℝ)(ct:Continuous ρ)(compact:∀r:ℝ,IsCompact {z|ρ z≤r})(x y:M)
    {R:ℝ}(xx:ρ x<R)(yy:ρ y<R)(missing:y∉connectedComponentIn {z|ρ z<R} x):
    ∃c:ℝ,R≤c ∧ (∀r:ℝ,y∈connectedComponentIn {z|ρ z<r} x ↔ c<r) ∧
      y∈connectedComponentIn {z|ρ z≤c} x ∧
      ∃o:M,ρ o=c ∧ o∈closure (connectedComponentIn {z|ρ z<c} x) ∧
        o∈closure ({z|ρ z≤c}\closure (connectedComponentIn {z|ρ z<c} x)):=by
  classical
  let C:=fun a:ℝ=>connectedComponentIn {z|ρ z<a} x
  let H:Set ℝ:={a|y∈C a}
  have mono:Monotone C:=fun _ _ ab=>connectedComponentIn_mono x (fun _ h=>lt_of_lt_of_le h ab)
  have bridge(γ:Path x y)(r:ℝ)(sub:∀t,ρ (γ t)<r):y∈C r:=by
    exact (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn ⟨0,γ.source⟩
      (by rintro _ ⟨t,rfl⟩;exact sub t) ⟨1,γ.target⟩
  have hne:H.Nonempty:=by
    let γ:=PathConnectedSpace.somePath x y
    obtain ⟨z,_,higher⟩:=(isCompact_range γ.continuous).exists_isMaxOn ⟨γ 0,mem_range_self _⟩ ct.continuousOn
    exact ⟨ρ z+1,bridge γ _ (fun t=>lt_of_le_of_lt (higher (mem_range_self t)) (lt_add_one _))⟩
  have lower(r:ℝ)(hr:r∈H):R≤r:=le_of_not_gt (fun lt=>missing (mono lt.le hr))
  let c:=sInf H
  have cr:R≤c:=le_csInf hne lower
  have xc:ρ x<c:=xx.trans_le cr
  have yc:ρ y<c:=yy.trans_le cr
  have notYet:y∉C c:=by
    intro old
    have op:IsOpen (C c):=(isOpen_lt ct continuous_const).connectedComponentIn
    have start:x∈C c:=mem_connectedComponentIn xc
    have pc:=op.isConnected_iff_isPathConnected.mp ⟨⟨x,start⟩,isPreconnected_connectedComponentIn⟩
    obtain ⟨γ,stays⟩:=pc.joinedIn x start y old
    obtain ⟨z,hit,higher⟩:=(isCompact_range γ.continuous).exists_isMaxOn ⟨γ 0,mem_range_self _⟩ ct.continuousOn
    obtain ⟨t,rfl⟩:=hit
    have before:ρ (γ t)<c:=connectedComponentIn_subset _ x (stays t)
    let b:=(ρ (γ t)+c)/2
    have mb:ρ (γ t)<b:=by dsimp [b];linarith
    have bc:b<c:=by dsimp [b];linarith
    have good:b∈H:=bridge γ b (fun u=>(higher (mem_range_self u)).trans_lt mb)
    exact bc.not_ge (csInf_le ⟨R,lower⟩ good)
  have iffR(r:ℝ):y∈C r ↔ c<r:=by
    refine ⟨fun h=>lt_of_not_ge (fun le=>notYet (mono le h)),?_⟩
    intro gt
    obtain ⟨b,hb,lt⟩:=exists_lt_of_csInf_lt hne gt
    exact mono lt.le hb
  let L:Set M:={z|ρ z≤c}
  let V:=connectedComponentIn L x
  have endIn:y∈V:=original_points_connected_in_closed_sublevel_of_connections_above ρ ct x y (compact _) xc.le yc.le (fun _ gt=>(iffR _).mpr gt)
  have startIn:x∈V:=mem_connectedComponentIn xc.le
  have Yout:y∉closure (C c):=by
    intro inside
    have front:y∈frontier (C c):=⟨inside,fun h=>notYet (interior_subset h)⟩
    exact yc.ne (component_frontier_lies_on_level ct front)
  have cover:V⊆closure (C c) ∪ closure (L\closure (C c)):=by
    intro z hz
    by_cases inn:z∈closure (C c)
    · exact Or.inl inn
    · exact Or.inr (subset_closure ⟨connectedComponentIn_subset L x hz,inn⟩)
  obtain ⟨o,_,inside,outside⟩:=(isPreconnected_closed_iff.mp (show IsPreconnected V from isPreconnected_connectedComponentIn))
    _ _ isClosed_closure isClosed_closure cover ⟨x,startIn,subset_closure (mem_connectedComponentIn xc)⟩ ⟨y,endIn,subset_closure ⟨yc.le,Yout⟩⟩
  have oOut:o∉C c:=by
    intro h
    have op:IsOpen (C c):=(isOpen_lt ct continuous_const).connectedComponentIn
    obtain ⟨z,zz,_,notC⟩:=mem_closure_iff.mp outside _ op h
    exact notC (subset_closure zz)
  exact ⟨c,cr,iffR,endIn,o,component_frontier_lies_on_level ct (show o∈frontier (C c) from ⟨inside,fun h=>oOut (interior_subset h)⟩),inside,outside⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_first_reconnection_radius_has_actual_attachment_point

