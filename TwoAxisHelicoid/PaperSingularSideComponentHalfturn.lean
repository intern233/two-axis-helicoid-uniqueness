import TwoAxisHelicoid.PaperSingularFundamentalSideSupports

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

private theorem maps_side_support {M:Type*}(X:ℕ→M→E3)(l:Ultrafilter ℕ){D W:Set M}
    {f:M→M}{T:E3→E3}(ct:Continuous T)(move:∀n p,X n (f p)=T (X n p))(fg:MapsTo f D W):
    MapsTo T (originalPartBlowdownSupport X l D) (originalPartBlowdownSupport X l W):=by
  intro x hx V nb
  filter_upwards [hx (T ⁻¹' V) (ct.continuousAt.preimage_mem_nhds nb)] with n h
  obtain ⟨p,pd,pv⟩:=h
  exact ⟨f p,fg pd,move n p ▸ pv⟩

private theorem original_connected_component_swapped {M:Type*}[TopologicalSpace M]
    (D:Set M)(u v:M)(cover:D=connectedComponentIn D u∪connectedComponentIn D v)
    (f:M→M)(keep:MapsTo f D D)(swap:∀p∈D,f p∉connectedComponentIn D p):
    MapsTo f (connectedComponentIn D u) (connectedComponentIn D v) ∧
      MapsTo f (connectedComponentIn D v) (connectedComponentIn D u):=by
  constructor
  · intro x inU
    have dx:=connectedComponentIn_subset D u inU
    have inc:=keep dx
    rw [cover] at inc
    exact inc.resolve_left (fun h=>swap x dx ((connectedComponentIn_eq inU) ▸ h))
  · intro x inV
    have dx:=connectedComponentIn_subset D v inV
    have inc:=keep dx
    rw [cover] at inc
    exact inc.resolve_right (fun h=>swap x dx ((connectedComponentIn_eq inV) ▸ h))

private theorem exchanged_closed_sides_forbid_connected_pair
    {K₁ K₂ C:Set E3}(c₁:IsClosed K₁)(c₂:IsClosed K₂)(conn:IsPreconnected C)
    (side:∀z∈C,(z∈K₁ ∧ z∉K₂) ∨ (z∈K₂ ∧ z∉K₁))
    (T:E3→E3)(s₁:MapsTo T K₁ K₂)(s₂:MapsTo T K₂ K₁):
    ∀x∈C,T x∉C:=by
  intro x hx hTx
  have cover:C⊆K₁ᶜ∪K₂ᶜ:=fun z hz=>(side z hz).elim (fun h=>Or.inr h.2) (fun h=>Or.inl h.2)
  have deny:(C∩K₁ᶜ).Nonempty → (C∩K₂ᶜ).Nonempty → False:=by
    intro l r
    obtain ⟨z,zc,z₁,z₂⟩:=conn _ _ c₁.isOpen_compl c₂.isOpen_compl cover l r
    exact (side z zc).elim (fun h=>z₁ h.1) (fun h=>z₂ h.1)
  rcases side x hx with h|h
  · have no:T x∉K₁:=(side _ hTx).elim (fun e=>False.elim (e.2 (s₁ h.1))) (fun e=>e.2)
    exact deny ⟨_,hTx,no⟩ ⟨_,hx,h.2⟩
  · have no:T x∉K₂:=(side _ hTx).elim (fun e=>e.2) (fun e=>False.elim (e.2 (s₂ h.1)))
    exact deny ⟨_,hx,h.2⟩ ⟨_,hTx,no⟩

/-- An off-axis connected set of true singular points is disjoint
from its half-turn about either of the two original lines. This does
not require the existence of a full plane at any of its points. -/
theorem raw_off_axis_connected_singular_set_disjoint_original_halfturns
    (s:PaperSurface)(hor:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vert:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}(pos:∀n,0<a n)(shrinks:Tendsto a atTop (𝓝 0))(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)
    (S:Set E3)(blowup:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ n in atTop,∃p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V ∧
        K < surfaceCurvatureScale (fun t=>a n • s.position t) p)
    (C:Set E3)(sub:C⊆S \ (x1Axis∪x3Axis))(conn:IsPreconnected C):
    ∀x∈C,halfTurnX_E3 x∉C ∧ halfTurnZ_E3 x∉C:=by
  obtain ⟨u,v,f,g,_,_,dis,cover,_,_,_,_,fm,gm,fs,gs,_⟩:=paper_axis_component_halfTurn_actions s hor vert
  let X(n:ℕ)(q:s.carrier):=a n • coordinateToEuclidean (s.position q)
  let K(w:s.carrier):=originalPartBlowdownSupport X l (connectedComponentIn s.axisComplement w)
  have hits(z:E3)(hz:z∈S)(V:Set E3)(nb:V∈𝓝 z):∀ᶠ n in atTop,∃p:s.carrier,X n p∈V:=
    (blowup z hz V nb 0).mono fun _ h=>by obtain ⟨p,inc,_⟩:=h;exact ⟨p,inc⟩
  have side(z:E3)(inc:z∈C):(z∈K u ∧ z∉K v) ∨ (z∈K v ∧ z∉K u):=by
    obtain ⟨r,rp,choice⟩:=raw_singular_fundamental_side_supports_separate s pos shrinks l finer u v dis cover S hits z (sub inc).2 (blowup z (sub inc).1)
    have inside:z∈ball z r:=mem_ball_self rp
    exact choice.elim (fun h=>Or.inl ⟨h.1 ⟨inside,(sub inc).1⟩,Set.disjoint_left.mp h.2 inside⟩)
      (fun h=>Or.inr ⟨h.1 ⟨inside,(sub inc).1⟩,Set.disjoint_left.mp h.2 inside⟩)
  have sx:=original_connected_component_swapped s.axisComplement u v cover f (fun p hp=>by
    simpa [PaperSurface.axisComplement,fm,halfTurnX] using hp) fs
  have sz:=original_connected_component_swapped s.axisComplement u v cover g (fun p hp=>by
    simpa [PaperSurface.axisComplement,gm,halfTurnZ] using hp) gs
  have fx(n:ℕ)(p:s.carrier):X n (f p)=halfTurnX_E3 (X n p):=by change a n • coordinateToEuclidean (s.position (f p))=halfTurnX_E3 (a n • coordinateToEuclidean (s.position p));rw [fm,map_smul,halfTurnX_E3_coord]
  have gz(n:ℕ)(p:s.carrier):X n (g p)=halfTurnZ_E3 (X n p):=by change a n • coordinateToEuclidean (s.position (g p))=halfTurnZ_E3 (a n • coordinateToEuclidean (s.position p));rw [gm,map_smul,halfTurnZ_E3_coord]
  have mk(T:E3→E3){h:s.carrier→s.carrier}(ct:Continuous T)(eq:∀n p,X n (h p)=T (X n p))
      (s₁:MapsTo h (connectedComponentIn s.axisComplement u) (connectedComponentIn s.axisComplement v))
      (s₂:MapsTo h (connectedComponentIn s.axisComplement v) (connectedComponentIn s.axisComplement u)):
      ∀x∈C,T x∉C:=
    exchanged_closed_sides_forbid_connected_pair (originalPartBlowdownSupport_isClosed X l _)
      (originalPartBlowdownSupport_isClosed X l _) conn side T (maps_side_support X l ct eq s₁) (maps_side_support X l ct eq s₂)
  intro x hx
  exact ⟨mk _ halfTurnX_E3.continuous fx sx.1 sx.2 x hx,mk _ halfTurnZ_E3.continuous gz sz.1 sz.2 x hx⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_off_axis_connected_singular_set_disjoint_original_halfturns
