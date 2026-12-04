import TwoAxisHelicoid.PaperOffAxisSingularOriginalSide

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- Spatial support of the rescaled samples belonging to a chosen
part of the original surface. -/
def originalPartBlowdownSupport {M:Type*}(X:ℕ→M→E3)(l:Ultrafilter ℕ)(D:Set M):Set E3:=
  {z|∀U∈𝓝 z,∀ᶠ n in (l:Filter ℕ),∃p∈D,X n p∈U}

theorem originalPartBlowdownSupport_isClosed {M:Type*}(X:ℕ→M→E3)(l:Ultrafilter ℕ)(D:Set M):
    IsClosed (originalPartBlowdownSupport X l D):=by
  rw [←closure_subset_iff_isClosed]
  intro x hx U nb
  obtain ⟨V,sub,op,xv⟩:=_root_.mem_nhds_iff.mp nb
  obtain ⟨y,yv,yd⟩:=mem_closure_iff.mp hx V op xv
  filter_upwards [yd V (op.mem_nhds yv)] with n h
  obtain ⟨p,ind,loc⟩:=h
  exact ⟨p,ind,sub loc⟩

/-- At every off-axis singularity the two limiting fundamental regions
are separated in an open ambient ball, even at neighboring regular
points. Precisely one side contains the whole support in that ball. -/
theorem raw_singular_fundamental_side_supports_separate
    (s:PaperSurface) {a:ℕ→ℝ} (pos:∀n,0<a n) (shrinks:Tendsto a atTop (𝓝 0))
    (l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)
    (u v:s.carrier) (dis:Disjoint (connectedComponentIn s.axisComplement u) (connectedComponentIn s.axisComplement v))
    (cover:s.axisComplement=connectedComponentIn s.axisComplement u∪connectedComponentIn s.axisComplement v)
    (L:Set E3)(hits:∀x∈L,∀V∈𝓝 x,∀ᶠ n in atTop,∃p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (z:E3)(off:z∉x1Axis∪x3Axis)
    (singular:∀V∈𝓝 z,∀K:ℝ,∀ᶠ n in atTop,∃p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V ∧
        K < surfaceCurvatureScale (fun t=>a n • s.position t) p):
    let X:=fun n (p:s.carrier)=>a n • coordinateToEuclidean (s.position p)
    let K:=fun w=>originalPartBlowdownSupport X l (connectedComponentIn s.axisComplement w)
    ∃r:ℝ,0<r ∧ ((ball z r∩L⊆K u ∧ Disjoint (ball z r) (K v)) ∨
      (ball z r∩L⊆K v ∧ Disjoint (ball z r) (K u))):=by
  dsimp only
  obtain ⟨r,rp,w,choice,side⟩:=raw_off_axis_singular_has_single_original_side s pos shrinks l finer u v cover z off singular
  have inside:ball z r∩L⊆originalPartBlowdownSupport
      (fun n (p:s.carrier)=>a n • coordinateToEuclidean (s.position p)) l (connectedComponentIn s.axisComplement w):=by
    intro y hy U nb
    filter_upwards [side,finer (hits y hy.2 (U∩ball z r) (inter_mem nb (isOpen_ball.mem_nhds hy.1)))] with n one near
    obtain ⟨p,pu,pb⟩:=near
    exact ⟨p,one p pb,pu⟩
  have excludes(t:s.carrier)(d:Disjoint (connectedComponentIn s.axisComplement w) (connectedComponentIn s.axisComplement t)):
      Disjoint (ball z r) (originalPartBlowdownSupport
        (fun n (p:s.carrier)=>a n • coordinateToEuclidean (s.position p)) l (connectedComponentIn s.axisComplement t)):=by
    apply Set.disjoint_left.mpr
    intro y loc supp
    obtain ⟨n,one,⟨p,pt,pb⟩⟩:=(side.and (supp _ (isOpen_ball.mem_nhds loc))).exists
    exact Set.disjoint_left.mp d (one p pb) pt
  refine ⟨r,rp,?_⟩
  rcases choice with rfl|rfl
  · exact Or.inl ⟨inside,excludes _ dis⟩
  · exact Or.inr ⟨inside,excludes _ dis.symm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_singular_fundamental_side_supports_separate
