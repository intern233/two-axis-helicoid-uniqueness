import TwoAxisHelicoid.PaperActualCrossingArcs
import TwoAxisHelicoid.PaperUniformSquareArcIntersection

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold

/-- A local flat square centered on a nonconstant-height regular leaf cannot be a
uniform limit of continuous disks missing the original rescaled surfaces.
The limit leaf can have a critical point at the level of the square. -/
theorem BlowdownRegularAtlas.raw_surfaces_meet_approximating_planar_square
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    {x:E3} (reg:x∈L\S) (T:E3≃L[ℝ](Fin 3→ℝ))
    (varies:∃p q:IntrinsicBlowdownLeaf A x,T p.position 2≠T q.position 2)
    (y:IntrinsicBlowdownLeaf A x) (D:C(unitInterval×unitInterval,E3)) {r:ℝ} (rp:0<r)
    (left:∀v,T (D (0,v)) 0=T y.position 0-r) (right:∀v,T (D (1,v)) 0=T y.position 0+r)
    (front:∀u,T (D (u,0)) 1=T y.position 1-r) (back:∀u,T (D (u,1)) 1=T y.position 1+r)
    (height:∀p,T (D p) 2=T y.position 2)
    (D':ℕ→C(unitInterval×unitInterval,E3)) (limit:TendstoUniformly (fun j p=>D' j p) D (l:Filter ℕ)):
    ∀ᶠ j in (l:Filter ℕ),∃ (p:unitInterval×unitInterval) (q:s.carrier),D' j p=a j • coordinateToEuclidean (s.position q):=by
  let H: E3→L[ℝ]ℝ:=(ContinuousLinearMap.proj 2).comp T.toContinuousLinearMap
  let V:Set E3:={z|T y.position 0-r<T z 0 ∧ T z 0<T y.position 0+r ∧
    T y.position 1-r<T z 1 ∧ T z 1<T y.position 1+r}
  have ct(i:Fin 3):Continuous (fun z=>T z i):=(continuous_apply i).comp T.continuous
  have op:IsOpen V:=(isOpen_lt continuous_const (ct 0)).inter ((isOpen_lt (ct 0) continuous_const).inter
    ((isOpen_lt continuous_const (ct 1)).inter (isOpen_lt (ct 1) continuous_const)))
  have mem:y.position∈V:=⟨by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨γ,G,inside,lo,hi,actual,conv⟩:=A.nonconstant_height_gives_actual_crossing_arcs reg H varies y (op.mem_nhds mem)
  have box (t:unitInterval):γ t∈V:=inside (mem_range_self t)
  have touch:=uniformly_approximated_square_arc_intersect (⇑T) T.continuous T.injective D' G limit conv
    (fun v t=>by rw [left]; exact (box t).1) (fun v t=>by rw [right];exact (box t).2.1)
    (fun u t=>by rw [front];exact (box t).2.2.1) (fun u t=>by rw [back];exact (box t).2.2.2)
    (fun p=>by rw [height];exact lo) (fun p=>by rw [height];exact hi)
  filter_upwards [touch] with j hj
  obtain ⟨p,t,eq⟩:=hj
  obtain ⟨q,hq⟩:=actual j t
  exact ⟨p,q,eq.trans hq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.raw_surfaces_meet_approximating_planar_square

