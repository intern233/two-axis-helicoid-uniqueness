import TwoAxisHelicoid.PaperNearbyLeafCentralTransverseHit
import TwoAxisHelicoid.PaperAccumulatingRegularTransverseFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold
theorem BlowdownRegularAtlas.no_other_limit_leaves_near_bounded_area
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {x:E3} (hx:x∈L \ P)
    (non:x∉areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)):
    ∀ᶠ y in 𝓝 x,y∈L→y∈A.leaf x:=by
  let n:=euclideanUnitChartNormal (A.patches x hx).position 0
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have isolated:¬(∀ε>0,∃t:ℝ,x+t • n∈L ∧ t≠0 ∧ |t|<ε):=fun crowd=>non
    (A.accumulating_limit_normal_heights_force_area_concentration nc un orth finer regular hits outside hx crowd)
  push Not at isolated
  obtain ⟨ε,ep,empty⟩:=isolated
  obtain ⟨r,rp,meet⟩:=A.nearby_limit_leaf_hits_central_normal_line finer regular hits outside hx
  obtain ⟨v,vp,away⟩:=Metric.mem_nhds_iff.mp (A.closedS.isOpen_compl.mem_nhds hx.2)
  let ρ:=min (min r v) (ε/200)
  have ρp:0<ρ:=lt_min (lt_min rp vp) (by positivity)
  filter_upwards [ball_mem_nhds x ρp] with y near yl
  have dy:=mem_ball.mp near
  have yr:y∈L \ P:=⟨yl,away (mem_ball.mpr (dy.trans_le ((min_le_left _ _).trans (min_le_right _ _))))⟩
  obtain ⟨t,short,there⟩:=meet y ⟨yl,mem_ball.mpr (dy.trans_le ((min_le_left _ _).trans (min_le_left _ _)))⟩
  have small:=dy.trans_le (min_le_right _ _)
  have tl:|t|<ε:=by linarith only [short,small,ep]
  have zero:t=0:=by
    by_contra ne
    exact (not_le_of_gt tl) (empty t (A.leaf_subset_regular yr there).1 ne)
  have xy:x∈A.leaf y:=by simpa only [zero,zero_smul,add_zero] using there
  rcases A.leaf_eq_or_disjoint x y with eq|dis
  · exact eq.symm ▸ A.mem_leaf_self y
  · exact False.elim (disjoint_left.mp dis (A.mem_leaf_self x) xy)
theorem BlowdownRegularAtlas.closure_of_regular_leaf_outside_concentration
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {v x:E3} (vr:v∈L \ P) (xc:x∈closure (A.leaf v)) (out:x∉P)
    (non:x∉areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)):x∈A.leaf v:=by
  have live:x∈L:=A.closedL.closure_eq ▸ (closure_mono (fun z h=>(A.leaf_subset_regular vr h).1) xc)
  have near:=A.no_other_limit_leaves_near_bounded_area finer regular hits outside ⟨live,out⟩ non
  obtain ⟨y,hold,yv⟩:=mem_closure_iff_nhds.mp xc {y:E3|y∈L→y∈A.leaf x} near
  have yx:y∈A.leaf x:=hold (A.leaf_subset_regular vr yv).1
  rcases A.leaf_eq_or_disjoint x v with eq|dis
  · exact eq ▸ A.mem_leaf_self x
  · exact False.elim (disjoint_left.mp dis yx yv)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.no_other_limit_leaves_near_bounded_area
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.closure_of_regular_leaf_outside_concentration
