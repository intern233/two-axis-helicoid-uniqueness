import TwoAxisHelicoid.PaperPhysicalHeightGapBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- Every nonhorizontal primary limit leaf in the isolated-origin non-fill case
approaches an entire bounding plane at finite spatial positions; all intermediate
heights are represented on the leaf and carry no concentration. -/
theorem raw_noncompactifiable_isolated_leaf_has_full_adjacent_boundary_plane
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
            IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (iso:P⊆{0})
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    ∃n:E3,∃T:Set ℝ,‖n‖=1 ∧ IsClosed T ∧ 0∈T ∧
      areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)={y:E3|inner ℝ y n∈T} ∧
      ∀x∈L \ P,A.leaf x≠{z:E3|inner ℝ z n=inner ℝ x n} \ P→
        (∀y∈A.leaf x,inner ℝ y n∉T) ∧ ∃t∈T,
          ({z:E3|inner ℝ z n=t}⊆closure (A.leaf x)) ∧
          ((∀y∈A.leaf x,t < inner ℝ y n) ∨ (∀y∈A.leaf x,inner ℝ y n<t)) ∧
          ∀b∈Ioo (min (inner ℝ x n) t) (max (inner ℝ x n) t),b∉T ∧ ∃y∈A.leaf x,inner ℝ y n=b:=by
  obtain ⟨n,T,un,cl,zt,mass,_,plane⟩:=raw_no_conformal_fill_forces_complete_parallel_concentration_planes s hs normal hS no finer shrinks A iso regular hits outside
  have planes(y:E3)(hy:inner ℝ y n=0)(out:y∉P):A.leaf y={z:E3|inner ℝ z n=0} \ P:=by
    simpa only [hy] using plane y (hy.symm ▸ zt) out
  obtain ⟨m,_,other,central⟩:=raw_no_conformal_fill_forces_parallel_double_planes_at_isolated_origin s hs normal hS no finer shrinks A iso regular hits outside
  have double:=A.convert_parallel_double_plane_normal iso un planes other central
  obtain ⟨nc,uN,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  exact ⟨n,T,un,cl,zt,mass,fun _ xr np=>A.nonhorizontal_leaf_accumulates_on_an_adjacent_concentration_plane finer iso regular hits outside nc uN orth un zt mass plane double xr np⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_noncompactifiable_isolated_leaf_has_full_adjacent_boundary_plane
