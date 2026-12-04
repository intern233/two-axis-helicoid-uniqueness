import TwoAxisHelicoid.PaperActualSecondaryConcentrationPlaneAtlas
import TwoAxisHelicoid.PaperCentralLimitPlaneDeterminesAllDoubleNormals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- Every first noncompactifiable isolated-origin limit supplies a single orientation
and physical grid, with both genuine graph disks and actual normal convergence
on arbitrarily prescribed position-dependent second scales. -/
theorem raw_no_fill_simultaneous_secondary_plane_events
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
    ∃n:E3,∃un:‖n‖=1,∃g:ℕ→E3,
      (∀x:E3,inner ℝ x n=0→∀r:ℝ,0<r→∃k:ℕ,dist (g k) x<r) ∧
      (∀y,HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l P L y→
        A.leaf y={z:E3|inner ℝ z n=inner ℝ y n} \ P) ∧
      ∀i z,∀ᶠ j in (l:Filter ℕ),equatorialSecondaryDiskEvent s a un i z j ∧
        equatorialSecondaryNormalEvent s (N ∘ coordinateToEuclidean ∘ s.position) a n g i z j:=by
  obtain ⟨n,T,un,_,zt,mass,fib,plane⟩:=raw_no_conformal_fill_forces_complete_parallel_concentration_planes s hs normal hS no finer shrinks A iso regular hits outside
  have planes(y:E3)(hy:inner ℝ y n=0)(out:y∉P):A.leaf y={z:E3|inner ℝ z n=0} \ P:=by
    simpa only [hy] using plane y (hy.symm ▸ zt) out
  have mult(y:E3)(hy:inner ℝ y n=0)(out:y∉P):A.HasUnboundedNormalFiber y:=(fib y out).mp (hy.symm ▸ zt)
  have sup(y:E3)(hy:inner ℝ y n=0):y∈L:=by
    apply actual_concentration_point_mem_limit finer outside
    rw [mass];change inner ℝ y n∈T;exact hy.symm ▸ zt
  have flat:=A.flat_plane_of_concentration_leaves iso un sup planes
  obtain ⟨m,_,others,central⟩:=raw_no_conformal_fill_forces_parallel_double_planes_at_isolated_origin s hs normal hS no finer shrinks A iso regular hits outside
  obtain ⟨g,perp,nz,dense⟩:=exists_dense_nonzero_equatorial_grid un
  refine ⟨n,un,g,dense,A.convert_parallel_double_plane_normal iso un planes others central,?_⟩
  obtain ⟨nc,uN,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have rows:=A.secondary_material_disks_for_equatorial_position nc uN orth finer iso regular hits outside un planes mult
  intro i z
  exact (equatorialSecondaryDiskEvent_eventually un rows i z).and (A.equatorialSecondaryNormalEvent_eventually finer iso regular hits outside _ uN orth flat g perp nz i z)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_fill_simultaneous_secondary_plane_events
