import TwoAxisHelicoid.PaperEntireRegularLeafFixesAllPlaneDirections
import TwoAxisHelicoid.PaperRawSingularSetCommonUniformHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold
theorem ActualRegularOffsetPlane.singular_leaves_share_its_fixed_normal
    {s:PaperSurface}{a:ℕ→ℝ}{n:E3}(B:ActualRegularOffsetPlane s a n)
    (un:‖n‖=1) (shrinks:Tendsto a atTop (𝓝 0))
    {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N):
    ∀o∈B.P,o≠0→∃x∈B.L \ B.P,HasPuncturedMinimalDiskAt (B.atlas.leaf x) o ∧
      B.atlas.leaf x={z:E3|inner ℝ n z=inner ℝ n o} \ B.P:=by
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  intro o os nz
  obtain ⟨m,mu,all⟩:=raw_nonzero_singularities_share_complete_parallel_physical_planes nc nu orth a shrinks B.finer B.atlas B.singular B.regular B.hits B.outside ⟨o,os,nz⟩
  obtain ⟨x,xr,atO,_,plane,cl⟩:=all o os nz
  have center:inner ℝ m x=inner ℝ m o:=((Set.ext_iff.mp plane x).mp (B.atlas.mem_leaf_self x)).1
  have pm:B.atlas.leaf x={z:E3|inner ℝ z m=inner ℝ x m} \ B.P:=by simpa only [real_inner_comm m,real_inner_comm m x] using (plane.trans (by rw [center]))
  have pn:=B.reorient_affine_leaf un mu pm
  have oc:o∈closure (B.atlas.leaf x):=(Set.ext_iff.mp cl o).mpr rfl
  have sub:B.atlas.leaf x⊆{z:E3|inner ℝ z n=inner ℝ x n}:=by rw [pn];exact sdiff_subset
  have level:inner ℝ o n=inner ℝ x n:=closure_minimal sub (isClosed_eq (continuous_id.inner continuous_const) continuous_const) oc
  refine ⟨x,xr,atO,?_⟩
  rw [pn,←level]
  simp only [real_inner_comm n]
theorem ActualRegularOffsetPlane.singular_secants_use_its_fixed_normal
    {s:PaperSurface}{a:ℕ→ℝ}{n:E3}(B:ActualRegularOffsetPlane s a n)
    (un:‖n‖=1) (shrinks:Tendsto a atTop (𝓝 0))
    {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N):
    ∃δ C:ℝ,0<δ ∧ 0<C ∧ ∀o∈B.P,o≠0→∀y∈B.P,dist y o<δ*‖o‖→
      dist y o≤C*|inner ℝ n (y-o)|:=by
  exact raw_short_singular_secants_of_prescribed_plane_normal s a shrinks B.finer B.atlas B.singular B.regular B.hits B.outside un
    (B.singular_leaves_share_its_fixed_normal un shrinks normal)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualRegularOffsetPlane.singular_leaves_share_its_fixed_normal
#print axioms TwoAxisHelicoid.Paper.ActualRegularOffsetPlane.singular_secants_use_its_fixed_normal
