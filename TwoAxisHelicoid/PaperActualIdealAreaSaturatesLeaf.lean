import TwoAxisHelicoid.PaperAngularFiberOnWholeLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Function Filter Topology
open scoped Topology ContDiff Manifold
/-- Actual normalized area concentration from every neighborhood of one
ideal angle is preserved along the entire connected regular geometric leaf. -/
theorem actual_collar_angular_mass_saturates_entire_regular_leaf
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) {r R:ℝ} (rp:0<r)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}) (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shr:Tendsto a (l:Filter ℕ) (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (zero:(0:E3)∈P)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (u:ℂ) {x:E3} (reg:x∈L \ P):
    let T:=fun V:Set ℂ=>{q:s.carrier|j q∈d.source ∧ d (j q)∈V}
    (∀V∈𝓝 u,x∈areaConcentrationSet (s.rescaledAreaFrom (T V) a) (l:Filter ℕ)) →
      ∀y∈A.leaf x,∀V∈𝓝 u,y∈areaConcentrationSet (s.rescaledAreaFrom (T V) a) (l:Filter ℕ):=by
  intro T
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have ctrl(y:E3)(off:y∉P):PhysicalIdealAngleControl a l y u T:=by
    obtain ⟨V,nv,B,bound⟩:=regular y off
    exact actual_collar_has_ideal_component_control s hs j jp normal hS d hd core rp target lim A.positive shr (x:=y)
      (fun eq=>off (eq.symm ▸ zero)) ⟨V,nv,B,finer bound⟩ u
  have equiv(y:E3)(hy:y∈L \ P): (∀V∈𝓝 u,y∈areaConcentrationSet (s.rescaledAreaFrom (T V) a) (l:Filter ℕ)) ↔
      A.HasIdealAngularNormalFiber u T y:=A.angular_concentration_iff_normal_fiber nc un orth finer regular hits outside hy (ctrl y hy.2)
  intro first y hy
  exact (equiv y (A.leaf_subset_regular reg hy)).mpr
    (A.ideal_angular_fiber_everywhere_on_actual_leaf nc un orth finer regular hits outside reg
      (fun w hw=>ctrl w (A.leaf_subset_regular reg hw).2) ((equiv x reg).mp first) y hy)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_collar_angular_mass_saturates_entire_regular_leaf
