import TwoAxisHelicoid.PaperRawFilledDoubleCurvatureDecay
import TwoAxisHelicoid.PaperPhysicalCriticalMorseChart
import TwoAxisHelicoid.PaperMorseDiskSublevelComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Every sufficiently close critical point of the actual physical distance
on a double-sheeted filled leaf is a disk minimum. Each sufficiently small
sublevel about its critical value has a compact full component containing
the point; the coordinate represents that entire component by a round disk. -/
theorem raw_filled_double_nearby_radial_critical_components_are_disks
    {s:PaperSurface} {N:s.carrier→E3}
    (hN_cont:Continuous N) (hN_unit:∀ p,‖N p‖=1)
    (hN_perp:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫=0)
 (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V)
    {o:E3} (so:o∈S) (oz:o≠0) :
    ∃ ρ:ℝ,0<ρ ∧ ∀ (x:E3) (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x),
      HasDoubleNormalSheets s N a l S L p.position →
      letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
      letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
      letI:=A.removableLeaf_isManifold finer regular reg
      letI:=A.removableLeaf_hausdorff finer regular reg
      letI:=(A.removableLeaf_connected_countable finer regular reg).2.1
      letI:=(A.removableLeaf_connected_countable finer regular reg).1
      letI:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
      let P:=@RemovableLeafPoint.position (A.leaf x) S
      ∀ c:RemovableLeafPoint (A.leaf x) S,∀ b∈ball o ρ,∃ δ:ℝ,0<δ ∧
      ∀ q∈connectedComponentIn (P ⁻¹' ball o ρ) c,dist (P q) b<δ →
      let e:=chartAt ℂ q
      fderiv ℝ (fun z=>‖P (e.symm z)-b‖^2) (e q)=0 →
      ∃ J:OpenPartialHomeomorph (RemovableLeafPoint (A.leaf x) S) ℂ,
        q∈J.source ∧ J q=0 ∧ (∀ᶠ w in 𝓝 q,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ J w) ∧
        (∀ᶠ z in 𝓝 (0:ℂ),ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ J.symm z) ∧
        (∀ᶠ w in 𝓝 q,‖P w-b‖^2=‖P q-b‖^2+‖J w‖^2) ∧
        ∃ t:ℝ,0<t ∧ ball (0:ℂ) t⊆J.target ∧ ∀ r:ℝ,0<r → r<t →
          let K:=connectedComponentIn {w|‖P w-b‖^2≤‖P q-b‖^2+r^2} q
          K=J.symm '' closedBall (0:ℂ) r ∧ IsCompact K := by
  obtain ⟨ρ,pr,decay⟩:=raw_filled_double_curvature_times_distance_tends_to_zero hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside so oz
  refine ⟨ρ,pr,?_⟩
  intro x reg p dbl
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.removableLeaf_hausdorff finer regular reg
  let _:=(A.removableLeaf_connected_countable finer regular reg).2.1
  let _:=(A.removableLeaf_connected_countable finer regular reg).1
  let g:=A.removableLeafInducedMetric finer regular reg
  let _:=intrinsicSurfaceMetric g
  let P:=@RemovableLeafPoint.position (A.leaf x) S
  try dsimp only
  intro c b hb
  obtain ⟨δ,dp,small⟩:=decay x reg p dbl c b hb (1/2) (by norm_num)
  refine ⟨δ,dp,?_⟩
  intro q hq near crit
  let Y:=@RemovableLeafPoint.cartesian (A.leaf x) S
  have eq(u):coordinateToEuclidean (Y u)=P u:=surfaceEuclidean_toCartesian _
  obtain ⟨_,_,rg,mn⟩:=A.filled_leaf_minimal_data finer regular reg
  have tiny:‖coordinateToEuclidean (Y q)-b‖*surfaceCurvatureScale Y q≤1/2:=by
    rw [eq,←dist_eq_norm]
    exact (small q hq near).le
  have critical:fderiv ℝ (fun z=>‖coordinateToEuclidean (Y ((chartAt ℂ q).symm z))-b‖^2) ((chartAt ℂ q) q)=0:=by
    simpa only [eq] using crit
  obtain ⟨J,src,center,smooth,back,model⟩:=physical_squared_distance_has_smooth_minimum_chart Y q b (rg q) (mn q) tiny critical
  simp only [eq] at model
  obtain ⟨t,tp,tar,levels⟩:=disk_coordinate_recovers_entire_sublevel_component (f:=fun u=>‖P u-b‖^2) J src center model
  exact ⟨J,src,center,smooth,back,model,t,tp,tar,levels⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_double_nearby_radial_critical_components_are_disks
