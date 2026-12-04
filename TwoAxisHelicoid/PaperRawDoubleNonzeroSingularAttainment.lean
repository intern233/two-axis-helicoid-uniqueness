import TwoAxisHelicoid.PaperPhysicalInverseDiskMinimality
import TwoAxisHelicoid.PaperActualGapBoundaryGradientObstruction
import TwoAxisHelicoid.PaperMissingDiskTangentialGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Finite-distance missing endpoints over nonzero singular values are impossible
for genuine double leaves. The actual one-sided touching minimal disk forces
a nonzero inward slope while convergence of all of its physical tangent planes
forces that very gap derivative to vanish. No removable-end or completeness
hypothesis is added to the raw blowdown atlas. -/
theorem raw_filled_double_cauchy_end_attained_at_every_nonzero_singularity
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
∀ (x:E3) (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x),
      HasDoubleNormalSheets s N a l S L p.position →
      letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
      letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
      letI:=A.removableLeaf_isManifold finer regular reg
      letI:=A.removableLeaf_hausdorff finer regular reg
      letI:=(A.removableLeaf_connected_countable finer regular reg).2.1
      letI:=(A.removableLeaf_connected_countable finer regular reg).1
      letI:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
      let P:=@RemovableLeafPoint.position (A.leaf x) S
      ∀ u:ℕ→RemovableLeafPoint (A.leaf x) S,CauchySeq u → Tendsto (P ∘ u) atTop (𝓝 o) →
        ∃ q,Tendsto u atTop (𝓝 q) := by
  obtain ⟨k,kp,disks⟩ := raw_blowdown_has_uniform_centered_graphs s a shrinks finer A blowup regular hits outside
  obtain ⟨h,lb,_,⟨Q⟩⟩ := disks o so oz
  have hp:0<h := (mul_pos kp (norm_pos_iff.mpr oz)).trans_le lb
  have touching := raw_filled_double_end_has_actual_one_sided_touching_disk hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside so oz hp Q
  have tangents := raw_filled_double_finite_end_tangents_approach_singular_plaque hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside so oz hp Q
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
  have lip := A.filled_leaf_position_nonexpanding finer regular reg
  have sm := (A.removableLeaf_position_immersion finer regular reg).1
  try dsimp only
  intro u cu cv
  by_contra missing
  obtain ⟨C,σ,sg,disks⟩ := touching x reg p dbl u cu missing cv
  obtain ⟨j,r,rp,small,edge,H,_,lh,lift,cw,mw,sw⟩ := (disks univ univ_mem (h/4) (by positivity)).exists
  let c:=Q.basePoint (P (u j))
  let J:= P ∘ H
  have inc : ball c r ⊆ ball (0:ℂ) (h/2) := by
    intro z hz
    have ce : dist c 0 = r := (dist_comm _ _).trans (mem_sphere.mp edge)
    change dist z 0 < h/2
    linarith only [dist_triangle z c 0,ce,show dist z c < r from hz,small]
  have lj:LipschitzOnWith C J (ball c r) := by simpa only [one_mul] using lip.comp_lipschitzOnWith lh
  have geom := A.filled_inverse_horizontal_disk_minimal_equation finer regular reg Q H (ball c r) isOpen_ball
    (fun z hz=>⟨(lift z hz).1,(lift z hz).2.2.2⟩)
  obtain ⟨ε,ep,z,inside,zz,big⟩ := Q.one_sided_touching_minimal_disk_forces_gap_gradients hp rp edge inc J lj
    (fun z hz=>(lift z hz).1) sw sg (fun z hz=>(lift z hz).2.2.1) geom
  have smallGap := missing_disk_gap_gradient_vanishes g P sm Q.heightGap o ((Q.smooth_center_gap hp).of_le (by simp))
    H c 0 rp edge (fun z hz=>(lift z hz).2.2.2) lip lh cw mw sw
    (fun seq cs ms ss => (tangents x reg p dbl seq cs ms ss).2.2) z inside zz
  obtain ⟨n,hn⟩ := (smallGap.eventually (gt_mem_nhds ep)).exists
  exact (big n).asymm hn
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_double_cauchy_end_attained_at_every_nonzero_singularity
