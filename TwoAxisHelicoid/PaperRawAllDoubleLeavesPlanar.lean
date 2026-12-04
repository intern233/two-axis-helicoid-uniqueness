import TwoAxisHelicoid.PaperRawDoubleCurvatureZeroOffOrigin
import TwoAxisHelicoid.PaperRadialLeafAffinePlane
import TwoAxisHelicoid.PaperRawFilledLeafPlanarity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal NNReal Matrix
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Every genuinely double regular leaf of an arbitrary original raw blowdown
lies in one actual affine plane. There is no condition on the number or the
positions of the singular points. -/
theorem raw_every_physical_double_leaf_lies_in_one_affine_plane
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
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) :
  ∀ (x:E3) (_reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x),
    HasDoubleNormalSheets s N a l S L p.position →
    ∃ (n:Fin 3→ℝ) (d:ℝ), n ⬝ᵥ n=1 ∧ ∀ y∈A.leaf x, n ⬝ᵥ WithLp.ofLp y=d := by
  intro x reg p dbl
  have flat:=raw_filled_double_curvature_vanishes_at_all_nonzero_positions hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside x reg p dbl
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  obtain ⟨q,nz⟩:=A.regular_leaf_contains_nonzero_position reg
  apply A.flat_curvature_germ_yields_global_affine_plane reg q
  have pc:=A.intrinsicLeaf_position_continuous reg
  have near : ∀ᶠ t:IntrinsicBlowdownLeaf A x in 𝓝 q,t.position≠0 :=
    pc.continuousAt.eventually (isOpen_ne.mem_nhds nz)
  filter_upwards [near] with t tn
  exact (A.curvature_of_regular_point_in_filled_leaf finer regular reg t).symm.trans (flat t.toRemovable tn)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_every_physical_double_leaf_lies_in_one_affine_plane
