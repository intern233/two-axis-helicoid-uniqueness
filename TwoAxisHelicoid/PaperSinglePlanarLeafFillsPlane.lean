import TwoAxisHelicoid.PaperSingleFlatLeafPlaneExtension
import TwoAxisHelicoid.PaperParallelLeafClosure
import TwoAxisHelicoid.PaperNonflatHalfstableLeafCrossesPlanes
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function InnerProductSpace Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Every individual flat regular leaf fills its affine plane away from
the singular set, if that plane meets the singular set in a countable
set. Other leaves may have arbitrary curvature or multiplicity. -/
theorem raw_one_flat_leaf_fills_its_plane {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {x n:E3} (reg:x∈L\S) (unit:‖n‖=1)
    (orth:∀ y∈A.leaf x,∀ v∈A.tangentPlane y,⟪coordinateToEuclidean v,n⟫_ℝ=0)
    (count:(S ∩ {y:E3|⟪y,n⟫_ℝ=⟪x,n⟫_ℝ}).Countable):
    A.leaf x={y:E3|⟪y,n⟫_ℝ=⟪x,n⟫_ℝ}\S := by
  exact raw_single_flat_leaf_fills_plane_of_preconnected finer A bounded hits outside reg unit orth
    (isPathConnected_plane_sdiff_of_countable_slice unit count).isConnected.isPreconnected

/-- One genuine flat leaf whose affine plane contains the singular origin
forces every half-stable regular leaf to be flat. The other leaves are
not assumed planar, proper, or complete in their unweighted metric. -/
theorem BlowdownRegularAtlas.halfstable_leaf_planar_when_origin_plane_exists
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (atOrigin:(0:E3)∈S) (iso:S⊆{0})
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {p n:E3} (preg:p∈L\S) (un:‖n‖=1) (originPlane:⟪p,n⟫_ℝ=0)
    (flat:∀ y∈A.leaf p,∀ v∈A.tangentPlane y,⟪coordinateToEuclidean v,n⟫_ℝ=0)
    {c:ℝ} (half:1/2≤c) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    let g:=A.intrinsicLeafInducedMetric reg
    (∀ u:IntrinsicBlowdownLeaf A x→ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
      0 ≤ intrinsicJacobiEnergy g (fun p=>c*(-2*surfaceGaussianCurvature g p)) u) →
      ∃ m:E3,‖m‖=1 ∧ ∀ y∈A.leaf x,∀ v∈A.tangentPlane y,⟪coordinateToEuclidean v,m⟫_ℝ=0 := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  dsimp only
  intro stable
  by_contra nf
  have tgt:=A.nonflat_isolated_halfstable_leaf_crosses_every_plane finer reg atOrigin iso bounded hits outside nf half stable
  obtain ⟨⟨y,hy,neg⟩,⟨z,hz,pos⟩⟩:=tgt.2 n un
  let h:=fun q:IntrinsicBlowdownLeaf A x=>⟪n,q.position⟫_ℝ
  have ch:Continuous h:=(innerSL ℝ n).continuous.comp (A.intrinsicLeaf_position_continuous reg)
  obtain ⟨q,zero⟩:=intermediate_value_univ₂ (a:=(⟨y,hy⟩:IntrinsicBlowdownLeaf A x)) (b:=⟨z,hz⟩) ch
    (continuous_const (y:=(0:ℝ))) neg.le pos.le
  have count:S.Countable:=(countable_singleton (0:E3)).mono iso
  have whole:=raw_one_flat_leaf_fills_its_plane finer A bounded hits outside preg un flat
    (count.mono inter_subset_left)
  have shared:q.position∈A.leaf p:=by
    rw [whole]
    refine ⟨?_,(A.leaf_subset_regular reg q.mem_leaf).2⟩
    change ⟪q.position,n⟫_ℝ=⟪p,n⟫_ℝ
    exact (real_inner_comm _ _).trans (zero.trans originPlane.symm)
  rcases A.leaf_eq_or_disjoint x p with same|disj
  · exact nf ⟨n,un,fun y hy=>flat y (same ▸ hy)⟩
  · exact Set.disjoint_left.mp disj q.mem_leaf shared

end TwoAxisHelicoid.Paper
