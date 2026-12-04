import TwoAxisHelicoid.PaperFilledDoubleCurvatureEstimate
import TwoAxisHelicoid.PaperLeafPlanarCurvatureGerm
import TwoAxisHelicoid.PaperRawSingularStableDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology Matrix InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

section Compare
variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (reg:x∈L \ S)
/-- At an original regular point the curvature in the smooth filled
atlas agrees with the curvature in the original leaf atlas. -/
theorem BlowdownRegularAtlas.curvature_of_regular_point_in_filled_leaf :
    letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
    letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    ∀ q:IntrinsicBlowdownLeaf A x,
      surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) q.toRemovable=
      surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q := by
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let i:=IntrinsicBlowdownLeaf.toRemovable (A:=A) (x:=x)
  let Y:=@RemovableLeafPoint.cartesian (A.leaf x) S
  obtain ⟨_,_,hr,minimal⟩:=A.filled_leaf_minimal_data finer regular reg
  intro q
  let e:=chartAt ℂ q
  have src:q∈e.source:=mem_chart_source ℂ q
  have dom:e q∈e.target:=e.map_source src
  have ci:Continuous i:=(A.regularLeaf_openEmbedding_in_removableLeaf finer regular reg).continuous
  have h:=continuous_minimal_parameter_curvature_scale hr minimal (s:=i ∘ e.symm) e.open_target dom
    (ci.continuousAt.comp (e.symm.continuousAt dom))
    (fun w hw=>(A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ q)).1 w hw)
  rw [Function.comp_apply,e.left_inv src] at h
  exact h.symm

end Compare
section Raw
variable
    (s : PaperSurface) (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {o : E3} (so : o ∈ S) (nz : o ≠ 0)
    {x:E3} (xr:x∈L \ S)
include shrinks finer blowup regular hits outside so nz xr

/-- A nonzero raw singularity met by a removable leaf forces the actual
filled leaf to obey Schoen's bound at each intrinsic compact ball. Global
completeness of that leaf gives one affine plane containing the original
regular leaf. The normal field and multiplicity are derived from the
original punctured torus. -/
theorem raw_removable_filled_leaf_curvature_and_planarity
    (disk:HasPuncturedMinimalDiskAt (A.leaf x) o) :
    letI:=(A.removableLeafChartCore finer regular xr).toTopologicalSpace
    letI:=(A.removableLeafChartCore finer regular xr).toChartedSpace
    letI:=A.removableLeaf_isManifold finer regular xr
    letI:=A.removableLeaf_hausdorff finer regular xr
    letI:=(A.removableLeaf_connected_countable finer regular xr).2.1
    let g:=A.removableLeafInducedMetric finer regular xr
    (∀ q:RemovableLeafPoint (A.leaf x) S,∀ R:ℝ,0<R →
       IsCompact {y|riemannianEDistOf g q y≤ENNReal.ofReal (3*R)} →
       R*surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) q≤4*universalStableCurvatureConstant) ∧
    (DifferentialGeometry.RiemannianMetricComplete g →
       ∃ (n:Fin 3→ℝ) (d:ℝ),n ⬝ᵥ n=1 ∧ ∀ y∈A.leaf x,n ⬝ᵥ WithLp.ofLp y=d) := by
  let _:=(A.removableLeafChartCore finer regular xr).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular xr).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular xr
  let _:=A.removableLeaf_hausdorff finer regular xr
  let _:=(A.removableLeaf_connected_countable finer regular xr).2.1
  let _:=A.intrinsicLeafTopology xr
  let _:=A.intrinsicLeafChartedSpace xr
  obtain ⟨N,hc,hn,hp⟩:=paper_surface_exists_continuous_unit_normal s
  have db:=raw_removable_leaf_double_throughout s hc hn hp a shrinks finer A blowup regular hits outside so nz xr disk x (A.mem_leaf_self x)
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  refine ⟨A.filled_double_leaf_curvature_on_compact_intrinsic_ball hc hn hp finer regular hits outside xr p db,?_⟩
  intro complete
  have flat:=A.complete_filled_double_leaf_curvature_vanishes hc hn hp finer regular hits outside xr p db complete
  apply A.flat_curvature_germ_yields_global_affine_plane xr p
  exact Filter.Eventually.of_forall (fun q=>(A.curvature_of_regular_point_in_filled_leaf finer regular xr q).symm.trans (flat q.toRemovable))

end Raw
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.curvature_of_regular_point_in_filled_leaf
#print axioms TwoAxisHelicoid.Paper.raw_removable_filled_leaf_curvature_and_planarity
