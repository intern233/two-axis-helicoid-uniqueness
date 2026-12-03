import TwoAxisHelicoid.PaperOrderedMinimalGraphComparison
import TwoAxisHelicoid.PaperHalfspacePairedNegativeWitness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A double leaf in an open halfspace, complete in its physical radial metric, is planar once the small ordered graph comparison has been proved. -/
theorem BlowdownRegularAtlas.double_radial_complete_open_halfspace_planar_of_area_comparison
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S)
    (comparison:ExactOrderedAreaJacobiComparison)
    (T:E3→L[ℝ]ℝ) (unit:‖T‖≤1) (positive:∀ q:IntrinsicBlowdownLeaf A x,0<T q.position)
    (p:IntrinsicBlowdownLeaf A x) (double:HasDoubleNormalSheets s N a l S L p.position) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    letI := A.intrinsicLeaf_hausdorff reg
    letI := (A.intrinsicLeaf_countability reg).1
    let g:=A.intrinsicLeafInducedMetric reg
    ∀ rad:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),
      (∀ q v w,rad.inner q v w=(‖q.position‖^2)⁻¹*g.inner q v w) →
      DifferentialGeometry.RiemannianMetricComplete rad →
      ∃ d:ℝ,0<d ∧ A.leaf x⊆{q:E3|T q=d} := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  dsimp only
  intro rad form complete
  rcases A.actual_double_halfspace_flat_or_ordered_negative_test hN_cont hN_unit hN_perp hfiner regular hits outside
      reg T unit positive p double rad form complete with flat|bad
  · exact flat
  · obtain ⟨Y,r,rp,geom,⟨φ,sm,cp,sub,negative⟩,sheets⟩:=bad
    exact False.elim (negative.not_ge (comparison Y r rp geom sheets φ sm cp sub))

end TwoAxisHelicoid.Paper
