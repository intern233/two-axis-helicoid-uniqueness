import TwoAxisHelicoid.PaperHalfspaceActualNegativeParameter
import TwoAxisHelicoid.PaperCanonicalCompactTestRadii
import TwoAxisHelicoid.PaperActualWeakMinimalGraphPair
noncomputable section
namespace TwoAxisHelicoid.Paper
open InnerProductSpace
open Set Function Bundle Manifold Complex Filter Metric Topology MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The only alternative to physical planarity of a double leaf in an open halfspace is a single fixed regular harmonic chart with a negative Jacobi test, yet admitting arbitrarily C¹-small ordered solutions of precisely its own nonlinear minimal area equation. -/
theorem BlowdownRegularAtlas.actual_double_halfspace_flat_or_ordered_negative_test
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
      (∃ d:ℝ,0<d ∧ A.leaf x⊆{q:E3|T q=d}) ∨
      ∃ Y:ℂ→Fin 3→ℝ,∃ r:ℝ,0<r ∧ (∀ z∈ball (0:ℂ) r,
        (∀ j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) ∧
        (∃ φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆ball 0 r ∧
          (∫ z,planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2)<0) ∧
        ∀ ε>0,∃ u v:ℂ→ℝ,ContDiffOn ℝ ∞ u (ball 0 r) ∧ ContDiffOn ℝ ∞ v (ball 0 r) ∧
          PhysicalSheetWeakAreaEquation Y u (ball 0 r) ∧ PhysicalSheetWeakAreaEquation Y v (ball 0 r) ∧
          ∀ w∈ball (0:ℂ) r,u w<v w ∧ |u w|+‖fderiv ℝ u w‖<ε ∧ |v w|+‖fderiv ℝ v w‖<ε := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  let _ := A.intrinsicLeaf_hausdorff reg
  let _ := (A.intrinsicLeaf_countability reg).1
  dsimp only
  intro rad form complete
  rcases A.radial_complete_halfspace_flat_or_negative_parameter reg T unit positive p rad form complete with flat|data
  · exact Or.inl flat
  · right
    obtain ⟨F,f0,sf,geom,φ,sφ,cφ,iφ,neg⟩:=data
    let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
    obtain ⟨r,R,rp,big,inner,outer⟩:=canonical_compact_test_has_nested_radii (Ω:=(unitDiskOpen:Set ℂ))
      (Or.inr rfl) cφ iφ
    have rd:ball (0:ℂ) r⊆unitDiskOpen:=ball_subset_closedBall.trans ((closedBall_subset_closedBall big.le).trans outer)
    have doubleAt:HasDoubleNormalSheets s N a l S L (F 0).position:=f0 ▸ double
    refine ⟨Y,r,rp,fun z hz=>geom z (rd hz),⟨φ,sφ,cφ,inner,neg⟩,?_⟩
    intro ε ep
    obtain ⟨_,u,v,su,sv,wu,wv,small,_⟩:=(A.double_sheet_gives_two_weak_minimal_graphs hN_cont hN_unit hN_perp
      hfiner regular hits outside reg F unitDiskOpen unitDiskOpen.isOpen sf geom doubleAt r rp R big outer ε ep).exists
    exact ⟨u,v,su,sv,wu,wv,small⟩

end TwoAxisHelicoid.Paper
