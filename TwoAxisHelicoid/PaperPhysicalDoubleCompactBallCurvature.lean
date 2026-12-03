import TwoAxisHelicoid.PaperComparisonPlanarParameters
import TwoAxisHelicoid.PaperSchoenFromParameterStability
import TwoAxisHelicoid.PaperIsolatedStableLeafCurvatureBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The finite-radius curvature estimate on a physically double leaf uses stability on local parametrizations and compactness of one intrinsic ball. -/
theorem BlowdownRegularAtlas.double_leaf_curvature_on_compact_intrinsic_ball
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
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (double:HasDoubleNormalSheets s N a l S L p.position)
    (comparison:ExactOrderedAreaJacobiComparison) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    let g:=A.intrinsicLeafInducedMetric reg
    ∀ q:IntrinsicBlowdownLeaf A x,∀ R:ℝ,0<R →
      IsCompact {y|riemannianEDistOf g q y≤ENNReal.ofReal (3*R)} →
      R*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q≤4*universalStableCurvatureConstant := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  let g:=A.intrinsicLeafInducedMetric reg
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  dsimp only
  intro q R rp compact
  obtain ⟨sm,iso,regs,zero⟩:=A.intrinsicLeaf_minimal_data reg
  obtain ⟨sX,iX⟩:=A.intrinsicLeaf_position_immersion reg
  let C:=surfaceCartesianEquiv.toContinuousLinearMap
  have im (j:IntrinsicBlowdownLeaf A x):Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) Y j):=by
    change Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) (C ∘ X) j)
    rw [mfderiv_comp j ((C.contDiff (n:=∞)).contMDiff.mdifferentiableAt (by simp)) ((sX j).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,C.fderiv]
    exact surfaceCartesianEquiv.injective.comp (iX j)
  have fullSt:=A.double_leaf_stability_on_actual_planar_parameters hN_cont hN_unit hN_perp hfiner regular hits outside reg p double comparison
  exact local_schoen_from_planar_parametrization_stability g sm im iso regs zero q rp compact (fun F loc _=>fullSt F loc)

/-- Every complete double leaf is flat if ordered minimal graph area implies the exact Jacobi inequality. Completeness allows centered intrinsic balls of arbitrarily large radius. -/
theorem BlowdownRegularAtlas.complete_double_leaf_curvature_vanishes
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
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (double:HasDoubleNormalSheets s N a l S L p.position)
    (comparison:ExactOrderedAreaJacobiComparison) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    DifferentialGeometry.RiemannianMetricComplete (A.intrinsicLeafInducedMetric reg) →
    ∀ q:IntrinsicBlowdownLeaf A x,surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q=0 := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  let g:=A.intrinsicLeafInducedMetric reg
  let _ : NeZero (Module.finrank ℝ ℂ) := ⟨ne_of_gt Module.finrank_pos⟩
  intro complete q
  let k:=surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q
  have nonneg:0≤k:=surfaceCurvatureScale_nonnegative _ q
  apply le_antisymm _ nonneg
  by_contra! pos
  change 0<k at pos
  let C:=universalStableCurvatureConstant
  have cp:0<C:=lt_of_lt_of_le zero_lt_one universalStableCurvatureConstant_ge_one
  let R:=(4*C+1)/k
  have rp:0<R:=div_pos (by positivity) pos
  have est:=A.double_leaf_curvature_on_compact_intrinsic_ball hN_cont hN_unit hN_perp hfiner regular hits outside reg p double comparison q R rp (complete.closedEBall_isCompact q (3*R))
  change R*k≤4*C at est
  have factor:R*k=4*C+1:=div_mul_cancel₀ _ pos.ne'
  linarith

end TwoAxisHelicoid.Paper
