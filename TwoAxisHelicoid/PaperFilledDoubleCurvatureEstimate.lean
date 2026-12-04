import TwoAxisHelicoid.PaperFilledPlaneIntrinsicStability
import TwoAxisHelicoid.PaperSchoenFromParameterStability
import TwoAxisHelicoid.PaperIsolatedStableLeafCurvatureBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- On the leaf with all removable points filled, any intrinsic compact ball has the original-sheet curvature estimate, including at the formerly punctured parameters. -/
theorem BlowdownRegularAtlas.filled_double_leaf_curvature_on_compact_intrinsic_ball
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
    :
    letI:=(A.removableLeafChartCore hfiner regular reg).toTopologicalSpace
    letI:=(A.removableLeafChartCore hfiner regular reg).toChartedSpace
    letI:=A.removableLeaf_isManifold hfiner regular reg
    let g:=A.removableLeafInducedMetric hfiner regular reg
    ∀ q:RemovableLeafPoint (A.leaf x) S,∀ R:ℝ,0<R →
      IsCompact {y|riemannianEDistOf g q y≤ENNReal.ofReal (3*R)} →
      R*surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) q≤4*universalStableCurvatureConstant := by
  let _:=(A.removableLeafChartCore hfiner regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore hfiner regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold hfiner regular reg
  let _:=A.removableLeaf_hausdorff hfiner regular reg
  let _:=(A.removableLeaf_connected_countable hfiner regular reg).2.1
  let _:=(A.removableLeaf_connected_countable hfiner regular reg).1
  let g:=A.removableLeafInducedMetric hfiner regular reg
  let X:=@RemovableLeafPoint.position (A.leaf x) S
  let Y:=@RemovableLeafPoint.cartesian (A.leaf x) S
  dsimp only
  intro q R rp compact
  obtain ⟨sm,iso,regs,zero⟩:=A.filled_leaf_minimal_data hfiner regular reg
  obtain ⟨sX,iX⟩:=A.removableLeaf_position_immersion hfiner regular reg
  let C:=surfaceCartesianEquiv.toContinuousLinearMap
  have im (j:RemovableLeafPoint (A.leaf x) S):Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) Y j):=by
    change Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) (C ∘ X) j)
    rw [mfderiv_comp j ((C.contDiff (n:=∞)).contMDiff.mdifferentiableAt (by simp)) ((sX j).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,C.fderiv]
    exact surfaceCartesianEquiv.injective.comp (iX j)
  have fullSt:=A.filled_double_stable_in_real_plane_parameter hN_cont hN_unit hN_perp hfiner regular hits outside reg p double
  exact local_schoen_from_planar_parametrization_stability g sm im iso regs zero q rp compact (fun F loc _=>fullSt F loc)

/-- A complete filled double leaf has zero curvature at every point. -/
theorem BlowdownRegularAtlas.complete_filled_double_leaf_curvature_vanishes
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
    :
    letI:=(A.removableLeafChartCore hfiner regular reg).toTopologicalSpace
    letI:=(A.removableLeafChartCore hfiner regular reg).toChartedSpace
    letI:=A.removableLeaf_isManifold hfiner regular reg
    letI:=A.removableLeaf_hausdorff hfiner regular reg
    letI:=(A.removableLeaf_connected_countable hfiner regular reg).2.1
    DifferentialGeometry.RiemannianMetricComplete (A.removableLeafInducedMetric hfiner regular reg) →
    ∀ q:RemovableLeafPoint (A.leaf x) S,surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) q=0 := by
  let _:=(A.removableLeafChartCore hfiner regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore hfiner regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold hfiner regular reg
  let _:=A.removableLeaf_hausdorff hfiner regular reg
  let _:=(A.removableLeaf_connected_countable hfiner regular reg).2.1
  let _:=(A.removableLeaf_connected_countable hfiner regular reg).1
  let g:=A.removableLeafInducedMetric hfiner regular reg
  let _ : NeZero (Module.finrank ℝ ℂ) := ⟨ne_of_gt Module.finrank_pos⟩
  intro complete q
  let k:=surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) q
  have nonneg:0≤k:=surfaceCurvatureScale_nonnegative _ q
  apply le_antisymm _ nonneg
  by_contra! pos
  change 0<k at pos
  let C:=universalStableCurvatureConstant
  have cp:0<C:=lt_of_lt_of_le zero_lt_one universalStableCurvatureConstant_ge_one
  let R:=(4*C+1)/k
  have rp:0<R:=div_pos (by positivity) pos
  have est:=A.filled_double_leaf_curvature_on_compact_intrinsic_ball hN_cont hN_unit hN_perp hfiner regular hits outside reg p double q R rp (complete.closedEBall_isCompact q (3*R))
  change R*k≤4*C at est
  have factor:R*k=4*C+1:=div_mul_cancel₀ _ pos.ne'
  linarith

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_double_leaf_curvature_on_compact_intrinsic_ball
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.complete_filled_double_leaf_curvature_vanishes
