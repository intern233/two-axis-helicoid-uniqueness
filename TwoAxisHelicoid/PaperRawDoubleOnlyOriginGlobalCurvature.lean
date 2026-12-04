import TwoAxisHelicoid.PaperRawDoubleNonzeroSingularAttainment
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- For arbitrary raw singular sets the origin is the only possible missing
spatial value on a filled double leaf, and Schoen's estimate applies at all
physical scales strictly smaller than the distance to the origin. -/
theorem raw_filled_double_missing_only_origin_and_global_curvature_bound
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
      (∀ u:ℕ→RemovableLeafPoint (A.leaf x) S, CauchySeq u → (¬ ∃ q,Tendsto u atTop (𝓝 q)) →
        Tendsto (P ∘ u) atTop (𝓝 0)) ∧
      ∀ q : RemovableLeafPoint (A.leaf x) S, ‖P q‖*surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) q
        ≤ 12*universalStableCurvatureConstant := by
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
  have only (u:ℕ→RemovableLeafPoint (A.leaf x) S) (cu:CauchySeq u) (missing:¬∃ q,Tendsto u atTop (𝓝 q)) :
      Tendsto (P ∘ u) atTop (𝓝 0) := by
    obtain ⟨o,_,cv,alt⟩ := A.filled_leaf_cauchy_alternative finer regular reg hits outside u cu
    have so:=alt.resolve_right missing
    by_cases oz:o=0
    · exact oz ▸ cv
    exact (missing (raw_filled_double_cauchy_end_attained_at_every_nonzero_singularity hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside so oz x reg p dbl u cu cv)).elim
  refine ⟨only,?_⟩
  intro q
  let K:=surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) q
  let B:=12*universalStableCurvatureConstant
  change ‖P q‖*K ≤ B
  by_contra! bad
  have pb:0<B := by dsimp [B];linarith [universalStableCurvatureConstant_ge_one]
  have pk:0<K := pos_of_mul_pos_right (pb.trans bad) (norm_nonneg _)
  obtain ⟨R,bR,strict⟩ := exists_between ((div_lt_iff₀ pk).mpr bad)
  have Rp : 0<R := (div_pos pb pk).trans bR
  have large : B<R*K := (div_lt_iff₀ pk).mp bR
  obtain ⟨_,_,u,inB,cu,_,missing⟩ := A.filled_double_leaf_reaches_nonconvergent_intrinsic_end hN_cont hN_unit hN_perp finer regular hits outside reg p dbl q R Rp large
  have cap : (0:E3)∈closedBall (P q) R := by
    apply isClosed_closedBall.mem_of_tendsto (only u cu missing)
    apply Eventually.of_forall
    intro n
    exact (show dist (P (u n)) (P q) ≤ dist (u n) q from by simpa using lip.dist_le_mul (u n) q).trans (inB n)
  have contradiction : ‖P q‖ ≤ R := by simpa only [mem_closedBall,dist_zero_left] using cap
  exact strict.not_ge contradiction
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_double_missing_only_origin_and_global_curvature_bound
