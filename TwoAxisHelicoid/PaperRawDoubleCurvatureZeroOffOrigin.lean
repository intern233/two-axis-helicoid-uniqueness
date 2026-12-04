import TwoAxisHelicoid.PaperRawDoubleOnlyOriginGlobalCurvature
import TwoAxisHelicoid.PaperFilledDoubleSmallWeightedCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- On every actual filled double leaf, curvature vanishes at every nonzero
position for arbitrary raw singular sets. The physical cutoff radius is chosen
after the conformal stability radius, using global attainment away from zero. -/
theorem raw_filled_double_curvature_vanishes_at_all_nonzero_positions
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
      ∀ q : RemovableLeafPoint (A.leaf x) S, P q ≠ 0 →
        surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) q = 0 := by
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
  let Y:=@RemovableLeafPoint.cartesian (A.leaf x) S
  let B:=12*universalStableCurvatureConstant
  have b8:8≤B:=by dsimp [B];linarith [universalStableCurvatureConstant_ge_one]
  have sm:=(A.removableLeaf_position_immersion finer regular reg).1
  have ind (q:RemovableLeafPoint (A.leaf x) S) (v:TangentSpace 𝓘(ℝ,ℂ) q):
      g.inner q v v=‖mvfderiv 𝓘(ℝ,ℂ) P q v‖^2:=by rw [←real_inner_self_eq_norm_sq];rfl
  obtain ⟨only,global⟩ := raw_filled_double_missing_only_origin_and_global_curvature_bound hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside x reg p dbl
  try dsimp only
  intro q nz
  apply le_antisymm _ (surfaceCurvatureScale_nonnegative Y q)
  by_contra! pos
  let e:=‖P q‖*surfaceCurvatureScale Y q
  have ep:0<e:=mul_pos (norm_pos_iff.mpr nz) pos
  obtain ⟨R,Rp,small⟩ := filled_double_weighted_curvature_of_wide_uniformly_bounded_piece b8 ep
  let t:=‖P q‖*Real.exp R+‖P q‖+1
  have quiet:‖P q‖*Real.exp R<t:=by dsimp [t];linarith [norm_nonneg (P q)]
  have room:‖P q‖<t:=by dsimp [t];nlinarith only [mul_nonneg (norm_nonneg (P q)) (Real.exp_pos R).le]
  have tp:0<t:=(norm_nonneg _).trans_lt room
  let U:=puncturedSpatialComponent P sm.continuous 0 t q
  let i:U→RemovableLeafPoint (A.leaf x) S:=Subtype.val
  let X:U→E3:=fun z=>P (i z)-0
  have pc:IsPreconnected (U:Set (RemovableLeafPoint (A.leaf x) S)):=isPreconnected_connectedComponentIn
  have src(z:U):P (i z)∈ball (0:E3) t \ {0}:=connectedComponentIn_subset _ q z.property
  have qin:q∈P ⁻¹' (ball (0:E3) t \ {0}):=⟨by rwa [mem_ball,dist_zero_right],nz⟩
  let base:U:=⟨q,mem_connectedComponentIn qin⟩
  obtain ⟨k,scaled,compact⟩:=punctured_spatial_component_has_compact_radial_balls g P sm ind 0 t tp q (by
    intro w cw z _ zn cv
    have con:∃ y,Tendsto (i ∘ w) atTop (𝓝 y):=by
      by_contra bad
      exact zn (tendsto_nhds_unique cv (only (i ∘ w) cw bad))
    obtain ⟨y,cy⟩:=con
    exact ⟨y,cy,tendsto_nhds_unique (sm.continuous.continuousAt.tendsto.comp cy) cv⟩)
  have bound(z:U):‖X z‖*surfaceCurvatureScale Y (i z)≤B:=by simpa only [X,sub_zero] using global (i z)
  have ans:=small hN_cont hN_unit hN_perp A finer regular hits outside reg p dbl 0 U pc
    (fun z=>sub_ne_zero.mpr (src z).2) k scaled bound base (compact base R (by linarith) (by simpa only [sub_zero] using quiet))
  have neq : e<e := by simpa only [sub_zero] using ans
  exact neq.false
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_double_curvature_vanishes_at_all_nonzero_positions
