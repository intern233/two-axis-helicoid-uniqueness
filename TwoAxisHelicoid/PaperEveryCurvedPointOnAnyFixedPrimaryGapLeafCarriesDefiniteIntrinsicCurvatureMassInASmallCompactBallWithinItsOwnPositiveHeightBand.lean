import TwoAxisHelicoid.PaperInEveryFinitelyCappedFirstMergerGapOneFixedPrimaryLeafAccumulatesAtTheTrueUnitContactWithPositiveScaleInvariantCurvatureArbitrarilyDeepInsideOneCone
import TwoAxisHelicoid.PaperDoubleLeafSingularDistanceCurvature
import TwoAxisHelicoid.QuantitativeSmallMassCurvature
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Manifold Bundle MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- This intrinsic ball is taken on the specified base leaf, including
when its center differs from the base point. -/
theorem a_scale_invariant_curvature_lower_bound_in_a_fixed_first_merger_leaf_produces_a_compact_ball_of_definite_mass_on_that_very_leaf
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n w:E3}(cn:IsFlatBlowdownPlane D.atlas n 0){H:ℝ}(clear:∀v∈D.P,inner ℝ v n∉Ioo (0:ℝ) H)
    {x:E3}(xr:x∈D.L\D.P)(p:IntrinsicBlowdownLeaf D.atlas x)
    {C t ε:ℝ}(tp:0<t)(ep:0<ε)(top:4*t<H)
    (xw:dist p.position w≤C*t)(low:t/4≤ inner ℝ p.position n)(high:inner ℝ p.position n≤3*t):
    letI:=D.atlas.intrinsicLeafTopology xr
    letI:=D.atlas.intrinsicLeafChartedSpace xr
    letI:=D.atlas.intrinsicLeaf_isManifold xr
    letI:=D.atlas.intrinsicLeaf_hausdorff xr
    letI:=(D.atlas.intrinsicLeaf_countability xr).1
    letI:MeasurableSpace (IntrinsicBlowdownLeaf D.atlas x):=borel _
    letI:BorelSpace (IntrinsicBlowdownLeaf D.atlas x):=⟨rfl⟩
    let g:=D.atlas.intrinsicLeafInducedMetric xr
    ε≤t*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas) p →
    ∃B:Set (IntrinsicBlowdownLeaf D.atlas x),IsCompact B ∧
      (∀q∈B,dist q.position w≤(C+1)*t ∧ t/8≤ inner ℝ q.position n ∧ inner ℝ q.position n≤4*t) ∧
      smallMassThreshold*min 1 ((ε/16)^2)≤ ∫q in B,-2*surfaceGaussianCurvature g q ∂riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=IntrinsicBlowdownLeaf D.atlas x) g := by
  intro g₀ cur
  let A:=D.atlas
  let _:=A.intrinsicLeafTopology xr
  let _:=A.intrinsicLeafChartedSpace xr
  let _:=A.intrinsicLeaf_isManifold xr
  let _:=A.intrinsicLeaf_hausdorff xr
  let _:=(A.intrinsicLeaf_countability xr).1
  let _:=A.intrinsicLeaf_pathConnected xr
  let _ :MeasurableSpace (IntrinsicBlowdownLeaf A x):=borel _
  let _ :BorelSpace (IntrinsicBlowdownLeaf A x):=⟨rfl⟩
  let g:=A.intrinsicLeafInducedMetric xr
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  let B:={q|riemannianEDistOf g p q≤ENNReal.ofReal (t/8)}
  let μ:=riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=IntrinsicBlowdownLeaf A x) g
  have radius:0<t/8:=div_pos tp (by norm_num)
  have slab(y:E3)(near:dist y p.position≤t/8):t/8≤ inner ℝ y n ∧ inner ℝ y n≤4*t:=by
    have z:=abs_real_inner_le_norm (y-p.position) n
    rw [inner_sub_left,cn.1,mul_one,←dist_eq_norm] at z
    have delta:=abs_le.mp (z.trans near)
    constructor <;> linarith only [delta.1,delta.2,low,high,tp]
  have away:Disjoint (closedBall p.position (t/8)) (closure (A.leaf x)∩D.P):=by
    apply Set.disjoint_left.mpr
    intro y row ys
    have dip:=slab y (mem_closedBall.mp row)
    exact clear y ys.2 ⟨radius.trans_le dip.1,dip.2.trans_lt top⟩
  have compact:IsCompact B:=A.regular_leaf_compact_ball_away_from_accumulated_singularities xr D.finer D.regular D.hits D.outside p radius.le away
  refine ⟨B,compact,?_,?_⟩
  · let _:=intrinsicSurfaceMetric g
    intro q loc
    have ed:= (A.intrinsicLeaf_position_nonexpanding xr).edist_le_mul p q
    rw [ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist] at ed
    have force:edist p.position q.position≤ENNReal.ofReal (t/8):=ed.trans loc
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff radius.le,dist_comm] at force
    have length:=dist_triangle q.position p.position w
    refine ⟨?_,slab _ force⟩
    nlinarith only [length,force,xw,tp]
  · let S:=t/16
    have sp:0<S:=div_pos tp (by norm_num)
    have twice:2*S=t/8:=by dsimp only [S];ring
    have smallJet:ε/16≤S*surfaceCurvatureScale Y p:=by
      change ε≤t*surfaceCurvatureScale Y p at cur
      dsimp only [S]
      linarith only [cur]
    let mass:=∫q in B,-2*surfaceGaussianCurvature g q ∂μ
    change smallMassThreshold*min 1 ((ε/16)^2)≤ mass
    by_cases sm:mass<smallMassThreshold
    · obtain ⟨smooth,iso,reg,zero⟩:=A.intrinsicLeaf_minimal_data xr
      have est:=quantitative_small_mass_curvature_estimate g smooth iso reg zero (A.intrinsicLeaf_sectional_nonpositive xr) p sp (by rwa [twice]) (by rwa [twice])
      have square:(ε/16)^2≤(S*surfaceCurvatureScale Y p)^2:=by nlinarith only [mul_self_le_mul_self (show 0≤ε/16 by positivity) smallJet]
      rw [twice] at est
      exact (mul_le_mul_of_nonneg_left ((min_le_right 1 _).trans square) smallMassThreshold_pos.le).trans est
    · exact (show smallMassThreshold*min 1 ((ε/16)^2)≤ smallMassThreshold by simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 ((ε/16)^2)) smallMassThreshold_pos.le).trans (le_of_not_gt sm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_scale_invariant_curvature_lower_bound_in_a_fixed_first_merger_leaf_produces_a_compact_ball_of_definite_mass_on_that_very_leaf
