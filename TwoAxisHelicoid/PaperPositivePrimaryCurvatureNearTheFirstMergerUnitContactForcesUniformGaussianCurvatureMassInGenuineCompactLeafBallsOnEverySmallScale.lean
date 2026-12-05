import TwoAxisHelicoid.PaperTheActualRegularIntrinsicLeavesAboveTheCentralUnitSingularEndpointOfEveryFirstMergerRetainAUniformInverseHeightLowerPrincipalCurvatureBoundAtEverySufficientlySmallPhysicalHeightScale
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

/-- The mass belongs to the induced metric on the regular primary leaf
and the entire compact ball stays in a positive conical height band. -/
theorem each_small_scale_above_the_first_merger_unit_contact_contains_a_compact_ball_of_an_actual_primary_gap_leaf_carrying_a_uniform_positive_amount_of_its_intrinsic_gaussian_curvature_mass:
    ∃C>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3},
      IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
      ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∃H>0,(∀v∈D.P,inner ℝ v n∉Ioo (0:ℝ) H) ∧ (∀c∈Ioo (0:ℝ) H,¬IsFlatBlowdownPlane D.atlas n c) ∧
      ∃ρ>0,∃E>0,∀t∈Ioo (0:ℝ) ρ,∃x:E3,∃xr:x∈D.L\D.P,
        letI:=D.atlas.intrinsicLeafTopology xr
        letI:=D.atlas.intrinsicLeafChartedSpace xr
        letI:=D.atlas.intrinsicLeaf_isManifold xr
        letI:=D.atlas.intrinsicLeaf_hausdorff xr
        letI:=(D.atlas.intrinsicLeaf_countability xr).1
        letI:MeasurableSpace (IntrinsicBlowdownLeaf D.atlas x):=borel _
        letI:BorelSpace (IntrinsicBlowdownLeaf D.atlas x):=⟨rfl⟩
        let g:=D.atlas.intrinsicLeafInducedMetric xr
        let p:IntrinsicBlowdownLeaf D.atlas x:=⟨x,D.atlas.mem_leaf_self x⟩
        let B:={q|riemannianEDistOf g p q≤ENNReal.ofReal (t/8)}
        IsCompact B ∧ (∀q∈B,dist q.position w≤C*t ∧ t/8≤ inner ℝ q.position n ∧ inner ℝ q.position n≤4*t) ∧
          E≤∫ q in B,-2*surfaceGaussianCurvature g q ∂riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=IntrinsicBlowdownLeaf D.atlas x) g := by
  classical
  obtain ⟨C,cp,all⟩:=above_the_unique_unit_contact_of_every_first_merger_the_primary_regular_atlas_leaves_have_genuine_intrinsic_principal_curvature_at_least_a_fixed_inverse_height_amount_on_every_sufficiently_small_spatial_scale
  refine ⟨C+1,by linarith,?_⟩
  intro s core a D m flat ν normal
  obtain ⟨n,sg,cn,w,ws,wh,wu,H,hp,clear,gap,R,rp,ε,ep,points⟩:=all D flat normal
  let ρ:=min R (H/8)
  have pos:0<ρ:=lt_min rp (div_pos hp (by norm_num))
  let E:=smallMassThreshold*min 1 ((ε/16)^2)
  have ep':0<E:=mul_pos smallMassThreshold_pos (lt_min zero_lt_one (sq_pos_of_pos (div_pos ep (by norm_num))))
  refine ⟨n,sg,cn,w,ws,wh,wu,H,hp,clear,gap,ρ,pos,E,ep',?_⟩
  intro t ht
  have tp:=ht.1
  have small:t<R:=ht.2.trans_le (min_le_left _ _)
  have top:4*t<H:=by linarith only [ht.2.trans_le (min_le_right R (H/8)),tp]
  obtain ⟨x,xr,xw,low,high,_,cur⟩:=points t ⟨tp,small⟩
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
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  let B:={q|riemannianEDistOf g p q≤ENNReal.ofReal (t/8)}
  let μ:=riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=IntrinsicBlowdownLeaf A x) g
  have radius:0<t/8:=div_pos tp (by norm_num)
  have slab(y:E3)(near:dist y x≤t/8):t/8≤ inner ℝ y n ∧ inner ℝ y n≤4*t:=by
    have z:=abs_real_inner_le_norm (y-x) n
    rw [inner_sub_left,cn.1,mul_one,←dist_eq_norm] at z
    have delta:=abs_le.mp (z.trans near)
    constructor <;> linarith only [delta.1,delta.2,low,high,tp]
  have away:Disjoint (closedBall p.position (t/8)) (closure (A.leaf x)∩D.P):=by
    apply Set.disjoint_left.mpr
    intro y row ys
    have dip:=slab y (mem_closedBall.mp row)
    exact clear y ys.2 ⟨radius.trans_le dip.1,dip.2.trans_lt top⟩
  have compact:IsCompact B:=A.regular_leaf_compact_ball_away_from_accumulated_singularities xr D.finer D.regular D.hits D.outside p radius.le away
  refine ⟨x,xr,compact,?_,?_⟩
  · let _:=intrinsicSurfaceMetric g
    intro q loc
    have ed:= (A.intrinsicLeaf_position_nonexpanding xr).edist_le_mul p q
    rw [ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist] at ed
    have force:edist x q.position≤ENNReal.ofReal (t/8):=ed.trans loc
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff radius.le,dist_comm] at force
    have length:=dist_triangle q.position x w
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
    change E≤ mass
    by_cases sm:mass<smallMassThreshold
    · obtain ⟨smooth,iso,reg,zero⟩:=A.intrinsicLeaf_minimal_data xr
      have est:=quantitative_small_mass_curvature_estimate g smooth iso reg zero (A.intrinsicLeaf_sectional_nonpositive xr) p sp (by rwa [twice]) (by rwa [twice])
      have square:(ε/16)^2≤(S*surfaceCurvatureScale Y p)^2:=by nlinarith only [mul_self_le_mul_self (show 0≤ε/16 by positivity) smallJet]
      rw [twice] at est
      exact (mul_le_mul_of_nonneg_left ((min_le_right 1 _).trans square) smallMassThreshold_pos.le).trans est
    · exact (show E≤ smallMassThreshold by simpa only [E,mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 ((ε/16)^2)) smallMassThreshold_pos.le).trans (le_of_not_gt sm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_small_scale_above_the_first_merger_unit_contact_contains_a_compact_ball_of_an_actual_primary_gap_leaf_carrying_a_uniform_positive_amount_of_its_intrinsic_gaussian_curvature_mass
