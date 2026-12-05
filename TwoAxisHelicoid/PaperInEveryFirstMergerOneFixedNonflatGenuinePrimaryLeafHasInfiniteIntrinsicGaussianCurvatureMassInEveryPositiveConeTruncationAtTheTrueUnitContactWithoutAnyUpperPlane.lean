import TwoAxisHelicoid.PaperEveryFirstMergerHasOneFixedActualPrimaryLeafWithInverseHeightCurvatureAtArbitrarilySmallScalesAboveTheSameTrueUnitSingularityWithoutAnyPositiveCappingPlane
import TwoAxisHelicoid.PaperEveryCurvedPointOnAnyFixedPrimaryGapLeafCarriesDefiniteIntrinsicCurvatureMassInASmallCompactBallWithinItsOwnPositiveHeightBand
set_option maxHeartbeats 950000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold Bundle MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Actual compactly tested curvature mass of one fixed primary leaf
above the contact is infinite in each truncated positive cone. -/
theorem in_every_first_merger_one_fixed_genuine_nonflat_primary_leaf_has_infinite_intrinsic_gaussian_curvature_mass_in_every_truncation_of_one_positive_cone_at_the_same_singular_contact :
    ∃A>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0 → ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν →
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃y:E3,∃yr:y∈D.L\D.P,(¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n)) ∧ (∀z∈D.atlas.leaf y,0< inner ℝ z n) ∧
      letI:=D.atlas.intrinsicLeafTopology yr
      letI:=D.atlas.intrinsicLeafChartedSpace yr
      letI:=D.atlas.intrinsicLeaf_isManifold yr
      letI:=D.atlas.intrinsicLeaf_hausdorff yr
      letI:=(D.atlas.intrinsicLeaf_countability yr).1
      letI:MeasurableSpace (IntrinsicBlowdownLeaf D.atlas y):=borel _
      letI:BorelSpace (IntrinsicBlowdownLeaf D.atlas y):=⟨rfl⟩
      let g:=D.atlas.intrinsicLeafInducedMetric yr
      ∀R>0,∀M:ℝ,∃K:Set (IntrinsicBlowdownLeaf D.atlas y),IsCompact K ∧
        (∀q∈K,dist q.position w<R ∧ dist q.position w≤ A*inner ℝ q.position n) ∧
        M<∫q in K,-2*surfaceGaussianCurvature g q ∂riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=IntrinsicBlowdownLeaf D.atlas y) g := by
  classical
  obtain ⟨C,cp,all⟩:=every_first_merger_has_one_fixed_nonflat_actual_primary_leaf_with_nonvanishing_scale_invariant_curvature_arbitrarily_deep_in_one_cone_at_the_same_unit_contact
  let A:=8*(C+1)
  have C1:0<C+1:=by linarith
  have ap:0<A:=mul_pos (by norm_num) C1
  refine ⟨A,ap,?_⟩
  intro s core a D m flat ν normal
  obtain ⟨n,sg,cn,w,ws,wh,wu,H,hp,clear,_,ε,ep,one⟩:=all D flat normal
  refine ⟨n,sg,cn,w,ws,wh,wu,?_⟩
  obtain ⟨y,yr,nonflat,positive,marks⟩:=one
  refine ⟨y,yr,nonflat,positive,?_⟩
  let L:=IntrinsicBlowdownLeaf D.atlas y
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  let _:=D.atlas.intrinsicLeaf_isManifold yr
  let _:=D.atlas.intrinsicLeaf_hausdorff yr
  let _:=(D.atlas.intrinsicLeaf_countability yr).1
  let _ :MeasurableSpace L:=borel _
  let _ :BorelSpace L:=⟨rfl⟩
  let g:=D.atlas.intrinsicLeafInducedMetric yr
  let μ:=riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=L) g
  let _ :IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=L) g
  let F:=fun q:L=> -2*surfaceGaussianCurvature g q
  have fc:Continuous F:=continuous_const.mul (surfaceGaussianCurvature_continuous g)
  let h:=fun q:L=>inner ℝ q.position n
  let E:=smallMassThreshold*min 1 ((ε/16)^2)
  have Epos:0<E:=mul_pos smallMassThreshold_pos (lt_min zero_lt_one (sq_pos_of_pos (div_pos ep (by norm_num))))
  intro g₀ R rp M
  let zone:=fun T (q:L)=>dist q.position w<R ∧ dist q.position w≤A*h q ∧ h q<T
  have many(N:ℕ):∀T>0,∃K:Set L,IsCompact K ∧ (∀q∈K,zone T q) ∧ (N:ℝ)*E≤∫q in K,F q ∂μ:=by
    induction N with
    | zero =>
      intro T _
      exact ⟨∅,isCompact_empty,fun _ impossible=>impossible.elim,by simp⟩
    | succ k ih =>
      intro T tp
      let δ:=min (H/8) (min (T/8) (R/(C+1)))
      have dp:0<δ:=lt_min (by positivity) (lt_min (by positivity) (div_pos rp C1))
      have good:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo (0:ℝ) δ:=(nhdsGT_basis (0:ℝ)).mem_of_mem dp
      obtain ⟨t,⟨p,xw,low,high,cur⟩,ht⟩:=(marks.and_eventually good).exists
      have top:4*t<H:=by linarith only [ht.2.trans_le (min_le_left _ _),ht.1]
      have tt:4*t<T:=by linarith only [ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)),ht.1]
      have room:(C+1)*t<R:=by simpa only [mul_comm (C+1)] using (lt_div_iff₀ C1).mp (ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      obtain ⟨B,bc,inside,mass⟩:=a_scale_invariant_curvature_lower_bound_in_a_fixed_first_merger_leaf_produces_a_compact_ball_of_definite_mass_on_that_very_leaf D cn clear yr p ht.1 ep top xw low high cur
      obtain ⟨K,kc,ki,ke⟩:=ih (t/8) (div_pos ht.1 (by norm_num))
      have dis:Disjoint K B:=Set.disjoint_left.mpr fun q kq bq=>(ki q kq).2.2.not_ge (inside q bq).2.1
      refine ⟨K∪B,kc.union bc,?_,?_⟩
      · intro q inc
        rcases inc with kq|bq
        · obtain ⟨d,gap,small⟩:=ki q kq
          exact ⟨d,gap,by dsimp [zone,h] at *;linarith only [small,tt,ht.1]⟩
        · obtain ⟨d,l,u⟩:=inside q bq
          refine ⟨d.trans_lt room,?_,u.trans_lt tt⟩
          have mul:=mul_le_mul_of_nonneg_left l ap.le
          have eq:A*(t/8)=(C+1)*t:=by dsimp [A];ring
          exact d.trans (eq ▸ mul)
      · have join:=setIntegral_union dis bc.measurableSet (fc.continuousOn.integrableOn_compact (μ:=μ) kc) (fc.continuousOn.integrableOn_compact (μ:=μ) bc)
        rw [join,Nat.cast_succ,add_mul,one_mul]
        exact add_le_add ke mass
  obtain ⟨N,hN⟩:=exists_nat_gt (M/E)
  obtain ⟨K,kc,inside,ke⟩:=many N 1 zero_lt_one
  exact ⟨K,kc,fun q kq=>⟨(inside q kq).1,(inside q kq).2.1⟩,((div_lt_iff₀ Epos).mp hN).trans_le ke⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_every_first_merger_one_fixed_genuine_nonflat_primary_leaf_has_infinite_intrinsic_gaussian_curvature_mass_in_every_truncation_of_one_positive_cone_at_the_same_singular_contact
