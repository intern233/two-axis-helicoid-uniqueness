import TwoAxisHelicoid.PaperAWholeOriginalMaterialArcInOneExtrinsicallySmallBallFailsWeakChordArcAtEveryPointAndEveryScaleBetweenItsExtrinsicWidthAndItsIntrinsicReach
import TwoAxisHelicoid.PaperAllSheetsInAnyMultipleOfTheSelectedOriginalCurvatureLengthAdmitShortPaths
import TwoAxisHelicoid.PaperAllOriginalSamplesNearNonzeroSingularitiesHaveIntrinsicControlledBlowupPairs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- A common width controls the intrinsic move to a curvature core and the
spatial displacement of that core. The last estimate applies to every
original sheet through its curvature ball. -/
theorem all_points_of_a_confined_original_arc_have_controlled_curvature_cores_on_its_width_scale_with_all_sheet_short_path_capture:
    ∃A>0,∀s:PaperSurface,∃B>0,∀{a e:ℝ},0<a→0<e→∀{p z:s.carrier}(γ:Path p z)(w:E3),
    let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    let κ:=surfaceCurvatureScale (fun q=>a • s.position q)
    let d:=fun x q:s.carrier=>a*(riemannianEDistOf s.physicalInducedMetric x q).toReal
    (∀t:unitInterval,X (γ t)∈ball w e)→A*e≤d p z→a*B+A*e≤‖w‖→
    ∀t:unitInterval,∃q:s.carrier,HasShortPhysicalPath X (γ t) q (A*e) ∧
      dist (X q) w≤A*e ∧ 1≤(A*e)*κ q ∧
      (∀v:s.carrier,dist (X v) (X q)<(κ q)⁻¹→HasShortPhysicalPath X q v (A*e) ∧ κ v≤2*κ q) := by
  obtain ⟨δ,dp,_,force⟩:=failure_of_weak_chord_arc_at_a_universal_fraction_of_a_material_radius_forces_curvature_above_two_over_that_radius_on_a_short_physical_path
  obtain ⟨C,J,cp,jp,all⟩:=all_original_sheets_in_any_multiple_of_a_controlled_curvature_length_have_short_paths 1 zero_lt_one
  let k:=2/δ
  have kp:0<k:=div_pos (by norm_num) dp
  let L:=2*k*(C+2)
  have lp:0<L:=mul_pos (mul_pos (by norm_num) kp) (by linarith)
  let A:=2*L+1+(C+J+1)*k
  have pad:0≤(C+J+1)*k:=mul_nonneg (by linarith) kp.le
  have ka:k≤A:=by dsimp only [A,L];nlinarith only [pad,kp,mul_pos kp cp]
  have Ap:0<A:=kp.trans_le ka
  refine ⟨A,Ap,?_⟩
  intro s
  obtain ⟨B,bp,capture⟩:=all s
  refine ⟨B,bp,?_⟩
  intro a e ap ep p z γ w X κ d spatial reach remote t
  have D:k*e≤d p z:=(mul_le_mul_of_nonneg_right ka ep.le).trans reach
  have eq:δ*k=2:=by dsimp only [k];field_simp
  have failed:¬OriginalWeakChordArcAt s a δ (γ t) (k*e):=
    every_point_of_a_spatially_confined_material_arc_with_distant_intrinsic_endpoints_fails_weak_chord_arc_on_the_entire_intermediate_radius_interval s ap γ spatial (mul_pos kp ep) (by rw [←mul_assoc,eq]) D t
  obtain ⟨v,near,large⟩:=force s ap (mul_pos kp ep) (γ t) failed
  have vp:0<κ v:=(div_pos (by norm_num) (mul_pos kp ep)).trans large
  have iv:(κ v)⁻¹≤k*e:=by
    rw [inv_le_iff_one_le_mul₀ vp]
    have h:2<κ v*(k*e):=(div_lt_iff₀ (mul_pos kp ep)).mp large
    linarith only [h]
  have proper:IsProperMap X:=(Homeomorph.smulOfNeZero a ap.ne').isProperMap.comp (surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap)
  have cur(v:s.carrier):κ v=surfaceCurvatureScale s.position v/a:=by simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal ap 0 v
  have ct:Continuous κ:=by simpa only [funext cur] using (surfaceCurvatureScale_continuous s.regular_charts s.minimal).div_const a
  obtain ⟨q,inc,path,control⟩:=curvature_doubling_in_arbitrary_intrinsic_physical_units X proper κ ct v (by linarith only [cp] : 0<C+1) vp
  have qp:=vp.trans_le inc
  have iq:(κ q)⁻¹≤k*e:=(inv_anti₀ vp inc).trans iv
  have move:2*(C+1)/κ v≤(2*k*(C+1))*e:=by
    rw [div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_left iv (show 0≤2*(C+1) by linarith)]
  have vcost:2*(k*e)≤L*e/2:=by
    dsimp only [L];nlinarith only [mul_nonneg (mul_nonneg kp.le cp.le) ep.le]
  have qcost:2*(C+1)/κ v≤L*e:=by
    apply move.trans
    dsimp only [L];nlinarith only [mul_pos kp ep]
  have joined:HasShortPhysicalPath X (γ t) q (2*L*e):=by
    convert (near.mono (show 2*(k*e)≤L*e by linarith only [vcost,mul_pos lp ep])).trans_double (path.mono qcost) using 1
    ring
  have delta:dist (X q) w≤(L+1)*e:=by
    have tri:=dist_triangle (X q) (X v) (X (γ t))
    have total:= dist_triangle (X q) (X (γ t)) w
    have low:=mem_ball.mp (spatial t)
    dsimp only [L]
    nlinarith only [tri,total,low,path.dist_le,near.dist_le,move]
  have budget:2*L*e≤A*e:=by
    dsimp only [A]
    nlinarith only [ep,mul_nonneg pad ep.le]
  have far:a*B+J/κ q≤‖X q‖:=by
    have tri:=dist_triangle w (X q) 0
    rw [dist_zero_right,dist_zero_right,dist_comm w] at tri
    rw [div_eq_mul_inv]
    dsimp only [A] at remote
    nlinarith only [tri,delta,remote,mul_pos lp ep,mul_le_mul_of_nonneg_left iq jp.le,mul_pos (mul_pos cp kp) ep,mul_pos kp ep]
  have full:=capture a ap q qp far control
  refine ⟨q,joined.mono budget,delta.trans ?_,?_,?_⟩
  · dsimp only [A];nlinarith only [mul_nonneg pad ep.le,mul_nonneg lp.le ep.le]
  · have lt:2<κ q*(k*e):=((div_lt_iff₀ (mul_pos kp ep)).mp large).trans_le (mul_le_mul_of_nonneg_right inc (mul_pos kp ep).le)
    nlinarith only [lt,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ka ep.le) qp.le]
  · intro v close
    obtain ⟨short,bd⟩:=full v (by simpa only [one_div] using close)
    refine ⟨short.mono ?_,bd⟩
    rw [div_eq_mul_inv]
    have le:C*k≤A:=by dsimp only [A];nlinarith only [lp,kp,mul_pos jp kp]
    nlinarith only [mul_le_mul_of_nonneg_left iq cp.le,mul_le_mul_of_nonneg_right le ep.le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_points_of_a_confined_original_arc_have_controlled_curvature_cores_on_its_width_scale_with_all_sheet_short_path_capture
