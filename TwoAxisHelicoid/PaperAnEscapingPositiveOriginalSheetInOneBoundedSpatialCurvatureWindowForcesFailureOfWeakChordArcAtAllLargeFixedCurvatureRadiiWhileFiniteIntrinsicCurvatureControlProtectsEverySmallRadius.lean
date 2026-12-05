import TwoAxisHelicoid.PaperInAnyGoodWeakChordArcBallAllOriginalSheetsCloseToACurvatureCenterHaveTrueShortPathsAndASecondFarIntrinsicSheetBoundsCurvatureIndependentlyOfAnyCeiling
import TwoAxisHelicoid.PaperFailureOfWeakChordArcAtOneUniversalFractionOfAPhysicalRadiusForcesActualOriginalCurvatureGreaterThanTwoOverThatRadiusInsideItsDoubleIntrinsicBall
set_option maxHeartbeats 650000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- An actual second sheet fleeing to infinite intrinsic distance forces
weak chord-arc failure at every sufficiently large fixed multiple of the
center's curvature length. Every sufficiently small radius succeeds
at the very same material center. -/
theorem an_intrinsically_escaping_original_sheet_in_a_bounded_spatial_curvature_window_forces_all_large_fixed_own_radii_to_fail_weak_chord_arc_while_every_small_radius_at_a_controlled_core_succeeds:
    ∃δ>0,δ<1/2 ∧ ∀(s:PaperSurface){l:Filter ℕ}{a:ℕ→ℝ}(p q:ℕ→s.carrier){w:E3}{A K:ℝ},w≠0→0<A→0<K→
    (∀i,0<a i)→Tendsto a l (𝓝 0)→
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let c:=fun i=>κ i (p i)
    Tendsto (fun i=>X i (p i)) l (𝓝 w)→Tendsto c l atTop→
    (∀ᶠ i in l,∀z:s.carrier,HasShortPhysicalPath (X i) (p i) z (A/c i)→κ i z≤2*c i)→
    (∀ᶠ i in l,dist (X i (q i)) (X i (p i))*c i≤K)→
    (∀M>0,∀ᶠ i in l,¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i))→
    (∀ᶠ i in l,∀r>0,r≤ min 1 (A/2)/c i→OriginalWeakChordArcAt s (a i) δ (p i) r) ∧
      ∃B>0,∀M≥B,∀ᶠ i in l,¬OriginalWeakChordArcAt s (a i) δ (p i) (M/c i) := by
  obtain ⟨δ,dp,half,force⟩:=failure_of_weak_chord_arc_at_a_universal_fraction_of_a_material_radius_forces_curvature_above_two_over_that_radius_on_a_short_physical_path
  obtain ⟨P,pp,captures⟩:=all_spatial_sheets_near_a_high_curvature_center_in_a_good_weak_chord_ball_have_true_short_material_paths_and_a_second_far_sheet_bounds_its_curvature
  refine ⟨δ,dp,half,?_⟩
  intro s l a p q w A K nz Ap kp ap az X κ c pw grow upper small away
  constructor
  · filter_upwards [upper,grow.eventually_gt_atTop 0] with i cap cp r rp bound
    by_contra bad
    obtain ⟨z,path,hot⟩:=force s (ap i) rp (p i) bad
    have ac:r*c i≤A/2:=((le_div_iff₀ cp).mp bound).trans (min_le_right _ _)
    have one:r*c i≤1:=((le_div_iff₀ cp).mp bound).trans (min_le_left _ _)
    have short:2*r≤A/c i:=(le_div_iff₀ cp).mpr (by linarith only [ac])
    have hit:=cap z (path.mono short)
    have strong:2<κ i z*r:=(div_lt_iff₀ rp).mp hot
    nlinarith only [strong,mul_le_mul_of_nonneg_right hit rp.le,one]
  · obtain ⟨D,_,use⟩:=captures s
    let B:=P*(K+1)/δ
    have bp:0<B:=by dsimp only [B];positivity
    refine ⟨B,bp,?_⟩
    intro M mb
    have mp:0<M:=bp.trans_le mb
    have near:Tendsto (fun i=>a i*D+δ*(M/c i)) l (𝓝 0):=by
      simpa only [zero_mul,mul_zero,add_zero] using (az.mul_const D).add ((tendsto_const_nhds.div_atTop grow : Tendsto (fun i=>M/c i) l (𝓝 0)).const_mul δ)
    have far:∀ᶠ i in l,a i*D+δ*(M/c i)≤‖X i (p i)‖:=(near.eventually_lt pw.norm (norm_pos_iff.mpr nz)).mono (fun _ f=>f.le)
    filter_upwards [small,away M mp,grow.eventually_gt_atTop 0,far] with i kq no cp room yes
    let ρ:=(K+1)/c i
    have rp:0<ρ:=div_pos (by positivity) cp
    have lhs:P*ρ≤δ*(M/c i):=by
      rw [show P*ρ=(P*(K+1))/c i by ring,←mul_div_assoc,div_le_div_iff_of_pos_right cp]
      simpa only [mul_comm M δ] using (div_le_iff₀ dp).mp mb
    have close:dist (X i (q i)) (X i (p i))<ρ:=(lt_div_iff₀ cp).mpr (by linarith only [kq])
    have high:1≤ρ*c i:=by dsimp only [ρ];rw [div_mul_cancel₀ _ cp.ne'];linarith only [kp]
    have path:=((use (ap i) dp (div_pos mp cp) rp lhs (p i) room yes).1 high (q i) close).2
    exact no (path.mono (by linarith only [div_pos mp cp]))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_intrinsically_escaping_original_sheet_in_a_bounded_spatial_curvature_window_forces_all_large_fixed_own_radii_to_fail_weak_chord_arc_while_every_small_radius_at_a_controlled_core_succeeds
