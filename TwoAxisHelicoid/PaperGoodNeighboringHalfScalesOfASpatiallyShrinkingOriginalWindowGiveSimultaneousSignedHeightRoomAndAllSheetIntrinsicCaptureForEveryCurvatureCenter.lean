import TwoAxisHelicoid.PaperEveryGoodWeakChordArcScaleAtAHighCurvatureOriginalPointForcesASignedExcursionOfProportionalHeightInEveryDirectionInsideTheSameIntrinsicHalfBall
import TwoAxisHelicoid.PaperInAnyGoodWeakChordArcBallAllOriginalSheetsCloseToACurvatureCenterHaveTrueShortPathsAndASecondFarIntrinsicSheetBoundsCurvatureIndependentlyOfAnyCeiling
import TwoAxisHelicoid.PaperEveryFirstMergerHasASmallestBadWeakChordArcScaleWithGenuineCurvatureAndUniformNeighboringHalfScalesInTheSameExpandingOneSidedNormalExponentialDiskAsItsMacroscopicSpiral
set_option maxHeartbeats 700000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Uniform conclusions on every good half-scale around a moving bad center.
The same intrinsic half ball contains signed excursions and all nearby
sheets meeting a sufficiently curved smaller window. -/
def OriginalNeighboringHalfScaleCurvatureControl (s:PaperSurface) (a δ b P S C r:ℝ) (n:E3) (y:s.carrier):Prop:=
  let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
  let κ:=surfaceCurvatureScale (fun q=>a • s.position q)
  let d:=fun x q:s.carrier=>a*(riemannianEDistOf s.physicalInducedMetric x q).toReal
  ∀x:s.carrier,d x y≤C*r→∀u>0,u≤r/2→
    (8/(δ*u)<κ x→b*(δ*u)<S⁻¹-inner ℝ (X x) n ∧
      ∀m:E3,‖m‖=1→∃q:s.carrier,d x q<u/2 ∧ HasShortPhysicalPath X x q (u/2) ∧ b*(δ*u)≤ inner ℝ (X q-X x) m) ∧
    (∀ρ>0,P*ρ≤δ*u→
      (1≤ρ*κ x→∀q:s.carrier,dist (X q) (X x)<ρ→d x q<u/2 ∧ HasShortPhysicalPath X x q (u/2)) ∧
      (∀q:s.carrier,dist (X q) (X x)<ρ→u/2≤d x q→κ x<1/ρ))
/-- After passing to the given filter, no core threshold is needed at any
center or subradius. All radius and curvature quantifiers remain uniform. -/
theorem shrinking_original_windows_with_all_neighboring_half_scales_good_have_uniform_signed_room_and_all_sheet_intrinsic_capture:
    ∃b>0,∃P>0,∀(s:PaperSurface){l:Filter ℕ}{a S C r:ℕ→ℝ}{δ:ℝ}{n w:E3}{y:ℕ→s.carrier},
      (∀i,0<a i)→Tendsto a l (𝓝 0)→0<δ→‖n‖=1→‖w‖=1→Tendsto S l atTop→Tendsto r l (𝓝 0)→Tendsto (fun i=>C i*r i) l (𝓝 0)→
      let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
      let d:=fun i (x q:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x q).toReal
      Tendsto (fun i=>X i (y i)) l (𝓝 w)→
      (∀ᶠ i in l,(∀q:s.carrier,d i (y i) q≤S i/2→inner ℝ (X i q) n<(S i)⁻¹) ∧
        ∀x:s.carrier,d i x (y i)≤C i*r i→∀u>0,u≤r i/2→OriginalWeakChordArcAt s (a i) δ x u)→
      ∀ᶠ i in l,OriginalNeighboringHalfScaleCurvatureControl s (a i) δ b P (S i) (C i) (r i) n (y i) := by
  obtain ⟨b,bp,sign⟩:=a_good_weak_chord_arc_scale_at_a_high_curvature_material_point_forces_a_true_short_path_raising_height_by_a_fixed_fraction_of_the_scale_in_any_prescribed_direction
  obtain ⟨P,pp,sheets⟩:=all_spatial_sheets_near_a_high_curvature_center_in_a_good_weak_chord_ball_have_true_short_material_paths_and_a_second_far_sheet_bounds_its_curvature
  refine ⟨b,bp,P,pp,?_⟩
  intro s l a S C r δ n w y ap az dp nu wu SB rz cz X d yw info
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  let _:=intrinsicSurfaceMetric g
  obtain ⟨B₁,_,one⟩:=sign s
  obtain ⟨B₂,_,two⟩:=sheets s
  have ed(x q:s.carrier):riemannianEDistOf g x q=ENNReal.ofReal (dist x q):=by rw [←intrinsicSurfaceMetric_edist,edist_dist]
  have scale(i:ℕ)(x q:s.carrier):d i x q=a i*dist x q:=by dsimp only [d];rw [ed,ENNReal.toReal_ofReal dist_nonneg]
  have chord(i:ℕ)(u v:s.carrier):dist (X i u) (X i v)≤d i u v:=by
    have bd:=ambient_distance_le_marked_intrinsic_radius g s.smooth (fun _ _ _=>rfl) (dist_nonneg (x:=v) (y:=u)) (show riemannianEDistOf g v u≤ENNReal.ofReal (dist v u) from (ed v u).le)
    rw [scale,dist_comm u v]
    change dist (a i • _) (a i • _)≤_
    rw [dist_smul₀,Real.norm_of_nonneg (ap i).le]
    apply mul_le_mul_of_nonneg_left _ (ap i).le
    simpa only [dist_comm] using bd
  have total:Tendsto (fun i=>a i*max B₁ B₂+δ*r i+C i*r i) l (𝓝 0):=by
    simpa only [zero_mul,mul_zero,zero_add] using ((az.mul_const (max B₁ B₂)).add (rz.const_mul δ)).add cz
  have nw:Tendsto (fun i=>‖X i (y i)‖) l (𝓝 1):=by simpa only [wu] using yw.norm
  filter_upwards [info,total.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),nw.eventually_const_lt (show (1:ℝ)/2<1 by norm_num),cz.eventually_lt_const zero_lt_one,rz.eventually_lt_const zero_lt_one,SB.eventually_ge_atTop 4] with i data small large csmall rsmall Sbig
  intro x near u up rad
  change d i x (y i)≤C i*r i at near
  have room:‖X i (y i)‖≤d i x (y i)+‖X i x‖:=by
    have tri:=dist_triangle (X i (y i)) (X i x) 0
    rw [dist_zero_right,dist_zero_right,dist_comm (X i (y i))] at tri
    linarith only [tri,chord i x (y i)]
  have far(B:ℝ)(h:B≤ max B₁ B₂):a i*B+δ*u≤‖X i x‖:=by
    have ur:u≤r i:=by linarith only [rad,up]
    linarith only [room,near,large,small,mul_le_mul_of_nonneg_left h (ap i).le,mul_le_mul_of_nonneg_left ur dp.le]
  have good:=data.2 x near u up rad
  have convertNear(q:s.carrier):riemannianEDistOf g x q<ENNReal.ofReal ((u/2)/a i) ↔ d i x q<u/2:=by
    rw [ed,ENNReal.ofReal_lt_ofReal_iff (div_pos (half_pos up) (ap i)),lt_div_iff₀ (ap i),scale,mul_comm (a i)]
  refine ⟨?_,?_⟩
  · intro high
    have ex(m:E3)(unit:‖m‖=1):∃q:s.carrier,d i x q<u/2 ∧ HasShortPhysicalPath (X i) x q (u/2) ∧ b*(δ*u)≤ inner ℝ (X i q-X i x) m:=by
      obtain ⟨q,bd,path,rise⟩:=one (ap i) dp up x (far _ (le_max_left _ _)) good high m unit
      exact ⟨q,(convertNear q).mp bd,path,rise⟩
    refine ⟨?_,ex⟩
    obtain ⟨q,bd,_,gain⟩:=ex n nu
    have fit:d i (y i) q≤S i/2:=by
      rw [scale] at near bd ⊢
      rw [dist_comm x (y i)] at near
      linarith only [mul_le_mul_of_nonneg_left (dist_triangle (y i) x q) (ap i).le,near,bd,csmall,rsmall,rad,Sbig]
    rw [inner_sub_left] at gain
    linarith only [data.1 q fit,gain]
  · intro ρ rp rr
    obtain ⟨captures,inverse⟩:=two (ap i) dp up rp rr x (far _ (le_max_right _ _)) good
    refine ⟨fun high q nearq=>⟨(convertNear q).mp (captures high q nearq).1,(captures high q nearq).2⟩,?_⟩
    intro q nearq farq
    apply inverse q nearq
    exact le_of_not_gt (fun bd=>farq.not_gt ((convertNear q).mp bd))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.shrinking_original_windows_with_all_neighboring_half_scales_good_have_uniform_signed_room_and_all_sheet_intrinsic_capture
