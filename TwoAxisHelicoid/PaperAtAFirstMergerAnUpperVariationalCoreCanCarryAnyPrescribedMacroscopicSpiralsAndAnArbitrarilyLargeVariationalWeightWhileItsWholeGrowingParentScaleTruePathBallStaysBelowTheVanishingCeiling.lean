import TwoAxisHelicoid.PaperTheUpperHeightMinusReciprocalCurvatureVariationalInequalityControlsEveryPositiveIntrinsicWindowOfTheOriginalMaximizerAndAnEntireFixedOwnScaleBallWithoutAnyHeightRestriction
import TwoAxisHelicoid.PaperForAnyRequestedTurnCountAndSlopeOneFixedIntrinsicOwnCurvatureControlRadiusAlreadyGivesActualMacroscopicOriginalInterleavingSpiralsAtEveryChosenRemoteDivergingCore
import TwoAxisHelicoid.PaperEveryFirstMergerHasTwoActualOrderedControlledCoresAtVanishingIntrinsicDistanceFromItsOppositeSpiralWithGenuinePositiveNormalHeightGainDominatingBothCurvatureLengths
set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- At a genuine first merger actual macroscopic interleaving spirals
can be anchored at an upper height variational maximizer. Every positive
intrinsic window on its own curvature scale obeys the same product bound. -/
theorem at_every_first_merger_an_upper_variational_core_can_carry_any_prescribed_macroscopic_spirals_and_arbitrarily_large_variational_weight_with_its_entire_growing_true_parent_scale_path_ball_below_the_vanishing_ceiling {m:ℕ}(count:24≤ m){η:ℝ}(ep:0<η)(B:ℝ):
    ∃A>0,B<A ∧ ∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {v:E3},IsFlatBlowdownPlane D.atlas v 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let h:=fun n:E3=>fun i (q:s.carrier)=>inner ℝ (X i q) n
    let κ:=fun i=>surfaceCurvatureScale (fun u=>a i • s.position u)
    ∃n:E3,(n=v ∨ n= -v) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃z:ℕ→s.carrier,
    let c:=fun i=>κ i (z i)
    Tendsto (fun i=>X i (z i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧
    (∃S:ℕ→ℝ,Tendsto S (D.l:Filter ℕ) atTop ∧ ∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (z i) q (S i/2)→h n i q≤(S i)⁻¹) ∧
    (∃σ L C:ℝ,0<σ ∧ σ≤η ∧ 0<L ∧ 1≤C ∧
      ∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (z i) (C/c i) L m σ)) ∧
    (∀K>0,∀δ>0,∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (z i) q (K/c i)→
      (h n i q-h n i (z i)+(A-δ)/c i)*κ i q≤A) ∧
    (∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (z i) q (K/c i)→
      (-A/(4*c i)≤h n i q-h n i (z i)→κ i q≤2*c i) ∧
      (0≤h n i q-h n i (z i)→(h n i q-h n i (z i))*κ i q≤A)) ∧
    ∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (z i) q ((A/4)/c i)→κ i q≤2*c i := by
  classical
  obtain ⟨K,kp,graphs⟩:=one_fixed_intrinsic_curvature_control_radius_for_the_requested_turn_count_and_slope_gives_genuine_macroscopic_original_interleaving_spirals_at_any_remote_high_core count ep
  let A:=4*(K+|B|+1)
  have Ap:0<A:=by dsimp only [A];positivity
  refine ⟨A,Ap,by dsimp only [A];linarith only [kp,abs_nonneg B,le_abs_self B],?_⟩
  intro s core a D v cv ν normal X h κ
  obtain ⟨_,_,_,_,base⟩:=every_first_merger_has_two_ordered_actual_cores_intrinsically_close_to_its_same_spiral_whose_positive_physical_height_gap_dominates_both_curvature_lengths
  obtain ⟨n,sg,cn,w,ws,wh,wu,_,_,_,all⟩:=base D cv normal
  obtain ⟨_,_,_,_,_,_,_,p,_,_,S,_,_,_,sgrow,_,pw,pc,info⟩:=all (M:=24) (by norm_num) 1 zero_lt_one
  let d:=fun i (x y:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x y).toReal
  have bz:Tendsto (fun i=>(S i)⁻¹) (D.l:Filter ℕ) (𝓝 0):=tendsto_inv_atTop_zero.comp sgrow
  have roof:∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,d i (p i) q≤1→h n i q≤(S i)⁻¹:=by
    filter_upwards [info,sgrow.eventually_gt_atTop 1] with i f big q near
    exact (f.2.2.2.2.2.1 q (near.trans_lt big)).2.2.le
  obtain ⟨z,ε,ez,dz,zw,zc,positive,law⟩:=every_remote_curvature_core_asymptotically_touching_an_upper_ceiling_on_its_intrinsic_unit_ball_has_nearby_high_curvature_maximizers_with_vanishing_slope_error_in_all_fixed_true_path_windows s D.marks.positive p wh bz Ap pw pc roof
  obtain ⟨affine,localBound,control⟩:=a_vanishing_error_upper_height_reciprocal_curvature_maximizer_controls_the_true_curvature_of_every_positive_intrinsic_window_and_of_an_entire_fixed_own_scale_ball s D.marks.positive z cn.1 Ap ez positive law
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  have fit:K≤A/4:=by dsimp only [A];linarith only [abs_nonneg B]
  have graphCap:∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (z i) q (K/κ i (z i))→κ i q≤2*κ i (z i):=by
    filter_upwards [control,zc.eventually_gt_atTop 0] with i cap ci q path
    exact cap q (path.mono (div_le_div_of_nonneg_right fit ci.le))
  refine ⟨n,sg,cn,w,ws,wh,wu,z,zw,zc,⟨S,sgrow,?_⟩,graphs s D.marks.positive (D.marks.shrinks.mono_left D.finer) z nz normal zw zc graphCap,affine,localBound,control⟩
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  let _:=intrinsicSurfaceMetric g
  have ed(x y:s.carrier):riemannianEDistOf g x y=ENNReal.ofReal (dist x y):=by rw [←intrinsicSurfaceMetric_edist,edist_dist]
  have scaled(i:ℕ)(x y:s.carrier):d i x y=a i*dist x y:=by dsimp only [d];rw [ed,ENNReal.toReal_ofReal dist_nonneg]
  filter_upwards [info,sgrow.eventually_gt_atTop 4,dz.eventually_lt_const zero_lt_one] with i f large close q path
  apply (f.2.2.2.2.2.1 q ?_).2.2.le
  have bound:=a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance s (D.marks.positive i) path
  change riemannianEDistOf g (z i) q≤ENNReal.ofReal ((S i/2)/a i) at bound
  rw [ed,ENNReal.ofReal_le_ofReal_iff (div_nonneg (by linarith only [large]) (D.marks.positive i).le),le_div_iff₀ (D.marks.positive i)] at bound
  change d i (p i) (z i)<1 at close
  change d i (p i) q<S i
  rw [scaled] at close ⊢
  have tri:=mul_le_mul_of_nonneg_left (dist_triangle (p i) (z i) q) (D.marks.positive i).le
  rw [mul_add] at tri
  nlinarith only [tri,close,bound,large]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_first_merger_an_upper_variational_core_can_carry_any_prescribed_macroscopic_spirals_and_arbitrarily_large_variational_weight_with_its_entire_growing_true_parent_scale_path_ball_below_the_vanishing_ceiling
