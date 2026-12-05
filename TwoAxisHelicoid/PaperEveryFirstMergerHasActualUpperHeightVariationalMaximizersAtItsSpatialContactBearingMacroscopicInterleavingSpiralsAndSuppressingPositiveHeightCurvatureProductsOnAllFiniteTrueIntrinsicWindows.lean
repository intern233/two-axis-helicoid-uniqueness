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
theorem every_first_merger_has_remote_upper_height_variational_cores_with_actual_macroscopic_interleaving_spirals_and_one_uniform_positive_height_curvature_product_bound_on_all_finite_intrinsic_windows {m:ℕ}(count:24≤ m){η:ℝ}(ep:0<η):
    ∃A>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {v:E3},IsFlatBlowdownPlane D.atlas v 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let h:=fun n:E3=>fun i (q:s.carrier)=>inner ℝ (X i q) n
    let κ:=fun i=>surfaceCurvatureScale (fun u=>a i • s.position u)
    ∃n:E3,(n=v ∨ n= -v) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃z:ℕ→s.carrier,
    let c:=fun i=>κ i (z i)
    Tendsto (fun i=>X i (z i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧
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
  let A:=4*K
  have Ap:0<A:=by dsimp only [A];positivity
  refine ⟨A,Ap,?_⟩
  intro s core a D v cv ν normal X h κ
  obtain ⟨_,_,_,_,base⟩:=every_first_merger_has_two_ordered_actual_cores_intrinsically_close_to_its_same_spiral_whose_positive_physical_height_gap_dominates_both_curvature_lengths
  obtain ⟨n,sg,cn,w,ws,wh,wu,_,_,_,all⟩:=base D cv normal
  obtain ⟨_,_,_,_,_,_,_,p,_,_,S,_,_,_,sgrow,_,pw,pc,info⟩:=all (M:=24) (by norm_num) 1 zero_lt_one
  let d:=fun i (x y:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x y).toReal
  have bz:Tendsto (fun i=>(S i)⁻¹) (D.l:Filter ℕ) (𝓝 0):=tendsto_inv_atTop_zero.comp sgrow
  have roof:∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,d i (p i) q≤1→h n i q≤(S i)⁻¹:=by
    filter_upwards [info,sgrow.eventually_gt_atTop 1] with i f big q near
    exact (f.2.2.2.2.2.1 q (near.trans_lt big)).2.2.le
  obtain ⟨z,ε,ez,_,zw,zc,positive,law⟩:=every_remote_curvature_core_asymptotically_touching_an_upper_ceiling_on_its_intrinsic_unit_ball_has_nearby_high_curvature_maximizers_with_vanishing_slope_error_in_all_fixed_true_path_windows s D.marks.positive p wh bz Ap pw pc roof
  obtain ⟨affine,localBound,control⟩:=a_vanishing_error_upper_height_reciprocal_curvature_maximizer_controls_the_true_curvature_of_every_positive_intrinsic_window_and_of_an_entire_fixed_own_scale_ball s D.marks.positive z cn.1 Ap ez positive law
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  have eq:A/4=K:=by dsimp only [A];ring
  rw [eq] at control
  refine ⟨n,sg,cn,w,ws,wh,wu,z,zw,zc,graphs s D.marks.positive (D.marks.shrinks.mono_left D.finer) z nz normal zw zc control,affine,localBound,?_⟩
  rwa [eq]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_remote_upper_height_variational_cores_with_actual_macroscopic_interleaving_spirals_and_one_uniform_positive_height_curvature_product_bound_on_all_finite_intrinsic_windows
