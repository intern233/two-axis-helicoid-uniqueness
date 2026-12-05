import TwoAxisHelicoid.PaperASingleUpperVariationalCoreControlsAllFiniteIntrinsicWindowsAtEveryVanishingSecondaryScaleAndPositiveSupercriticalMarksEscapeAtThatSameScale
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

/-- The same actual macroscopic first-merger spiral obeys the height-curvature barrier at every vanishing secondary scale, including scales arbitrarily far from its own curvature length. -/
theorem every_first_merger_has_an_upper_variational_spiral_whose_strictly_supercritical_positive_marks_escape_intrinsically_at_every_vanishing_secondary_scale {m:ℕ}(count:24≤ m){η:ℝ}(ep:0<η):
    ∃A>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {v:E3},IsFlatBlowdownPlane D.atlas v 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let h:=fun n:E3=>fun i (q:s.carrier)=>inner ℝ (X i q) n
    let κ:=fun i=>surfaceCurvatureScale (fun u=>a i • s.position u)
    let d:=fun i (x y:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x y).toReal
    ∃n:E3,(n=v ∨ n= -v) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃z:ℕ→s.carrier,
    let c:=fun i=>κ i (z i)
    Tendsto (fun i=>X i (z i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧
    (∃σ L C:ℝ,0<σ ∧ σ≤η ∧ 0<L ∧ 1≤C ∧
      ∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (z i) (C/c i) L m σ)) ∧
    ∀t:ℕ→ℝ,Tendsto t (D.l:Filter ℕ) (𝓝 0)→(∀ᶠ i in (D.l:Filter ℕ),0<t i)→
      (∀K>0,∀δ>0,∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,d i (z i) q≤K*t i→
        (h n i q-h n i (z i)+A/c i-δ*t i)*κ i q≤A) ∧
      ∀η₀ H:ℝ,0<η₀→0<H→A<η₀*H→∀u:ℕ→s.carrier,
        (∀ᶠ i in (D.l:Filter ℕ),η₀*t i≤h n i (u i)-h n i (z i) ∧ H≤t i*κ i (u i))→
        Tendsto (fun i=>d i (z i) (u i)/t i) (D.l:Filter ℕ) atTop := by
  classical
  obtain ⟨K,kp,graphs⟩:=one_fixed_intrinsic_curvature_control_radius_for_the_requested_turn_count_and_slope_gives_genuine_macroscopic_original_interleaving_spirals_at_any_remote_high_core count ep
  let A:=4*K
  have Ap:0<A:=by dsimp only [A];positivity
  refine ⟨A,Ap,?_⟩
  intro s core a D v cv ν normal X h κ d
  obtain ⟨_,_,_,_,base⟩:=every_first_merger_has_two_ordered_actual_cores_intrinsically_close_to_its_same_spiral_whose_positive_physical_height_gap_dominates_both_curvature_lengths
  obtain ⟨n,sg,cn,w,ws,wh,wu,_,_,_,all⟩:=base D cv normal
  obtain ⟨_,_,_,_,_,_,_,p,_,_,S,_,_,_,sgrow,_,pw,pc,info⟩:=all (M:=24) (by norm_num) 1 zero_lt_one
  have bz:Tendsto (fun i=>(S i)⁻¹) (D.l:Filter ℕ) (𝓝 0):=tendsto_inv_atTop_zero.comp sgrow
  have roof:∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,d i (p i) q≤1→h n i q≤(S i)⁻¹:=by
    filter_upwards [info,sgrow.eventually_gt_atTop 1] with i f big q near
    exact (f.2.2.2.2.2.1 q (near.trans_lt big)).2.2.le
  obtain ⟨z,ε,ez,_,zw,zc,positive,law⟩:=every_remote_core_under_a_collapsing_height_ceiling_has_an_upper_variational_center_controlling_all_original_material_in_one_fixed_intrinsic_ball_simultaneously s D.marks.positive p wh bz Ap pw pc roof
  let c:=fun i=>κ i (z i)
  have own(K₀:ℝ)(kp₀:0<K₀):∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (z i) q (K₀/c i)→0<κ i q→
      h n i q-h n i (z i)≤A/κ i q-A/c i+ε i*d i (z i) q:=by
    have small:Tendsto (fun i=>K₀/c i) (D.l:Filter ℕ) (𝓝 0):=tendsto_const_nhds.div_atTop zc
    filter_upwards [law,positive,small.eventually_lt_const (by norm_num:0<(1/2:ℝ))] with i lawi good tiny q path up
    apply lawi q _ up
    have bd:=a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance s (D.marks.positive i) path
    change riemannianEDistOf s.physicalInducedMetric (z i) q≤ENNReal.ofReal ((K₀/c i)/a i) at bd
    have rb:=ENNReal.toReal_mono ENNReal.ofReal_ne_top bd
    rw [ENNReal.toReal_ofReal (div_nonneg (div_pos kp₀ good.2).le (D.marks.positive i).le)] at rb
    change a i * (riemannianEDistOf s.physicalInducedMetric (z i) q).toReal ≤ 1/2
    rw [mul_comm]
    exact ((le_div_iff₀ (D.marks.positive i)).mp rb).trans tiny.le
  obtain ⟨_,_,control⟩:=a_vanishing_error_upper_height_reciprocal_curvature_maximizer_controls_the_true_curvature_of_every_positive_intrinsic_window_and_of_an_entire_fixed_own_scale_ball s D.marks.positive z cn.1 Ap ez positive own
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  have eq:A/4=K:=by dsimp only [A];ring
  rw [eq] at control
  refine ⟨n,sg,cn,w,ws,wh,wu,z,zw,zc,graphs s D.marks.positive (D.marks.shrinks.mono_left D.finer) z nz normal zw zc control,?_⟩
  intro t tz tp
  let ρ:=fun i (q:s.carrier)=>d i (z i) q
  let Δ:=fun i (q:s.carrier)=>h n i q-h n i (z i)
  have pos:∀ᶠ i in (D.l:Filter ℕ),0≤ε i ∧ 0<t i ∧ 0<c i:=by
    filter_upwards [positive,tp] with i good tpos
    exact ⟨good.1.le,tpos,good.2⟩
  constructor
  · intro L lp δ dp
    have win:=an_upper_variational_curvature_law_on_a_fixed_ball_controls_all_competitors_in_every_finite_intrinsic_window_at_any_secondary_scale ρ Δ κ z Ap ez tz pos law L lp δ dp
    filter_upwards [win] with i comp u near
    exact comp u near (surfaceCurvatureScale_nonnegative _ _)
  · intro η₀ H ηp hp above u mu
    exact every_strictly_supercritical_positive_mark_above_an_upper_variational_original_curvature_core_escapes_every_fixed_intrinsic_ball_at_its_own_secondary_scale ρ Δ κ z u Ap ez tz pos law ηp hp above mu
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_an_upper_variational_spiral_whose_strictly_supercritical_positive_marks_escape_intrinsically_at_every_vanishing_secondary_scale
