import TwoAxisHelicoid.PaperSelectingSpatialHeightMaximizersOnHighCurvatureSuperlevelsNearAnySingularBoundaryOfARegularHeightGap
import TwoAxisHelicoid.PaperForAnyRequestedTurnCountAndSlopeOneFixedIntrinsicOwnCurvatureControlRadiusAlreadyGivesActualMacroscopicOriginalInterleavingSpiralsAtEveryChosenRemoteDivergingCore
import TwoAxisHelicoid.PaperActualCurvatureConcentrationsInAnyMovingSecondaryZoomFormAClosedSetAndEachAdmitsNormalizedConvergingOriginalCoresWithGrowingSelfControlledIntrinsicWindowsOnTheSameFilter
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- All original sheets, including sheets beyond every normalized
intrinsic ball, obey the same spatial upper curvature bound. The
positive halfspace has no concentration at any secondary scale whose
product with the selected curvature floor stays bounded. -/
theorem every_first_merger_has_one_actual_macroscopic_spiral_where_the_whole_positive_spatial_halfspace_is_curvature_regular_at_all_scales_up_to_the_inverse_curvature_cutoff {m:ℕ}(count:24≤ m){η:ℝ}(ep:0<η):
    ∃A>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
      {v:E3},IsFlatBlowdownPlane D.atlas v 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let h:=fun n:E3=>fun i (q:s.carrier)=>inner ℝ (X i q) n
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    ∃n:E3,(n=v ∨ n= -v) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃(z:ℕ→s.carrier)(T:ℕ→ℝ),
      let c:=fun i=>κ i (z i)
      let o:=fun i=>X i (z i)
      let d:=fun i (q:s.carrier)=>dist (X i q) (o i)
      let Δ:=fun i (q:s.carrier)=>h n i q-h n i (z i)
      Tendsto o atTop (𝓝 w) ∧ Tendsto c atTop atTop ∧ Tendsto T atTop atTop ∧
      (∀ᶠ i in atTop,0<T i ∧ T i≤c i) ∧
      (∃σ L C:ℝ,0<σ ∧ σ≤η ∧ 0<L ∧ 1≤C ∧ ∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (z i) (C/c i) L m σ)) ∧
      (∀K>0,∀ᶠ i in atTop,∀q:s.carrier,d i q≤K/c i→-A/(4*c i)≤Δ i q→κ i q≤2*c i) ∧
      ∀t:ℕ→ℝ,Tendsto t (D.l:Filter ℕ) (𝓝 0)→(∀ᶠ i in (D.l:Filter ℕ),0<t i)→
      ∀B:ℝ,(∀ᶠ i in (D.l:Filter ℕ),t i*T i≤B)→
        (∀K>0,∀b>0,∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,d i q≤K*t i→b*t i≤Δ i q→t i*κ i q≤ max B (2*A/b)) ∧
        ∀x∈ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ),inner ℝ x n≤0 := by
  classical
  obtain ⟨K,kp,graphs⟩:=one_fixed_intrinsic_curvature_control_radius_for_the_requested_turn_count_and_slope_gives_genuine_macroscopic_original_interleaving_spirals_at_any_remote_high_core count ep
  let A:=4*K
  have Ap:0<A:=by dsimp only [A];positivity
  refine ⟨A,Ap,?_⟩
  intro s core a D v flat ν normal X h κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,r,rp,_,reg⟩:=around_the_unit_singularity_of_each_first_merger_one_open_side_has_all_original_curvatures_uniformly_bounded_above_each_fixed_positive_height_inside_one_spatial_ball D flat
  obtain ⟨z,ε,T,zw,zc,ez,tg,law⟩:=actual_curvature_superlevels_at_the_boundary_of_a_regular_height_gap_have_extrinsic_variational_maximizers_with_a_collapsing_full_spatial_error D ws wh cn.1 rp Ap reg
  let c:=fun i=>κ i (z i)
  let o:=fun i=>X i (z i)
  let d:=fun i (q:s.carrier)=>dist (X i q) (o i)
  let Δ:=fun i (q:s.carrier)=>h n i q-h n i (z i)
  have room:∀ᶠ i in atTop,∀q:s.carrier,d i q≤r/2→X i q∈closedBall w r:=by
    filter_upwards [Metric.tendsto_nhds.mp zw (r/2) (half_pos rp)] with i close q near
    have tri:=dist_triangle (X i q) (o i) w
    exact mem_closedBall.mpr (by change dist (o i) w<r/2 at close; change dist (X i q) (o i)≤r/2 at near;linarith only [tri,close,near])
  have own(J:ℝ)(jp:0<J):∀ᶠ i in atTop,∀q:s.carrier,d i q≤J/c i→-A/(4*c i)≤Δ i q→κ i q≤2*c i:=by
    have sz:Tendsto (fun i=>J/c i) atTop (𝓝 0):=tendsto_const_nhds.div_atTop zc
    have err:Tendsto (fun i=>ε i*J) atTop (𝓝 0):=by simpa only [zero_mul] using ez.mul_const J
    filter_upwards [room,law,sz.eventually_lt_const (half_pos rp),err.eventually_lt_const (show 0<A/4 by positivity)] with i inside row small tiny q near above
    have cp:0<c i:=row.2.1.trans_le row.2.2.1
    by_cases lo:κ i q≤c i
    · linarith only [lo,cp]
    have up:0<κ i q:=cp.trans (lt_of_not_ge lo)
    have comp:=row.2.2.2 q (inside q (near.trans small.le)) (row.2.2.1.trans (lt_of_not_ge lo).le)
    change Δ i q≤A/κ i q-A/c i+ε i*dist (o i) (X i q) at comp
    rw [dist_comm] at comp
    have toll:ε i*d i q≤(A/4)/c i:=calc
      ε i*d i q≤ε i*(J/c i):=mul_le_mul_of_nonneg_left near row.1.le
      _=(ε i*J)/c i:=by ring
      _≤(A/4)/c i:=div_le_div_of_nonneg_right tiny.le cp.le
    change Δ i q≤A/κ i q-A/c i+ε i*d i q at comp
    have inv:A/(2*c i)≤A/κ i q:=by
      rw [show -A/(4*c i)=-(1/4)*(A/c i) by ring] at above
      rw [show (A/4)/c i=(1/4)*(A/c i) by ring] at toll
      rw [show A/(2*c i)=(1/2)*(A/c i) by ring]
      linarith only [above,toll,comp]
    exact (div_le_div_iff_of_pos_left Ap (mul_pos (by norm_num) cp) up).mp inv
  have graphsAt:∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (z i) q (K/c i)→κ i q≤2*c i:=by
    filter_upwards [D.finer (own K kp),D.finer (zc.eventually_gt_atTop 0)] with i cap cp q path
    have near:d i q≤K/c i:=path.dist_le
    apply cap q near
    have neg:=real_inner_le_norm (X i (z i)-X i q) n
    rw [inner_sub_left,cn.1,mul_one,←dist_eq_norm,dist_comm] at neg
    change -A/(4*c i)≤ inner ℝ (X i q) n-inner ℝ (X i (z i)) n
    change dist (X i q) (X i (z i))≤K/c i at near
    rw [show -A/(4*c i)=-(K/c i) by dsimp only [A];ring]
    linarith only [neg,near]
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  refine ⟨n,sg,cn,w,ws,wh,wu,z,T,zw,zc,tg,law.mono (fun _ row=>⟨row.2.1,row.2.2.1⟩),graphs s D.marks.positive (D.marks.shrinks.mono_left D.finer) z nz normal (zw.mono_left D.finer) (zc.mono_left D.finer) graphsAt,own,?_⟩
  intro t tz tp B upper
  let l:Filter ℕ:=D.l
  have control(J:ℝ)(jp:0<J)(b:ℝ)(bp:0<b):∀ᶠ i in l,∀q:s.carrier,d i q≤J*t i→b*t i≤Δ i q→t i*κ i q≤ max B (2*A/b):=by
    have sz:Tendsto (fun i=>J*t i) l (𝓝 0):=by simpa only [mul_zero] using tz.const_mul J
    have err:Tendsto (fun i=>ε i*J) l (𝓝 0):=by simpa only [zero_mul] using (ez.mono_left D.finer).mul_const J
    filter_upwards [D.finer room,D.finer law,tp,upper,sz.eventually_lt_const (half_pos rp),err.eventually_lt_const (half_pos bp)] with i inside row tpos ub small tiny q near high
    by_cases low:κ i q≤T i
    · exact ((mul_le_mul_of_nonneg_left low tpos.le).trans ub).trans (le_max_left _ _)
    have cp:=row.2.1.trans_le row.2.2.1
    have up:0<κ i q:=row.2.1.trans (lt_of_not_ge low)
    have comp:=row.2.2.2 q (inside q (near.trans small.le)) (lt_of_not_ge low).le
    change Δ i q≤A/κ i q-A/c i+ε i*dist (o i) (X i q) at comp
    rw [dist_comm] at comp
    have toll:ε i*d i q≤(b/2)*t i:=calc
      ε i*d i q≤ε i*(J*t i):=mul_le_mul_of_nonneg_left near row.1.le
      _=(ε i*J)*t i:=by ring
      _≤(b/2)*t i:=mul_le_mul_of_nonneg_right tiny.le tpos.le
    change Δ i q≤A/κ i q-A/c i+ε i*d i q at comp
    have inv:(b/2)*t i≤A/κ i q:=by linarith only [comp,high,toll,div_pos Ap cp]
    have val:= (le_div_iff₀ up).mp inv
    apply le_trans _ (le_max_right B (2*A/b))
    apply (le_div_iff₀ bp).mpr
    nlinarith only [val]
  refine ⟨control,?_⟩
  intro x hx
  by_contra! positive
  obtain ⟨q,arrives,hot,_⟩:=every_true_curvature_concentration_of_a_moving_secondary_zoom_is_realized_on_the_same_filter_by_actual_cores_with_growing_original_intrinsic_control s core D.finer D.marks.positive tp hx
  let Z:=fun i=>(t i)⁻¹ • (X i (q i)-o i)
  change Tendsto Z l (𝓝 x) at arrives
  have hn:=arrives.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=n))
  have hi:∀ᶠ i in l,inner ℝ x n/2< inner ℝ (Z i) n:=hn (Ioi_mem_nhds (half_lt_self positive))
  have nd:∀ᶠ i in l,‖Z i‖<‖x‖+1:=arrives.norm.eventually_lt_const (by linarith)
  have kb:0<‖x‖+1:=by positivity
  have bh:=half_pos positive
  obtain ⟨i,⟨⟨⟨⟨pos,big⟩,high⟩,sz⟩,contr⟩⟩:=((((tp.and (hot.eventually_gt_atTop (max B (2*A/(inner ℝ x n/2))))).and hi).and nd).and (control (‖x‖+1) kb _ bh)).exists
  have near:d i (q i)≤(‖x‖+1)*t i:=by
    change ‖(t i)⁻¹ • (X i (q i)-o i)‖<‖x‖+1 at sz
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,←dist_eq_norm,←div_eq_inv_mul] at sz
    exact ((div_lt_iff₀ pos).mp sz).le
  have inSector:(inner ℝ x n/2)*t i≤Δ i (q i):=by
    change inner ℝ x n/2< inner ℝ ((t i)⁻¹ • (X i (q i)-o i)) n at high
    rw [real_inner_smul_left,inner_sub_left,←div_eq_inv_mul] at high
    exact ((lt_div_iff₀ pos).mp high).le
  exact big.not_ge (contr (q i) near inSector)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_one_actual_macroscopic_spiral_where_the_whole_positive_spatial_halfspace_is_curvature_regular_at_all_scales_up_to_the_inverse_curvature_cutoff
