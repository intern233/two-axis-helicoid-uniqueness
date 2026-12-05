import TwoAxisHelicoid.PaperAtEveryControlledCoreWithADistantPositiveCurvatureCoreEitherSomeFixedOwnScalePositiveWindowsHaveArbitrarilyLargeCurvatureProductsOrThereIsAnIntermediateFirstCrossingWithAnEntireInfiniteRegularHorizontalSlab
import TwoAxisHelicoid.PaperEveryPositiveUnitFirstCrossingNearTheRemoteUnitCoreAdmitsOneExpandingTrueEmbeddedDiskAndABoundedPathWhichSweepsEveryIntermediateNormalHeightExactlyOnThisOriginalFilter
import TwoAxisHelicoid.PaperEveryFirstMergerHasTwoActualOrderedControlledCoresAtVanishingIntrinsicDistanceFromItsOppositeSpiralWithGenuinePositiveNormalHeightGainDominatingBothCurvatureLengths
import TwoAxisHelicoid.PaperAFirstPositiveReciprocalCurvatureCrossingOnAnyGenuineOriginalMaterialSurfaceAttainsTheThresholdExactly
import TwoAxisHelicoid.PaperUnboundedPositiveCurvatureProductsInFixedWindowsAtOneControlledOriginalCoreProduceTrueUpwardCurvatureComparableSuccessorsOnShortPathsWithAnyGivenEntirePositiveOwnScaleControlBall
import TwoAxisHelicoid.PaperAnyOriginalMaterialMarkAtVanishingScaledIntrinsicDistanceFromTheSeedOfAnExpandingOneSidedPhysicalBallHasTheSameVanishingCeilingOnItsEntireExpandingPhysicalShortPathBall
set_option maxHeartbeats 1000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Both alternatives are based at one marked original core in a growing
one-sided material ball. Arbitrarily high upward successors have true path
and curvature control, while the first-crossing alternative supplies
exact curvature, a regular horizontal slab, and a bounded crossing path. -/
theorem every_first_merger_has_a_core_inside_an_expanding_one_sided_ball_with_either_strong_accessible_upward_successors_or_exact_first_crossings_sweeping_a_whole_regular_horizontal_slab:
    ∃γ>0,∃η>0,∃P>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃(p q:ℕ→s.carrier)(S:ℕ→ℝ),
    let d:=fun i (v:s.carrier)=>dist (X i v) (X i (p i))
    let h:=fun i (v:s.carrier)=>inner ℝ (X i v-X i (p i)) n
    Tendsto S (D.l:Filter ℕ) atTop ∧
    (∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (S i/2)→S i<‖coordinateToEuclidean (s.position u)‖ ∧ inner ℝ (X i u) n<(S i)⁻¹) ∧
    Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>X i (q i)) (D.l:Filter ℕ) (𝓝 w) ∧
    Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop ∧
    (∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀v:s.carrier,HasShortPhysicalPath (X i) (p i) v (K/κ i (p i))→κ i v≤2*κ i (p i)) ∧
    Tendsto (fun i=>d i (q i)*κ i (q i)) (D.l:Filter ℕ) atTop ∧ (∀ᶠ i in (D.l:Filter ℕ),0<h i (q i)) ∧ (
    (∀H>0,∀R>0,∃L>0,∃δ>0,∀ᶠ i in (D.l:Filter ℕ),∃u:s.carrier,
      HasShortPhysicalPath (X i) (p i) u (L/κ i (p i)) ∧ δ*κ i (p i)≤κ i u ∧ κ i u≤2*κ i (p i) ∧
      H/κ i (p i)<h i u ∧ R<(h i u-H/κ i (p i))*κ i u ∧
      ∀v:s.carrier,HasShortPhysicalPath (X i) u v (R/κ i u)→H/κ i (p i)< h i v ∧ κ i v≤2*κ i u) ∨
    ∃C>0,∀B≥C,∃z:ℕ→s.carrier,
      let t:=fun i=>d i (z i)
      let o:=fun i=>X i (p i)
      let Z:=fun i (v:s.carrier)=>(t i)⁻¹ • (X i v-o i)
      let Y:=fun i (u:s.carrier)=>(t i)⁻¹ • (a i • s.position u-a i • s.position (p i))
      let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
      let H:=B+2+γ⁻¹
      ∃v:E3,‖v‖=1 ∧ γ≤ inner ℝ v n ∧ Tendsto (fun i=>Z i (z i)) (D.l:Filter ℕ) (𝓝 v) ∧
        Tendsto t (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>t i*κ i (p i)) (D.l:Filter ℕ) atTop ∧
        (∀ᶠ i in (D.l:Filter ℕ),0<t i ∧ t i≤d i (q i) ∧ γ*t i<h i (z i) ∧ t i*κ i (z i)=H ∧
          (∀v:s.carrier,0≤h i v→d i v<t i→d i v*κ i v<H) ∧
          ∃R>1/(10*t i),∃V:Set s.carrier,p i∈V ∧ z i∈V ∧ ThinSlabVerticalDisk s.carrier (Y i) V R 2 ∧
            ∃β:Path (p i) (z i),(∀u:unitInterval,β u∈V ∧ ‖Z i (β u)‖<P) ∧
              ∀h∈Icc (0:ℝ) γ,∃u:unitInterval,inner ℝ (Z i (β u)) n=h) ∧
        (0:E3)∈S ∧ (∀x:E3,0< inner ℝ x n→inner ℝ x n<η→x∉S) ∧
        ∀A:Set E3,IsCompact A→(∀x∈A,0< inner ℝ x n ∧ inner ℝ x n<η)→
          ∃U:Set E3,IsOpen U ∧ A⊆U ∧ ∃L>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,Z i u∈U→t i*κ i u≤L) := by
  classical
  obtain ⟨γ,gp,η,ep,either⟩:=every_controlled_first_merger_core_with_a_distant_positive_curvature_core_has_unbounded_products_in_fixed_positive_windows_or_first_crossings_with_an_entire_singularity_free_horizontal_slab
  obtain ⟨P,pp,path⟩:=every_positive_unit_first_crossing_in_a_shrinking_zoom_of_a_remote_core_of_diverging_normalized_curvature_has_a_single_bounded_path_in_one_expanding_true_disk_sweeping_all_intermediate_heights
  obtain ⟨A,_,γ₀,g₀,base⟩:=every_first_merger_has_two_ordered_actual_cores_intrinsically_close_to_its_same_spiral_whose_positive_physical_height_gap_dominates_both_curvature_lengths
  refine ⟨γ,gp,η,ep,P,pp,?_⟩
  intro s core a D m flat ν normal X κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,_,_,_,all⟩:=base D flat normal
  obtain ⟨_,_,_,_,_,_,_,seed,p,q,S,e,K,ez,sgrow,grow,_,_,info⟩:=all (M:=24) (by norm_num) 1 zero_lt_one
  let d:=fun i (v:s.carrier)=>dist (X i v) (X i (p i))
  let h:=fun i (v:s.carrier)=>inner ℝ (X i v-X i (p i)) n
  have loc(y:ℕ→s.carrier)(alt:∀i,y i=p i ∨ y i=q i):Tendsto (fun i=>X i (y i)) (D.l:Filter ℕ) (𝓝 w):=by
    have small:Tendsto (fun i=>A*e i) (D.l:Filter ℕ) (𝓝 0):=by simpa only [mul_zero] using ez.const_mul A
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    filter_upwards [info,small.eventually_lt_const pos] with i f upper
    exact ((f.2.2.2.2.2.2.2.2 (y i) (alt i)).2.1).trans_lt upper
  have pw:=loc p (fun _=>Or.inl rfl)
  have qw:=loc q (fun _=>Or.inr rfl)
  have pc:Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono' _ _ grow
    filter_upwards [info,ez.eventually_lt_const zero_lt_one] with i f small
    have high:= (f.2.2.2.2.2.2.2.2 (p i) (Or.inl rfl)).2.2.1
    exact high.le.trans (mul_le_of_le_one_left (surfaceCurvatureScale_nonnegative _ _) small.le)
  have cap(L:ℝ)(_lp:0<L):∀ᶠ i in (D.l:Filter ℕ),∀v:s.carrier,HasShortPhysicalPath (X i) (p i) v (L/κ i (p i))→κ i v≤2*κ i (p i):=by
    filter_upwards [info,grow.eventually_ge_atTop L,pc.eventually_gt_atTop 0] with i f bound pos v move
    exact (f.2.2.2.2.2.2.2.2 (p i) (Or.inl rfl)).2.2.2.2.2 v (move.mono ((div_le_div_iff_of_pos_right pos).mpr bound))
  have qg:Tendsto (fun i=>d i (q i)*κ i (q i)) (D.l:Filter ℕ) atTop:=tendsto_atTop_mono' _ (info.mono (fun i f=>(f.2.2.2.2.2.2.2.2 (q i) (Or.inr rfl)).2.2.2.1)) grow
  have qh:∀ᶠ i in (D.l:Filter ℕ),0<h i (q i):=info.mono fun i f=>(mul_nonneg g₀.le dist_nonneg).trans_lt f.2.2.2.2.2.2.2.1
  have tiny:Tendsto (fun i=>d i (q i)) (D.l:Filter ℕ) (𝓝 0):=by simpa only [dist_self] using qw.dist pw
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  have unit:Tendsto (fun i=>‖X i (p i)‖) (D.l:Filter ℕ) (𝓝 1):=by simpa only [wu] using pw.norm
  have ceiling:= a_nearby_original_mark_in_an_expanding_one_sided_physical_ball_inherits_the_same_height_ceiling_on_its_entire_half_radius_short_path_ball s D.marks.positive sgrow grow seed p (fun i u=>S i<‖coordinateToEuclidean (s.position u)‖ ∧ inner ℝ (X i u) n<(S i)⁻¹) (info.mono (fun i f=>⟨(f.2.2.2.2.2.2.2.2 (p i) (Or.inl rfl)).1,fun u inside=>(f.2.2.2.2.2.1 u inside).2⟩))
  refine ⟨n,sg,cn,w,ws,wh,wu,p,q,S,sgrow,ceiling,pw,qw,pc,cap,qg,qh,?_⟩
  rcases either D cn nz wh normal p q pw pc cap tiny (qh.mono fun _ v=>v.le) qg with unbounded|⟨C,cp,thresholds⟩
  · exact Or.inl (unbounded_positive_side_distance_curvature_products_in_fixed_windows_of_the_same_controlled_original_core_force_short_true_upward_successors_with_comparable_curvature_and_any_prescribed_own_scale_ball D cn nz wh normal p pw pc cap unbounded)
  · right
    refine ⟨C,cp,?_⟩
    intro B bc
    obtain ⟨z,v,vu,vh,lim,sh,high,event,origin,strip,compact⟩:=thresholds B bc
    let t:=fun i=>d i (z i)
    let H:=B+2+γ⁻¹
    have one:1<H:=by dsimp only [H];linarith only [cp.trans_le bc,inv_pos.mpr gp]
    have paths:=path s p z n D.marks.positive (D.marks.shrinks.mono_left D.finer) unit sh high (event.mono (fun _ f=>⟨f.1,f.2.2.1⟩))
    refine ⟨z,v,vu,vh,lim,sh,high,?_,origin,strip,compact⟩
    filter_upwards [event,paths] with i f disk
    have exactValue:=first_spatial_crossing_above_one_attains_the_exact_true_curvature_threshold s (D.marks.positive i) one (X i (p i)) (z i) rfl f.2.2.2.1 (f.2.2.2.2.2.imp Eq.symm id)
    refine ⟨f.1,f.2.1,f.2.2.1,exactValue,f.2.2.2.2.1,?_⟩
    simpa only [map_smul,map_sub] using disk
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_a_core_inside_an_expanding_one_sided_ball_with_either_strong_accessible_upward_successors_or_exact_first_crossings_sweeping_a_whole_regular_horizontal_slab
