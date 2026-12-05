import TwoAxisHelicoid.PaperAReachableActualLowerConcentratingSequenceCanBeMovedByVanishingRelativePathLengthToSelfControlledCurvatureCoresAtTheSameSecondaryPoint
import TwoAxisHelicoid.PaperAnUpperFirstMergerCoreWithAnyPrescribedSpiralsHasAnArbitrarilyDeepEntireRegularSlabAndAnyNonemptyOwnScaleSingularSetHasOneLowerCoreReachableInsideTheSameExpandingParentHalfspaceBall
set_option maxHeartbeats 950000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The same lower singularity admits strongly controlled cores carrying
actual macroscopic spirals of every prescribed turn count. Each such
mark and its original upper variational spiral share one expanding
parent-scale one-sided physical ball. -/
theorem any_prescribed_upper_first_merger_spiral_can_be_paired_inside_the_same_expanding_true_parent_scale_one_sided_balls_with_strong_lower_cores_bearing_macroscopic_spirals_of_every_turn_count_at_one_fixed_deep_singularity {m:ℕ}(count:24≤ m){σ₀:ℝ}(sp:0<σ₀)(B:ℝ):
    ∃A>0,B<A ∧ ∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {v:E3},IsFlatBlowdownPlane D.atlas v 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun u=>a i • s.position u)
    ∃n:E3,(n=v ∨ n= -v) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃p:ℕ→s.carrier,
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    let Z:=fun i (q:s.carrier)=>c i • (X i q-o i)
    let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧
    (∃σ L C:ℝ,0<σ ∧ σ≤σ₀ ∧ 0<L ∧ 1≤C ∧ ∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (C/c i) L m σ)) ∧
    ∃R:ℕ→ℝ,Tendsto R (D.l:Filter ℕ) atTop ∧
      (∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (p i) q (R i/2)→inner ℝ (X i q) n≤(R i)⁻¹) ∧
      ∃η>0,(∀x∈S,inner ℝ x n≤ -A ∨ η≤ inner ℝ x n) ∧
        (∀K:Set E3,IsCompact K→(∀x∈K,-A< inner ℝ x n ∧ inner ℝ x n<η)→∃U:Set E3,IsOpen U ∧ K⊆U ∧ ∃H>0,
        ∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,Z i u∈U→(c i)⁻¹*κ i u≤H) ∧
        (S.Nonempty→∃x∈S,inner ℝ x n≤ -A ∧
          ∀d:ℕ→ℝ,Tendsto d (D.l:Filter ℕ) (𝓝 0)→Tendsto (fun i=>d i*c i) (D.l:Filter ℕ) atTop→∃q:ℕ→s.carrier,
          Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) ∧ Tendsto (fun i=>(c i)⁻¹*κ i (q i)) (D.l:Filter ℕ) atTop ∧
          (∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (q i) u (K/κ i (q i))→κ i u≤2*κ i (q i)) ∧
          (∀N:ℕ,24≤N→∀ρ>0,∃σ L C:ℝ,0<σ ∧ σ≤ρ ∧ 0<L ∧ 1≤C ∧ ∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (q i) (C/κ i (q i)) L N σ)) ∧
          ∀ᶠ i in (D.l:Filter ℕ),HasShortPhysicalPath (X i) (p i) (q i) (d i) ∧
            ∀u:s.carrier,HasShortPhysicalPath (X i) (q i) u (R i/4)→inner ℝ (X i u) n≤(R i)⁻¹) := by
  obtain ⟨A,Ap,large,all⟩:=every_first_merger_has_a_spiral_core_with_an_arbitrarily_deep_regular_horizontal_slab_and_one_slowly_reachable_lower_singularity_sharing_its_growing_true_parent_scale_one_sided_ball_if_the_singular_set_is_nonempty count sp B
  refine ⟨A,Ap,large,?_⟩
  intro s core a D v flat ν normal X κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,p,pw,pc,upper,R,rg,roof,η,ep,slab,uniform,lower⟩:=all D flat normal
  refine ⟨n,sg,cn,w,ws,wh,wu,p,pw,pc,upper,R,rg,roof,η,ep,slab,uniform,?_⟩
  intro nonempty
  obtain ⟨x,hit,bottom,go⟩:=lower nonempty
  refine ⟨x,hit,bottom,?_⟩
  intro d dz slow
  let c:=fun i=>κ i (p i)
  let o:=fun i=>X i (p i)
  let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
  have hz:Tendsto (fun i=>d i/2) (D.l:Filter ℕ) (𝓝 0):=by simpa only [zero_div] using dz.div_const 2
  have fast:Tendsto (fun i=>(d i/2)*c i) (D.l:Filter ℕ) atTop:=by
    have h:=slow.const_mul_atTop (by norm_num:0<(1/2:ℝ))
    convert h using 1;funext i;ring
  obtain ⟨q,qx,qh,paths⟩:=go (fun i=>d i/2) hz fast
  obtain ⟨r,e,ez,rx,rh,move,control⟩:=every_actual_sequence_at_a_secondary_concentration_can_be_moved_by_vanishing_normalized_true_path_cost_to_curvature_cores_with_growing_self_control_in_the_same_frame s D.marks.positive pc o q qx qh
  have location:Tendsto (fun i=>X i (r i)) (D.l:Filter ℕ) (𝓝 w):=by
    have sum:Tendsto (fun i=>(c i)⁻¹ • Z i (r i)+o i) (D.l:Filter ℕ) (𝓝 w):=by simpa only [Function.comp_apply,zero_smul,zero_add] using ((tendsto_inv_atTop_zero.comp pc).smul rx).add pw
    exact sum.congr' ((pc.eventually_gt_atTop 0).mono fun i ci=>by dsimp only [Z];rw [smul_smul,inv_mul_cancel₀ ci.ne',one_smul,sub_add_cancel])
  have high:Tendsto (fun i=>κ i (r i)) (D.l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono' _ _ rh
    filter_upwards [pc.eventually_ge_atTop 1] with i hi
    apply mul_le_of_le_one_left (surfaceCurvatureScale_nonnegative _ _)
    simpa only [inv_one] using inv_anti₀ zero_lt_one hi
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  refine ⟨r,rx,rh,control,?_,?_⟩
  · intro N n24 ρ rp
    obtain ⟨K,kp,graphs⟩:=one_fixed_intrinsic_curvature_control_radius_for_the_requested_turn_count_and_slope_gives_genuine_macroscopic_original_interleaving_spirals_at_any_remote_high_core n24 rp
    exact graphs s D.marks.positive (D.marks.shrinks.mono_left D.finer) r nz normal location high (control K kp)
  · filter_upwards [paths,move,roof,fast.eventually_ge_atTop 1,ez.eventually_lt_const zero_lt_one,pc.eventually_gt_atTop 0,dz.eventually_lt_const zero_lt_one,rg.eventually_gt_atTop 4] with i base step cap pay short ci small big
    have budget:e i/c i≤d i/2:=(div_le_iff₀ ci).mpr (short.le.trans pay)
    have together:=base.1.trans_double (step.mono budget)
    have path:HasShortPhysicalPath (X i) (p i) (r i) (d i):=by convert together using 1;ring
    refine ⟨path,fun u next=>cap u ?_⟩
    have joined:=(path.mono (show d i≤R i/4 by linarith only [small,big])).trans_double next
    convert joined using 1;ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_prescribed_upper_first_merger_spiral_can_be_paired_inside_the_same_expanding_true_parent_scale_one_sided_balls_with_strong_lower_cores_bearing_macroscopic_spirals_of_every_turn_count_at_one_fixed_deep_singularity
