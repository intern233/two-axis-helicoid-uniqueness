import TwoAxisHelicoid.PaperEveryFirstMergerHasAnUpperVariationalCoreWithARegularUnitCurvatureOriginAndAnUnconditionalGenuineLowerOwnScaleSingularityAccessibleWithinEverySlowlyShrinkingTruePathBudgetWhileAPositiveCurvedSheetEscapes
import TwoAxisHelicoid.PaperAnyMaterialSampleOfPersistentSecondaryCurvatureEitherHitsTheUniqueTrueSingularityAtItsLevelOrItsLevelHasAnEntireOpenHorizontalSlabFreeOfSingularities
import TwoAxisHelicoid.PaperAnyPrescribedUpperFirstMergerSpiralCanBePairedInsideTheSameExpandingParentOneSidedBallsWithStrongLowerCoresBearingOppositelyOrientedMacroscopicSpiralsOfEveryTurnCountAtOneFixedDeepSingularity
set_option maxHeartbeats 950000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Every first merger has three height-separated spatial marks in one
exact curvature normalization. The positive one has persistent genuine
curvature and escapes intrinsically. The lower one is a genuine
singularity reached by fully controlled macroscopic spiral cores inside
the original one-sided balls. -/
theorem every_first_merger_unconditionally_has_a_regular_unit_curvature_variational_core_an_escaping_positive_curved_spatial_mark_and_a_fixed_lower_singularity_whose_accessible_strong_cores_carry_all_macroscopic_spirals_in_the_same_one_sided_ball
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun u=>a i • s.position u)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃A₀>0,∃T>0,∃d>0,∃W>0,∀A>0,A<A₀→∃p q:ℕ→s.carrier,
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-o i) n
    let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧
    (∀M>0,∀e>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→(h i u+(A-e)/c i)*κ i u≤A) ∧
    (∀ᶠ i in (D.l:Filter ℕ),‖Z i (q i)‖≤T ∧ d< inner ℝ (Z i (q i)) n ∧ A₀<h i (q i)*κ i (q i)) ∧
    (∀M>0,∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i)) ∧
    (∃y:E3,d≤ inner ℝ y n ∧ ‖y‖≤T ∧ Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 y) ∧
      (∀ᶠ i in (D.l:Filter ℕ),A₀/T≤(c i)⁻¹*κ i (q i)) ∧ (y∈S ∨ ∃ζ>0,∀z∈S,ζ≤|inner ℝ z n-inner ℝ y n|)) ∧
    ∃R:ℕ→ℝ,Tendsto R (D.l:Filter ℕ) atTop ∧ (∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (R i/2)→inner ℝ (X i u) n≤(R i)⁻¹) ∧
    ∃η>0,(∀x∈S,inner ℝ x n≤ -A ∨ η≤ inner ℝ x n) ∧
      ∃x∈S,inner ℝ x n≤ -A ∧ ‖x‖≤W ∧
        ∀v:ℕ→ℝ,Tendsto v (D.l:Filter ℕ) (𝓝 0)→Tendsto (fun i=>v i*c i) (D.l:Filter ℕ) atTop→∃r:ℕ→s.carrier,
        Tendsto (fun i=>Z i (r i)) (D.l:Filter ℕ) (𝓝 x) ∧ Tendsto (fun i=>(c i)⁻¹*κ i (r i)) (D.l:Filter ℕ) atTop ∧
        (∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (r i) u (K/κ i (r i))→κ i u≤2*κ i (r i)) ∧
        (∀N:ℕ,24≤N→∀ρ>0,∃σ L C:ℝ,0<σ ∧ σ≤ρ ∧ 0<L ∧ 1≤C ∧ ∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (r i) (C/κ i (r i)) L N σ)) ∧
        ∀ᶠ i in (D.l:Filter ℕ),HasShortPhysicalPath (X i) (p i) (r i) (v i) ∧ ∀u:s.carrier,HasShortPhysicalPath (X i) (r i) u (R i/4)→inner ℝ (X i u) n≤(R i)⁻¹ := by
  intro X κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,A₀,smallWeight,T,tp,Dh,dh,W,wp,build⟩:=every_first_merger_has_at_every_sufficiently_small_variational_weight_a_regular_unit_curvature_origin_an_unconditional_reachable_lower_singularity_and_a_positive_curved_sheet_escaping_every_fixed_intrinsic_window D flat normal
  refine ⟨n,sg,cn,w,ws,wh,wu,A₀,smallWeight,T,tp,Dh,dh,W,wp,?_⟩
  intro A Ap small
  obtain ⟨p,q,pw,pc,law,found,escape,⟨R,rg,roof⟩,η,ep,gap,x,hit,low,bound,go⟩:=build A Ap small
  let c:=fun i=>κ i (p i)
  let o:=fun i=>X i (p i)
  let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  obtain ⟨y,inY,atY⟩:=(isCompact_closedBall (0:E3) T).ultrafilter_le_nhds' (D.l.map (fun i=>Z i (q i))) (show ∀ᶠ i in (D.l:Filter ℕ),Z i (q i)∈closedBall 0 T from found.mono fun _ f=>mem_closedBall_zero_iff.mpr f.1)
  have here:Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 y):=atY
  have positive:Dh≤ inner ℝ y n:=ge_of_tendsto (here.inner (tendsto_const_nhds (x:=n))) (found.mono fun _ f=>f.2.1.le)
  have high:∀ᶠ i in (D.l:Filter ℕ),A₀/T≤(c i)⁻¹*κ i (q i):=by
    filter_upwards [found,pc.eventually_gt_atTop 0] with i f ci
    have h:=abs_real_inner_le_norm (Z i (q i)) n
    rw [cn.1,mul_one] at h
    have lead:= (le_abs_self _).trans (h.trans f.1)
    change inner ℝ (c i • (X i (q i)-o i)) n≤T at lead
    rw [real_inner_smul_left] at lead
    have coef:inner ℝ (X i (q i)-o i) n≤T/c i:=(le_div_iff₀ ci).mpr (by rwa [mul_comm])
    have hbound:=mul_le_mul_of_nonneg_right coef (surfaceCurvatureScale_nonnegative (fun u=>a i • s.position u) (q i))
    have gain:=f.2.2.le.trans hbound
    apply (div_le_iff₀ tp).mpr
    change A₀≤T/c i*κ i (q i) at gain
    convert gain using 1;ring
  have gapY:=(any_material_mark_with_persistent_secondary_curvature_either_hits_the_unique_singularity_at_its_height_or_lies_in_an_entire_open_horizontal_slab_of_regular_heights D nz wh cn normal p q pc pw here ⟨A₀/T,div_pos smallWeight tp,high⟩).2
  refine ⟨p,q,pw,pc,law,found,escape,⟨y,positive,mem_closedBall_zero_iff.mp inY,here,high,gapY⟩,R,rg,roof,η,ep,gap,x,hit,low,bound,?_⟩
  intro d dz slow
  have hz:Tendsto (fun i=>d i/2) (D.l:Filter ℕ) (𝓝 0):=by simpa only [zero_div] using dz.div_const 2
  have fast:Tendsto (fun i=>(d i/2)*c i) (D.l:Filter ℕ) atTop:=by
    have h:=slow.const_mul_atTop (by norm_num:0<(1/2:ℝ))
    convert h using 1;funext i;ring
  obtain ⟨u,ux,uh,paths⟩:=go (fun i=>d i/2) fast
  obtain ⟨r,e,ez,rx,rh,move,control⟩:=every_actual_sequence_at_a_secondary_concentration_can_be_moved_by_vanishing_normalized_true_path_cost_to_curvature_cores_with_growing_self_control_in_the_same_frame s D.marks.positive pc o u ux uh
  have location:Tendsto (fun i=>X i (r i)) (D.l:Filter ℕ) (𝓝 w):=by
    have sum:Tendsto (fun i=>(c i)⁻¹ • Z i (r i)+o i) (D.l:Filter ℕ) (𝓝 w):=by simpa only [Function.comp_apply,zero_smul,zero_add] using ((tendsto_inv_atTop_zero.comp pc).smul rx).add pw
    exact sum.congr' ((pc.eventually_gt_atTop 0).mono fun i ci=>by dsimp only [Z];rw [smul_smul,inv_mul_cancel₀ ci.ne',one_smul,sub_add_cancel])
  have high:Tendsto (fun i=>κ i (r i)) (D.l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono' _ _ rh
    filter_upwards [pc.eventually_ge_atTop 1] with i hi
    apply mul_le_of_le_one_left (surfaceCurvatureScale_nonnegative _ _)
    simpa only [inv_one] using inv_anti₀ zero_lt_one hi
  refine ⟨r,rx,rh,control,?_,?_⟩
  · intro N n24 ρ rp
    obtain ⟨K,kp,graphs⟩:=one_fixed_intrinsic_curvature_control_radius_for_the_requested_turn_count_and_slope_gives_genuine_macroscopic_original_interleaving_spirals_at_any_remote_high_core n24 rp
    exact graphs s D.marks.positive (D.marks.shrinks.mono_left D.finer) r nz normal location high (control K kp)
  · filter_upwards [paths,move,roof,fast.eventually_ge_atTop 1,ez.eventually_lt_const zero_lt_one,pc.eventually_gt_atTop 0,dz.eventually_lt_const zero_lt_one,rg.eventually_gt_atTop 4] with i base step cap pay short ci small big
    have budget:e i/c i≤d i/2:=(div_le_iff₀ ci).mpr (short.le.trans pay)
    have together:=base.trans_double (step.mono budget)
    have path:HasShortPhysicalPath (X i) (p i) (r i) (d i):=by convert together using 1;ring
    refine ⟨path,fun u next=>cap u ?_⟩
    have joined:=(path.mono (show d i≤R i/4 by linarith only [small,big])).trans_double next
    convert joined using 1;ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_unconditionally_has_a_regular_unit_curvature_variational_core_an_escaping_positive_curved_spatial_mark_and_a_fixed_lower_singularity_whose_accessible_strong_cores_carry_all_macroscopic_spirals_in_the_same_one_sided_ball
