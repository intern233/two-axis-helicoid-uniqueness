import TwoAxisHelicoid.PaperAtAFirstMergerAnUpperVariationalCoreCanCarryAnyPrescribedMacroscopicSpiralsAndAnArbitrarilyLargeVariationalWeightWhileItsWholeGrowingParentScaleTruePathBallStaysBelowTheVanishingCeiling
import TwoAxisHelicoid.PaperEveryNonemptySecondarySingularSetAtAnExactUpperVariationalCoreScaleContainsOneLowerSingularityApproachableWithinEveryPrescribedDivergingNormalizedTruePathBudget
import TwoAxisHelicoid.PaperAtEveryFirstMergerOneTrueUpperVariationalSpiralHasNoCurvatureSingularitiesBetweenMinusItsFullWeightAndAPositiveHeightAndEveryNonemptySingularSetReachesItsLowerBoundaryOrBelow
set_option maxHeartbeats 950000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- An original first-merger core bearing prescribed macroscopic spiral
turns admits an arbitrarily deep regular horizontal slab in its exact
curvature scale. A single lower singularity, when the singular set
is nonempty, shares the original expanding one-sided ball on every
later choice of slowly shrinking path budget. -/
theorem every_first_merger_has_a_spiral_core_with_an_arbitrarily_deep_regular_horizontal_slab_and_one_slowly_reachable_lower_singularity_sharing_its_growing_true_parent_scale_one_sided_ball_if_the_singular_set_is_nonempty {m:ℕ}(count:24≤ m){σ₀:ℝ}(sp:0<σ₀)(B:ℝ):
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
          ∀ᶠ i in (D.l:Filter ℕ),HasShortPhysicalPath (X i) (p i) (q i) (d i) ∧
            ∀u:s.carrier,HasShortPhysicalPath (X i) (q i) u (R i/4)→inner ℝ (X i u) n≤(R i)⁻¹) := by
  obtain ⟨A,Ap,bound,all⟩:=at_every_first_merger_an_upper_variational_core_can_carry_any_prescribed_macroscopic_spirals_and_arbitrarily_large_variational_weight_with_its_entire_growing_true_parent_scale_path_ball_below_the_vanishing_ceiling count sp B
  refine ⟨A,Ap,bound,?_⟩
  intro s core a D v flat ν normal X κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,p,pw,pc,⟨R,rg,roof⟩,spiral,law,_,full⟩:=all D flat normal
  let c:=fun i=>κ i (p i)
  let o:=fun i=>X i (p i)
  let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ)
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  have az:=D.marks.shrinks.mono_left D.finer
  have pos:= (pc.eventually_gt_atTop 0).mono fun i hi=>inv_pos.mpr hi
  have shr:=tendsto_inv_atTop_zero.comp pc
  have affine(M:ℝ)(mp:0<M)(e:ℝ)(ep:0<e):∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (p i) q (M/c i)→(inner ℝ (X i q-o i) n+(A-e)/c i)*κ i q≤A:=by
    filter_upwards [law M mp e ep] with i old q path
    rw [inner_sub_left];exact old q path
  obtain ⟨β,bp,_,_,keep⟩:=a_fixed_intrinsic_curvature_window_at_a_moving_remote_mark_gives_actual_spatial_curvature_control_and_excludes_all_true_secondary_concentrations_in_a_fixed_neighborhood_of_its_limit (show 0<A/4 by positivity)
  have centered:Tendsto (fun i=>c i • (X i (p i)-o i)) (D.l:Filter ℕ) (𝓝 0):=by simp only [o,sub_self,smul_zero];exact tendsto_const_nhds
  have reg:(0:E3)∉S:=by intro hit;have bd:=(keep s D.l p o nz D.marks.positive az pc pw centered full).2 0 hit;rw [dist_self] at bd;exact bp.not_ge bd
  have unit:∀ᶠ i in (D.l:Filter ℕ),1≤(c i)⁻¹*κ i (p i):=(pc.eventually_gt_atTop 0).mono fun _ ci=>(inv_mul_cancel₀ ci.ne').ge
  obtain ⟨η,ep,gap⟩:=at_a_regular_but_persistently_curved_material_origin_of_a_first_merger_secondary_zoom_a_whole_infinite_horizontal_slab_across_the_origin_contains_no_true_secondary_curvature_singularities D nz wh cn normal p pos shr pw reg ⟨1,zero_lt_one,unit⟩
  have sharp(x:E3)(hit:x∈S):inner ℝ x n≤ -A ∨ η≤ inner ℝ x n:=by
    rcases the_whole_open_horizontal_interval_from_minus_the_full_variational_weight_to_zero_is_free_of_genuine_secondary_singularities_at_the_exact_scale_of_any_upper_variational_first_merger_core D nz wh cn normal p Ap pw pc affine x hit with low|positive
    · exact Or.inl low
    · exact Or.inr (by simpa only [abs_of_nonneg positive] using gap x hit)
  refine ⟨n,sg,cn,w,ws,wh,wu,p,pw,pc,spiral,R,rg,roof,η,ep,sharp,?_,?_⟩
  · intro K compact within
    have free(x:E3)(xk:x∈K):x∉S:=fun hit=>(sharp x hit).elim (within x xk).1.not_ge (within x xk).2.not_ge
    obtain ⟨U,op,sub,H,hp,ev⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a (fun i=>(c i)⁻¹) o D.l compact free
    exact ⟨U,op,sub,H,hp,by simpa only [inv_inv] using ev⟩
  · intro nonempty
    obtain ⟨x,hit,low,go⟩:=every_nonempty_genuine_secondary_singular_set_at_an_exact_upper_variational_core_scale_has_one_fixed_lower_singularity_approachable_within_every_prescribed_diverging_normalized_true_path_budget s D.l D.finer p nz Ap D.marks.positive az pw pc affine nonempty
    refine ⟨x,hit,low,?_⟩
    intro d dz slow
    obtain ⟨q,loc,hot,paths⟩:=go d slow
    refine ⟨q,loc,hot,?_⟩
    filter_upwards [paths,roof,dz.eventually_lt_const zero_lt_one,rg.eventually_gt_atTop 4] with i path cap small large
    refine ⟨path,fun u next=>cap u ?_⟩
    have joined:=(path.mono (show d i≤R i/4 by linarith only [small,large])).trans_double next
    convert joined using 1;ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_a_spiral_core_with_an_arbitrarily_deep_regular_horizontal_slab_and_one_slowly_reachable_lower_singularity_sharing_its_growing_true_parent_scale_one_sided_ball_if_the_singular_set_is_nonempty
