import TwoAxisHelicoid.PaperAtOneFixedFirstMergerContactAndNormalEveryPositiveWeightAdmitsARealUpperVariationalCoreWithAnExpandingParentOneSidedPathBallAndTheExactOwnScaleIntrinsicBarrier
import TwoAxisHelicoid.PaperAnUpperVariationalWeightBelowTheUniformPositiveCurvatureSuccessorThresholdForcesAnIntrinsicallyEscapingPositiveSheetInOneFixedWindowAtTheActualCoreCurvatureScale
import TwoAxisHelicoid.PaperAtEveryFirstMergerOneTrueUpperVariationalSpiralHasNoCurvatureSingularitiesBetweenMinusItsFullWeightAndAPositiveHeightAndEveryNonemptySingularSetReachesItsLowerBoundaryOrBelow
import TwoAxisHelicoid.PaperAtEveryNonzeroFirstMergerFlatLevelOneSetOfThresholdsForcesOriginalPositiveCurvatureOnThePositiveSideOfEveryNearbyCoreAtEveryIntermediateScale
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- At the same first-merger contact, every sufficiently small weight
forces a true lower singularity in the exact scale of a regular unit
curvature mark. An actual curved positive sheet remains in a fixed
spatial window while escaping all finite intrinsic windows. -/
theorem every_first_merger_has_at_every_sufficiently_small_variational_weight_a_regular_unit_curvature_origin_an_unconditional_reachable_lower_singularity_and_a_positive_curved_sheet_escaping_every_fixed_intrinsic_window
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
    (∃R:ℕ→ℝ,Tendsto R (D.l:Filter ℕ) atTop ∧ ∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (R i/2)→inner ℝ (X i u) n≤(R i)⁻¹) ∧
    ∃η>0,(∀x∈S,inner ℝ x n≤ -A ∨ η≤ inner ℝ x n) ∧
      ∃x∈S,inner ℝ x n≤ -A ∧ ‖x‖≤W ∧
        ∀v:ℕ→ℝ,Tendsto (fun i=>v i*c i) (D.l:Filter ℕ) atTop→∃r:ℕ→s.carrier,
        Tendsto (fun i=>Z i (r i)) (D.l:Filter ℕ) (𝓝 x) ∧ Tendsto (fun i=>(c i)⁻¹*κ i (r i)) (D.l:Filter ℕ) atTop ∧
        ∀ᶠ i in (D.l:Filter ℕ),HasShortPhysicalPath (X i) (p i) (r i) (v i) := by
  intro X κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,all⟩:=at_one_fixed_first_merger_contact_and_normal_every_positive_weight_admits_an_upper_variational_core_with_an_expanding_parent_one_sided_path_ball_and_the_exact_own_scale_intrinsic_curvature_barrier D flat normal
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  obtain ⟨C,cp,success⟩:=all_original_material_centers_near_each_nonzero_first_merger_flat_level_have_a_positive_curvature_successor_of_definite_normal_height_at_every_intermediate_scale_with_common_constants
  obtain ⟨M,mp,ρ,rp,ε,ep,successor⟩:=success D nz wh cn normal
  let T:=C*(M+1)
  have tp:0<T:=mul_pos cp (by positivity)
  obtain ⟨W,wp,capture⟩:=one_and_the_same_lower_singularity_forced_by_intrinsic_escape_at_an_upper_variational_core_is_approached_by_actual_high_material_with_true_paths_within_every_prescribed_diverging_normalized_budget tp
  refine ⟨n,sg,cn,w,ws,wh,wu,ε/2,half_pos ep,T,tp,(M+1)/2,by positivity,W,wp,?_⟩
  intro A Ap small
  obtain ⟨p,pw,pc,roof,law,full⟩:=all A Ap
  let o:=fun i=>X i (p i)
  let c:=fun i=>κ i (p i)
  let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ)
  have az:=D.marks.shrinks.mono_left D.finer
  obtain ⟨q,info,escape⟩:=an_upper_variational_weight_below_the_uniform_positive_successor_product_forces_an_intrinsically_escaping_original_positive_sheet_in_a_fixed_spatial_window_at_the_exact_core_curvature_scale s D.l p Ap small mp rp pw pc law successor
  obtain ⟨x,xs,low,bound,paths⟩:=capture s D.l D.finer p q nz Ap D.marks.positive az pw pc law (info.mono fun _ f=>f.1) escape
  obtain ⟨β,bp,_,_,keep⟩:=a_fixed_intrinsic_curvature_window_at_a_moving_remote_mark_gives_actual_spatial_curvature_control_and_excludes_all_true_secondary_concentrations_in_a_fixed_neighborhood_of_its_limit (show 0<A/4 by positivity)
  have centered:Tendsto (fun i=>c i • (X i (p i)-o i)) (D.l:Filter ℕ) (𝓝 0):=by simp only [o,sub_self,smul_zero];exact tendsto_const_nhds
  have reg:(0:E3)∉S:=by intro hit;have bd:=(keep s D.l p o nz D.marks.positive az pc pw centered full).2 0 hit;rw [dist_self] at bd;exact bp.not_ge bd
  have unit:∀ᶠ i in (D.l:Filter ℕ),1≤(c i)⁻¹*κ i (p i):=(pc.eventually_gt_atTop 0).mono fun _ ci=>(inv_mul_cancel₀ ci.ne').ge
  have pos:= (pc.eventually_gt_atTop 0).mono fun i hi=>inv_pos.mpr hi
  obtain ⟨η,yp,gap⟩:=at_a_regular_but_persistently_curved_material_origin_of_a_first_merger_secondary_zoom_a_whole_infinite_horizontal_slab_across_the_origin_contains_no_true_secondary_curvature_singularities D nz wh cn normal p pos (tendsto_inv_atTop_zero.comp pc) pw reg ⟨1,zero_lt_one,unit⟩
  refine ⟨p,q,pw,pc,law,?_,escape,roof,η,yp,?_,x,xs,low,bound,paths⟩
  · filter_upwards [info,pc.eventually_gt_atTop 0] with i properties ci
    refine ⟨?_,?_,properties.2.2⟩
    · rw [norm_smul,Real.norm_of_nonneg ci.le,←dist_eq_norm,mul_comm]
      exact properties.1
    · rw [real_inner_smul_left];exact properties.2.1
  · intro y ys
    rcases the_whole_open_horizontal_interval_from_minus_the_full_variational_weight_to_zero_is_free_of_genuine_secondary_singularities_at_the_exact_scale_of_any_upper_variational_first_merger_core D nz wh cn normal p Ap pw pc law y ys with bottom|positive
    · exact Or.inl bottom
    · exact Or.inr (by simpa only [abs_of_nonneg positive] using gap y ys)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_at_every_sufficiently_small_variational_weight_a_regular_unit_curvature_origin_an_unconditional_reachable_lower_singularity_and_a_positive_curved_sheet_escaping_every_fixed_intrinsic_window
