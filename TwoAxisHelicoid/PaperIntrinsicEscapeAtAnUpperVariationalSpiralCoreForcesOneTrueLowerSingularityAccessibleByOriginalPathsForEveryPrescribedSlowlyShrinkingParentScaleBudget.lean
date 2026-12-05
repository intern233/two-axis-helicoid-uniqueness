import TwoAxisHelicoid.PaperInOneCompactSpatialWindowCurvatureWitnessesAtEveryThresholdWithFixedTruePathBudgetsSelectOneSingularityAccessibleAtEveryPrescribedDivergingOwnScaleBudget
set_option maxHeartbeats 850000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- One fixed lower singularity is approached by physical samples with
any prescribed true path budget whose ratio to the curvature length
diverges. The spatial singularity is selected before choosing that
budget. -/
theorem one_and_the_same_lower_singularity_forced_by_intrinsic_escape_at_an_upper_variational_core_is_approached_by_actual_high_material_with_true_paths_within_every_prescribed_diverging_normalized_budget {T:ℝ}(tp:0<T):
    ∃W>0,∀(s:PaperSurface)(l:Ultrafilter ℕ),(l:Filter ℕ)≤atTop→∀{a:ℕ→ℝ}(p q:ℕ→s.carrier){w n:E3}{A:ℝ},w≠0→0<A→
    (∀i,0<a i)→Tendsto a (l:Filter ℕ) (𝓝 0)→
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-o i) n
    Tendsto o (l:Filter ℕ) (𝓝 w)→Tendsto c (l:Filter ℕ) atTop→
    (∀M>0,∀e>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→(h i u+(A-e)/c i)*κ i u≤A)→
    (∀ᶠ i in (l:Filter ℕ),dist (X i (q i)) (o i)*c i≤T)→
    (∀M>0,∀ᶠ i in (l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i))→
    ∃x∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (l:Filter ℕ),inner ℝ x n≤ -A ∧ ‖x‖≤W ∧
       ∀v:ℕ→ℝ,Tendsto (fun i=>v i*c i) (l:Filter ℕ) atTop→∃r:ℕ→s.carrier,
        Tendsto (fun i=>Z i (r i)) (l:Filter ℕ) (𝓝 x) ∧ Tendsto (fun i=>(c i)⁻¹*κ i (r i)) (l:Filter ℕ) atTop ∧
        ∀ᶠ i in (l:Filter ℕ),HasShortPhysicalPath (X i) (p i) (r i) (v i) := by
  obtain ⟨W,wp,force⟩:=an_intrinsically_escaping_original_sheet_in_a_bounded_spatial_window_forces_each_prescribed_curvature_threshold_in_the_same_fixed_ball_with_a_finite_true_path_budget_determined_before_the_material_sequence tp
  refine ⟨W,wp,?_⟩
  intro s l finer a p q w n A nz Ap ap az X κ c o Z h pw grow law nearby escape
  have sample(k:ℕ):∃M>0,∀ᶠ i in (l:Filter ℕ),∃u:s.carrier,Z i u∈closedBall 0 W ∧ HasShortPhysicalPath (X i) (p i) u (M/c i) ∧ (k:ℝ)<(c i)⁻¹*κ i u:=by
    obtain ⟨M,mp,all⟩:=force ((k:ℝ)+1) (by positivity)
    refine ⟨M,mp,?_⟩
    filter_upwards [all s l p q nz ap az pw grow nearby escape] with i ⟨u,win,path,hot⟩
    exact ⟨u,mem_closedBall_zero_iff.mpr win,path,lt_trans (by linarith only : (k:ℝ)<k+1) hot⟩
  obtain ⟨x,xW,hit,budgets,slow⟩:=in_one_compact_spatial_window_curvature_witnesses_at_each_threshold_with_finite_intrinsic_budgets_select_one_fixed_singularity_reachable_with_every_prescribed_diverging_normalized_path_budget s l finer a c p o (isCompact_closedBall 0 W) grow sample
  refine ⟨x,hit,?_,mem_closedBall_zero_iff.mp xW,slow⟩
  by_contra! above
  let d:=(inner ℝ x n+A)/8
  have dp:0<d:=by dsimp only [d];linarith only [above]
  have high: -A+6*d< inner ℝ x n:=by dsimp only [d];linarith only [above]
  have op:IsOpen {y:E3|-A+6*d< inner ℝ y n}:=isOpen_lt continuous_const (continuous_id.inner continuous_const)
  obtain ⟨r,rp,sub⟩:=Metric.isOpen_iff.mp op x high
  obtain ⟨M,mp,found⟩:=budgets r rp (A/d)
  have no:∀ᶠ i in (l:Filter ℕ),False:=by
    filter_upwards [found,law M mp d dp,grow.eventually_gt_atTop 0] with i ⟨u,near,hot,path⟩ aff ci
    have above:=sub (show Z i u∈ball x r from near)
    change -A+6*d< inner ℝ (c i • (X i u-o i)) n at above
    rw [real_inner_smul_left] at above
    change -A+6*d<c i*h i u at above
    have coeff:d/c i≤h i u+(A-d)/c i:=by
      apply (div_le_iff₀ ci).mpr
      rw [add_mul,div_mul_cancel₀ _ ci.ne',mul_comm (h i u)]
      linarith only [above,dp]
    have limited:=(mul_le_mul_of_nonneg_right coeff (surfaceCurvatureScale_nonnegative (fun z=>a i • s.position z) u)).trans (aff u path)
    have bad:=(div_lt_iff₀ dp).mp hot
    change d/c i*κ i u≤A at limited
    have eq:d/c i*κ i u=((c i)⁻¹*κ i u)*d:=by ring
    exact bad.not_ge (eq ▸ limited)
  exact no.exists.elim (fun _ g=>g)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_and_the_same_lower_singularity_forced_by_intrinsic_escape_at_an_upper_variational_core_is_approached_by_actual_high_material_with_true_paths_within_every_prescribed_diverging_normalized_budget
