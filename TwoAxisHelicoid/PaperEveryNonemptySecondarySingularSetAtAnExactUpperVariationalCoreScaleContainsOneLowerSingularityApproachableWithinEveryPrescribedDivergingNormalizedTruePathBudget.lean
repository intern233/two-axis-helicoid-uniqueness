import TwoAxisHelicoid.PaperIntrinsicEscapeAtAnUpperVariationalSpiralCoreForcesOneTrueLowerSingularityAccessibleByOriginalPathsForEveryPrescribedSlowlyShrinkingParentScaleBudget
import TwoAxisHelicoid.PaperInTheExactCurvatureNormalizationOfAnUpperVariationalCoreAnyGenuineSecondarySingularityForcesAnotherAtOrBelowMinusTheFullVariationalWeight
set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Any concentration, including one whose own witnesses are initially
intrinsically remote, forces a fixed lower concentration with arbitrarily
slowly diverging normalized true path access. -/
theorem every_nonempty_genuine_secondary_singular_set_at_an_exact_upper_variational_core_scale_has_one_fixed_lower_singularity_approachable_within_every_prescribed_diverging_normalized_true_path_budget
    (s:PaperSurface)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop){a:ℕ→ℝ}(p:ℕ→s.carrier){w n:E3}{A:ℝ}
    (nz:w≠0)(Ap:0<A)(ap:∀i,0<a i)(az:Tendsto a (l:Filter ℕ) (𝓝 0)):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-o i) n
    let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (l:Filter ℕ)
    Tendsto o (l:Filter ℕ) (𝓝 w)→Tendsto c (l:Filter ℕ) atTop→
    (∀M>0,∀e>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→
      (h i u+(A-e)/c i)*κ i u≤A)→S.Nonempty→∃x∈S,inner ℝ x n≤ -A ∧
      ∀v:ℕ→ℝ,Tendsto (fun i=>v i*c i) (l:Filter ℕ) atTop→∃r:ℕ→s.carrier,
        Tendsto (fun i=>c i • (X i (r i)-o i)) (l:Filter ℕ) (𝓝 x) ∧ Tendsto (fun i=>(c i)⁻¹*κ i (r i)) (l:Filter ℕ) atTop ∧
        ∀ᶠ i in (l:Filter ℕ),HasShortPhysicalPath (X i) (p i) (r i) (v i) := by
  intro X κ c o h S pw grow law
  rintro ⟨z,zs⟩
  obtain ⟨x,xs,low⟩:=any_genuine_secondary_curvature_singularity_in_the_exact_normalization_of_an_upper_variational_core_forces_a_genuine_singularity_at_or_below_minus_its_full_variational_weight s l finer p nz Ap ap az pw grow law ⟨z,zs⟩
  have pos:=(grow.eventually_gt_atTop 0).mono fun i hi=>inv_pos.mpr hi
  obtain ⟨q,atx,hot,_⟩:=every_true_curvature_concentration_of_a_moving_secondary_zoom_is_realized_on_the_same_filter_by_actual_cores_with_growing_original_intrinsic_control s (p 0) finer ap pos xs
  have near:Tendsto (fun i=>c i • (X i (q i)-o i)) (l:Filter ℕ) (𝓝 x):=by simpa only [inv_inv] using atx
  by_cases finite:∃B>0,∀ᶠ i in (l:Filter ℕ),HasShortPhysicalPath (X i) (p i) (q i) (B/c i)
  · obtain ⟨B,_,paths⟩:=finite
    refine ⟨x,xs,low,?_⟩
    intro v slow
    refine ⟨q,near,hot,?_⟩
    filter_upwards [paths,slow.eventually_ge_atTop B,grow.eventually_gt_atTop 0] with i path allow ci
    exact path.mono ((div_le_iff₀ ci).mpr allow)
  · have far(M:ℝ)(mp:0<M):∀ᶠ i in (l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i):=Ultrafilter.eventually_not.mpr (fun ev=>finite ⟨M,mp,ev⟩)
    have size:∀ᶠ i in (l:Filter ℕ),dist (X i (q i)) (o i)*c i≤‖x‖+1:=by
      filter_upwards [near.norm.eventually_lt_const (by linarith:‖x‖<‖x‖+1),grow.eventually_gt_atTop 0] with i inside ci
      rw [norm_smul,Real.norm_of_nonneg ci.le,←dist_eq_norm,mul_comm] at inside
      exact inside.le
    obtain ⟨_,_,use⟩:=one_and_the_same_lower_singularity_forced_by_intrinsic_escape_at_an_upper_variational_core_is_approached_by_actual_high_material_with_true_paths_within_every_prescribed_diverging_normalized_budget (show 0<‖x‖+1 by positivity)
    obtain ⟨y,ys,deep,_,all⟩:=use s l finer p q nz Ap ap az pw grow law size far
    exact ⟨y,ys,deep,all⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonempty_genuine_secondary_singular_set_at_an_exact_upper_variational_core_scale_has_one_fixed_lower_singularity_approachable_within_every_prescribed_diverging_normalized_true_path_budget
