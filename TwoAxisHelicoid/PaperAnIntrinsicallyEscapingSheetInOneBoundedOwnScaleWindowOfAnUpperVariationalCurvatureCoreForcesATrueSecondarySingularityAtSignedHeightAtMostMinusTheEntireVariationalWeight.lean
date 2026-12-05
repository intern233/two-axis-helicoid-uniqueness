import TwoAxisHelicoid.PaperAnIntrinsicallyEscapingSheetAtBoundedSpatialDistanceFromACurvatureCoreForcesASecondarySingularityInsideAnyClosedRegionWhoseComplementHasUniformCurvatureInAllTrueFinitePathWindows
set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Fixed-window intrinsic escape at an upper variational core forces
an actual curvature singularity below the full variational barrier
in the exact core normalization. The outer spatial radius is fixed
before the variational weight or any curvature bound is given. -/
theorem an_intrinsically_escaping_sheet_in_one_bounded_window_at_an_upper_variational_core_forces_a_genuine_secondary_singularity_at_signed_height_at_most_minus_the_full_variational_weight {T:ℝ}(tp:0<T):
    ∃W>0,∀(s:PaperSurface)(l:Ultrafilter ℕ){a:ℕ→ℝ}(p q:ℕ→s.carrier){w n:E3}{A:ℝ},w≠0→0<A→
    (∀i,0<a i)→Tendsto a (l:Filter ℕ) (𝓝 0)→
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-o i) n
    Tendsto o (l:Filter ℕ) (𝓝 w)→Tendsto c (l:Filter ℕ) atTop→
    (∀M>0,∀e>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→
      (h i u+(A-e)/c i)*κ i u≤A)→
    (∀ᶠ i in (l:Filter ℕ),‖Z i (q i)‖≤T)→
    (∀M>0,∀ᶠ i in (l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i))→
    ∃x∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (l:Filter ℕ),
      inner ℝ x n≤ -A ∧ ‖x‖≤W := by
  obtain ⟨W,wp,force⟩:=an_intrinsically_escaping_original_sheet_at_bounded_spatial_distance_from_a_remote_curvature_core_forces_a_genuine_secondary_singularity_in_any_closed_region_whose_complement_is_controlled_in_all_fixed_intrinsic_windows tp
  refine ⟨W,wp,?_⟩
  intro s l a p q w n A nz Ap ap az X κ c o Z h pw grow law window escape
  let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (l:Filter ℕ)
  let H:=fun z:E3=>inner ℝ z n
  have cont:Continuous H:=continuous_id.inner continuous_const
  have distWindow:∀ᶠ i in (l:Filter ℕ),dist (X i (q i)) (o i)*c i≤T:=by
    filter_upwards [window,grow.eventually_gt_atTop 0] with i low ci
    change ‖c i • (X i (q i)-o i)‖≤T at low
    rwa [norm_smul,Real.norm_of_nonneg ci.le,←dist_eq_norm,mul_comm] at low
  let K:=closedBall (0:E3) W ∩ S
  have compact:IsCompact K:=(isCompact_closedBall 0 W).inter_right (the_actual_secondary_curvature_concentration_set_is_closed _ _ _ _ _)
  have approx(e:ℝ)(ep:0<e):∃x∈K,H x≤ -A+e:=by
    let E:={z:E3|H z≤ -A+e}
    have ec:IsClosed E:=isClosed_le cont continuous_const
    have cap:∃U>0,∀M>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→Z i u∉E→(c i)⁻¹*κ i u≤U:=by
      refine ⟨A/(e/2),div_pos Ap (half_pos ep),?_⟩
      intro M mp
      filter_upwards [law M mp (e/2) (half_pos ep),grow.eventually_gt_atTop 0] with i affine ci u path outside
      change ¬inner ℝ (c i • (X i u-o i)) n≤ -A+e at outside
      rw [real_inner_smul_left,not_le] at outside
      change -A+e<c i*h i u at outside
      have hlow:e/2/c i≤h i u+(A-e/2)/c i:=by
        apply (div_le_iff₀ ci).mpr
        rw [add_mul,div_mul_cancel₀ _ ci.ne',mul_comm (h i u)]
        linarith only [outside]
      have bound:=(mul_le_mul_of_nonneg_right hlow (surfaceCurvatureScale_nonnegative (fun z=>a i • s.position z) u)).trans (affine u path)
      apply (le_div_iff₀ (half_pos ep)).mpr
      convert bound using 1;ring
    obtain ⟨x,xs,inE,small⟩:=force s l p q nz ap az pw grow distWindow E ec cap escape
    exact ⟨x,⟨mem_closedBall_zero_iff.mpr small,xs⟩,inE⟩
  obtain ⟨v,inside,_⟩:=approx 1 zero_lt_one
  obtain ⟨x,xk,minimal⟩:=compact.exists_isMinOn ⟨v,inside⟩ cont.continuousOn
  refine ⟨x,xk.2,?_,mem_closedBall_zero_iff.mp xk.1⟩
  change H x≤ -A
  by_contra! strict
  obtain ⟨y,yk,less⟩:=approx ((H x+A)/2) (by linarith only [strict])
  have best:H x≤H y:=minimal yk
  linarith only [best,less,strict]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_intrinsically_escaping_sheet_in_one_bounded_window_at_an_upper_variational_core_forces_a_genuine_secondary_singularity_at_signed_height_at_most_minus_the_full_variational_weight
