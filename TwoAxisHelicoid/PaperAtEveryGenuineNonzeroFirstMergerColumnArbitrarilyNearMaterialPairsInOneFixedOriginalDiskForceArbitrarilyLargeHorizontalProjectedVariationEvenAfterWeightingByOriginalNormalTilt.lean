import TwoAxisHelicoid.PaperEveryActualOriginalPuncturedTorusAdmitsAnEndConjugateWhoseExactVerticalFluxAcrossAnyRegularMaterialConnectorIsBoundedByAnyPrimitiveOfItsTiltWeightedHorizontalSpeed
import TwoAxisHelicoid.PaperOnTheCentralPlaneOfEveryGenuineFirstMergerEveryPairOfPrescribedSpatialPointsRealizesTheEntireRealLineOfTrueOriginalCompanionHeightDifferences
import TwoAxisHelicoid.PaperAllOriginalMaterialPointsSufficientlyNearEveryNonzeroBlowdownSingularityAreJoinedInsideAnyPrescribedSpatialBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Complex Matrix
open scoped Topology RealInnerProductSpace ContDiff Matrix
/-- The actual spatial detours forced at a first-merger column cannot be explained by vertical motion: even the horizontal motion, weighted by the horizontal projection of the true unit normal, has arbitrarily large variation on any regular connector of these marked points. Both points lie in one original disk in an arbitrarily small ambient ball and approach one and the same physical point. -/
theorem FirstMergerRawBlowdown.at_every_nonzero_central_singularity_pairs_in_an_arbitrarily_small_common_original_disk_force_unbounded_true_normal_tilt_weighted_horizontal_variation_on_all_regular_connectors
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){n w:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(ws:w∈D.P)(nz:w≠0)(floor:inner ℝ w n=0):
    let P:=concentrationPlaneProjection flat.1
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∃N:E3→E3,IsGeometricUnitNormalField s.image N ∧
      ∀r>0,r<‖w‖→∀δ>0,∀B:ℝ,∀ᶠ i in (D.l:Filter ℕ),∃p q:s.carrier,
        X i p∈ball w δ ∧ X i q∈ball w δ ∧ JoinedIn ((X i) ⁻¹' ball w r) p q ∧
        Nonempty (connectedComponentIn ((X i) ⁻¹' ball w r) p≃ₜcomplexUnitDisk) ∧
        ∀(f:ℝ→s.carrier)(g:ℝ→ℝ),f 0=p→f 1=q→
          (∀t∈Icc (0:ℝ) 1,X i (f t)∈ball w r ∧ DifferentiableAt ℝ (s.position ∘ f) t ∧ DifferentiableAt ℝ g t ∧
            ‖P (N (coordinateToEuclidean (s.position (f t))))‖*‖deriv (P ∘ (X i ∘ f)) t‖≤deriv g t)→B<g 1-g 0:=by
  classical
  intro P X
  obtain ⟨K,Y,R,kc,rc,ru,ro,data,all⟩:=on_every_central_plane_of_every_actual_first_merger_all_original_companion_height_differences_are_realized_at_every_prescribed_pair_of_spatial_points D flat
  obtain ⟨N,normal,val⟩:=the_actual_ambient_geometric_normal_can_be_chosen_to_agree_with_the_specified_raw_material_normal s (coordinateToEuclidean ∘ R) rc ru ro
  have law(p:ℂ→s.carrier)(u:ℂ)(off:p u∉K)(dx:DifferentiableAt ℝ (s.position ∘ p) u):DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
      fderiv ℝ (Y ∘ p) u v= -(surfaceCartesianEquiv (N (coordinateToEuclidean (s.position (p u)))) ⨯₃ fderiv ℝ (s.position ∘ p) u v):=by
    obtain ⟨dy,d⟩:=data p u off dx
    refine ⟨dy,?_⟩;intro v;rw [val];exact (d v).1
  refine ⟨N,normal,?_⟩
  intro r rp away δ δp B
  obtain ⟨h,hp,joined⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s D.marks.positive D.marks.shrinks nz (D.singular w ws) r rp
  obtain ⟨q,p,cq,cp,flux⟩:=all w floor w floor (B+1)
  have zaway:(0:E3)∉closedBall w r:=by intro z;exact away.not_ge (by simpa only [mem_closedBall,dist_zero_left] using z)
  have remove:=raw_compact_region_away_origin_avoids_original_core D.marks.shrinks (isCompact_closedBall w r) zaway kc
  have nb:=ball_mem_nhds w (lt_min hp (lt_min δp rp))
  obtain disks:=actual_off_origin_ball_eventually_has_disk_components s a D.marks.positive D.marks.shrinks w r away
  filter_upwards [cq nb,cp nb,joined.filter_mono D.finer,D.finer remove,D.finer disks,flux.eventually_const_lt (by linarith:B<B+1)] with i qc pc reach off disk big
  have hn: min h (min δ r)≤h:=min_le_left _ _
  have dn: min h (min δ r)≤δ:=(min_le_right _ _).trans (min_le_left _ _)
  have rn: min h (min δ r)≤r:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨p i,q i,ball_subset_ball dn pc,ball_subset_ball dn qc,reach _ _ (ball_subset_ball hn pc) (ball_subset_ball hn qc),disk _ (ball_subset_ball rn pc),?_⟩
  intro f g f0 f1 hyp
  let F:=fun t=>inner ℝ n (a i • coordinateToEuclidean (Y (f t)))
  have bound:|F 1-F 0|≤g 1-g 0:=by
    apply a_differentiable_real_primitive_whose_derivative_dominates_the_absolute_scalar_slope_bounds_the_whole_endpoint_difference (by norm_num)
    intro t ht
    obtain ⟨fit,dx,dg,sp⟩:=hyp t ht
    obtain ⟨df,est⟩:=the_vertical_component_of_the_actual_original_end_conjugate_is_differentiable_along_every_regular_material_path_and_its_slope_is_controlled_by_horizontal_speed_times_true_normal_tilt s law flat.1 (a i) f (off _ (ball_subset_closedBall fit)) dx
    exact ⟨df,dg,est.trans sp⟩
  have id:F 1-F 0=inner ℝ (a i • coordinateToEuclidean (Y (q i))-a i • coordinateToEuclidean (Y (p i))) n:=by dsimp [F];rw [f1,f0,real_inner_comm n,inner_sub_right]
  have limb : B < F 1 - F 0 := by rw [id]; exact big
  exact (limb.trans_le (le_abs_self _)).trans_le bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.at_every_nonzero_central_singularity_pairs_in_an_arbitrarily_small_common_original_disk_force_unbounded_true_normal_tilt_weighted_horizontal_variation_on_all_regular_connectors

