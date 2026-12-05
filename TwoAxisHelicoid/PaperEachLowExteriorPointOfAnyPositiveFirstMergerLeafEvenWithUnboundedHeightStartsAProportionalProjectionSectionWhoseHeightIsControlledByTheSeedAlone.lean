import TwoAxisHelicoid.PaperAllTruePrimaryLeafIntersectionsWithAnyVerticalFiberInACompactFarHeightWindowOfNonflatLevelsAreUniformlyFiniteWithoutBoundingTheHeightsOfAnyIndividualLeaf
import TwoAxisHelicoid.PaperEveryLeafInABoundedParallelSlabOfAnArbitraryBlowdownHasAUniformExteriorProjectionSectionAtEachDistantPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Relative physical sections on unbounded positive leaves. Only the
starting height is required to be small compared with spatial radius. -/
theorem on_every_actual_positive_first_merger_leaf_a_low_exterior_seed_has_a_proportional_horizontal_projection_section_with_height_at_most_eight_times_its_starting_height
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0):
    ∃B>0,∃ρ>0,∃δ>0,∀y∈D.L\D.P,B<‖y‖ → ∀(P:E3→L[ℝ]ℂ)(T:E3→L[ℝ]ℝ),
      (∀v:E3,T v=inner ℝ v n) → (∀v:E3,‖v‖≤‖P v‖+|T v|) →
      (∀q∈D.atlas.leaf y,0<T q) → T y<δ*‖y‖ →
      ∃f:ball (P y) (ρ*‖y‖)→E3,Continuous f ∧ (∀b:ball (P y) (ρ*‖y‖),(b:ℂ)=P y → f b=y) ∧
        ∀b:ball (P y) (ρ*‖y‖),f b∈D.atlas.leaf y ∧ P (f b)=b ∧ T (f b)≤8*T y := by
  let A:=D.atlas
  obtain ⟨m,_,_,B,η,fm,_,bp,ep,ctl⟩:=every_unmarked_blowdown_has_an_exterior_equatorial_cone_on_which_all_original_material_satisfies_a_scale_invariant_curvature_bound s D.finer D.marks.shrinks A D.singular D.regular D.hits D.outside
  obtain ⟨d,a₁,dp,domain,ap,disks⟩:=proportional_curvature_windows_give_same_leaf_gauss_disks_with_both_uniform_lower_chords_and_center_speed s D.finer A D.singular D.hits D.outside η 48 ep
  have parallel:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a D.marks.shrinks D.finer A D.singular D.regular D.hits D.outside fm flat
  have equiv(v:E3):|inner ℝ v m|=|inner ℝ v n|:=by rcases parallel with rfl|neg;exact rfl;rw [neg,inner_neg_right,abs_neg]
  let r:=d/4
  have rp:0<r:=by dsimp [r];positivity
  refine ⟨B,bp,(a₁/2)*r,by positivity,min η (a₁*d/128),lt_min ep (by positivity),?_⟩
  intro y reg far P T act split pos small
  have yp:0<‖y‖:=bp.trans far
  have yn:y≠0:=norm_pos_iff.mp yp
  have low:T y<(a₁*d/128)*‖y‖:=small.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) yp.le)
  have cone:|inner ℝ y m|<η*‖y‖:=by
    rw [equiv,←act,abs_of_pos (pos _ (A.mem_leaf_self _))]
    exact small.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) yp.le)
  obtain ⟨Q,contained,chord,_⟩:=disks y reg yn (ctl _ far cone).2
  let c:=a₁*‖y‖
  let k:=c/2
  have kp:0<k:=half_pos (mul_pos ap (norm_pos_iff.mpr yn))
  have radius:(a₁/2*r)*‖y‖=k*r:=by dsimp [k,c];ring
  rw [radius]
  let Y:=coordinateToEuclidean ∘ Q.position
  let F:=P ∘ Y
  let H:=T ∘ Y
  have center:Y 0=y:=Q.center
  have f0:F 0=P y:=congrArg P center
  have h0:H 0=T y:=congrArg T center
  have sub:closedBall (0:ℂ) r⊆closedBall 0 d:=closedBall_subset_closedBall (by dsimp [r];linarith)
  have inside:closedBall (0:ℂ) r⊆ball 0 (1/4096):=sub.trans (closedBall_subset_ball domain)
  have cf(z:ℂ)(hz:z∈closedBall 0 r):ContDiffAt ℝ 1 F z:=
    P.contDiff.contDiffAt.comp z (coordinateToEuclidean.contDiff.contDiffAt.comp z (Q.analytic z (inside hz)).contDiffAt)
  have harmonic:HarmonicOnNhd H (ball 0 d):=fun z hz=>
    ((Q.harmonic z (ball_subset_ball domain.le hz)).comp_CLM coordinateToEuclidean).comp_CLM T
  obtain ⟨height,hslope⟩:=positive_harmonic_disk_quarter_height_chords dp harmonic
    (fun z hz=>pos _ (contained z (ball_subset_closedBall hz)))
  have tiny:64*H 0/d≤k:=by
    rw [h0]
    apply (div_le_iff₀ dp).mpr
    dsimp [k,c]
    linarith only [low,show a₁*d/128*‖y‖=(a₁*‖y‖/2)*d/64 by ring]
  have lower(u:ℂ)(hu:u∈closedBall 0 r)(v:ℂ)(hv:v∈closedBall 0 r):k*dist u v≤dist (F u) (F v):=by
    have ch:c*dist u v≤dist (Y u) (Y v):=chord u (sub hu) v (sub hv)
    have parts:dist (Y u) (Y v)≤dist (F u) (F v)+|H u-H v|:=by
      simpa only [dist_eq_norm,map_sub,F,H,comp_apply] using split (Y u-Y v)
    have dh:|H u-H v|≤k*dist u v:=(hslope v hv u hu).trans (mul_le_mul_of_nonneg_right tiny dist_nonneg)
    dsimp [k] at dh ⊢
    nlinarith only [ch,parts,dh]
  obtain ⟨J,cj,jprop,jlower⟩:=planar_chart_inverse_from_lower_chords rp kp
    (fun z hz=>(cf z hz).continuousAt.continuousWithinAt) (fun z hz=>cf z (ball_subset_closedBall hz)) lower
  have res:∃ f:ball (F 0) (k*r)→E3,Continuous f ∧
        (∀ b:ball (F 0) (k*r),(b:ℂ)=F 0 → f b=y) ∧
        ∀ b:ball (F 0) (k*r),f b∈A.leaf y ∧ P (f b)=b ∧ T (f b)≤8*T y := by
    have cy:ContinuousOn Y (ball 0 r):=coordinateToEuclidean.continuous.comp_continuousOn
      (Q.analytic.continuousOn.mono (ball_subset_closedBall.trans inside))
    refine ⟨Y ∘ J,cy.comp_continuous cj (fun b=>(jprop b).1),?_,?_⟩
    · intro b at0
      have eq:F (J b)=F 0 := (jprop b).2.trans at0
      have dl:=lower (J b) (ball_subset_closedBall (jprop b).1) 0 (mem_closedBall_self rp.le)
      rw [eq,dist_self] at dl
      have same:J b=0:=dist_le_zero.mp (nonpos_of_mul_nonpos_right dl kp)
      change Y (J b)=y
      rwa [same]
    · intro b
      have hb:=ball_subset_closedBall (jprop b).1
      refine ⟨contained _ (sub hb),(jprop b).2,?_⟩
      change H (J b)≤8*T y
      rw [←h0]
      exact height (J b) hb
  rwa [f0] at res
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_actual_positive_first_merger_leaf_a_low_exterior_seed_has_a_proportional_horizontal_projection_section_with_height_at_most_eight_times_its_starting_height
