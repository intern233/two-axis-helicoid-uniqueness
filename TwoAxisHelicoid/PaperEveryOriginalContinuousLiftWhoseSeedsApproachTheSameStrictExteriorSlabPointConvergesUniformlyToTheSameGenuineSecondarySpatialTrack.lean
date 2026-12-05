import TwoAxisHelicoid.PaperEveryExteriorLipschitzPathFromASecondaryInteriorTracePointHasAUniqueSpatialLiftFollowingGenuineAnalyticDiskGermsIndependentlyOfAllOriginalMaterialMarkChoices
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
/-- Arbitrary original continuous lifts with the prescribed projected
trace converge to the canonical spatial lift, even if their moving
initial marks differ and only converge to the same strict interior point. -/
theorem arbitrary_actual_original_lifts_with_initial_marks_converging_to_a_strict_secondary_slab_point_converge_uniformly_to_its_unique_spatial_plaque_track
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
    H lo<H hi →
    ∃R>0,∀γ:I→E3,Continuous γ → (∀u,H (γ u)=H lo ∧ R<dist (P lo) (P (γ u))) →
      ∀C:ℝ,0≤C → (∀u v:I,dist (P (γ u)) (P (γ v))≤C*dist u v) →
      ∀x:E3,P x=P (γ 0) → H x∈Ioo (H lo) (H hi) → ∀f:ℕ→I→s.carrier,
      Tendsto (fun i=>Z i (f i 0)) (D.l:Filter ℕ) (𝓝 x) →
      (∀ᶠ i in (D.l:Filter ℕ),Continuous (f i) ∧ ∀u,P (Z i (f i u))=P (γ u)) →
      ∃F:I→E3,Continuous F ∧ F 0=x ∧ (∀u,P (F u)=P (γ u) ∧ H (F u)∈Ioo (H lo) (H hi)) ∧
        FollowsActualProjectedLimitDiskGerms s p b D.l P F ∧ TendstoUniformly (fun i u=>Z i (f i u)) F (D.l:Filter ℕ) ∧
        ∀ G : I → E3, Continuous G → G 0 = x → (∀u,P (G u)=P (γ u)) → FollowsActualProjectedLimitDiskGerms s p b D.l P G → G = F := by
  intro o b Y Z S H P here lo low hi high ordered
  obtain ⟨R,Rp,make⟩:=all_exterior_paths_of_a_bounded_secondary_slab_lift_from_every_original_interior_seed_to_another_strict_interior_limit_with_unique_exact_material_continuation D nz wh flat normal p tp tz here lo low hi high ordered
  obtain ⟨R',_,times⟩:=every_time_sample_of_any_continuous_original_lift_of_an_exterior_path_from_a_strict_slab_seed_converges_on_the_same_filter_to_a_strict_interior_material_trace_point D nz wh flat normal p tp tz here lo low hi high ordered
  obtain ⟨A,_,bounds⟩:=throughout_the_exterior_of_any_fixed_height_secondary_slab_all_original_material_lifts_have_physical_speed_at_most_four_times_the_projected_speed D nz wh flat normal p tp tz here
  obtain ⟨r,_,disks⟩:=every_strict_interior_material_mark_over_the_exterior_of_a_secondary_slab_is_the_actual_original_center_of_a_genuine_uniformly_projected_analytic_plaque D nz wh flat normal p tp tz here lo low hi high ordered
  let W:=H hi-H lo
  let R₀:=max R (max R' (max (A*W) (8*r)))
  have r1:R≤R₀:=le_max_left _ _
  have r2:R'≤R₀:=(le_max_left _ _).trans (le_max_right _ _)
  have r3:A*W≤R₀:=((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have rL:8*r≤R₀:=((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨R₀,Rp.trans_le r1,?_⟩
  intro γ cγ reg C cp sp x proj inside f start chosen
  let q:=fun i=>f i 0
  have ev:∀ᶠ i in (D.l:Filter ℕ),P (Z i (q i))=P (γ 0):=chosen.mono fun _ h=>h.2 0
  obtain ⟨_,_,_,_,_,_,tracks⟩:=make γ cγ (fun u=>⟨(reg u).1,r1.trans_lt (reg u).2⟩) x proj inside q start ev
  have law:∀ᶠ i in (D.l:Filter ℕ),Continuous (f i) ∧ f i 0=q i ∧ ∀u,P (Z i (f i u))=P (γ u) ∧ H (Z i (f i u))∈Ioo (H lo) (H hi) ∧ f i u∈OriginalProjectionChartRegion (P ∘ Z i):=by
    filter_upwards [chosen,tracks] with i ⟨cf,pr⟩ ⟨g,cg,seed,_,along,unique⟩
    have eq:f i=g:=unique (f i) cf rfl pr
    exact ⟨cf,rfl,eq.symm ▸ along⟩
  have velocity:∀ᶠ i in (D.l:Filter ℕ),∀u v:I,dist (Z i (f i u)) (Z i (f i v))≤(4*C)*dist u v:=by
    filter_upwards [bounds lo low W (sub_pos.mpr ordered) γ cγ (fun u=>⟨(reg u).1,r3.trans_lt (reg u).2⟩) C sp,law] with i cap ⟨cf,_,along⟩
    apply cap _ cf
    intro u
    have h:=(along u).2.1
    exact ⟨(along u).1,by rw [abs_of_pos (sub_pos.mpr h.1)];exact sub_le_sub_right h.2.le _⟩
  obtain ⟨F,cf,F0,_,cv,uniform⟩:=uniformly_lipschitz_material_tracks_from_a_convergent_seed_have_a_uniform_limit_on_the_same_ultrafilter D.l (fun i u=>Z i (f i u)) 0 (mul_nonneg (by norm_num) cp) start velocity
  have trace(u:I):P (F u)=P (γ u) ∧ H (F u)∈Ioo (H lo) (H hi):=by
    obtain ⟨v,_,pr,band,lim⟩:=times γ cγ (fun u=>⟨(reg u).1,r2.trans_lt (reg u).2⟩) x proj inside q start ev f
      (chosen.mono fun _ h=>⟨h.1,rfl,h.2⟩) u
    rw [tendsto_nhds_unique (cv u) lim]
    exact ⟨pr,band⟩
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  have follows:FollowsActualProjectedLimitDiskGerms s p b D.l P F:=by
    intro u
    obtain ⟨pr,slab⟩:=trace u
    obtain ⟨Q,q0,seed,d,dp,ds,m,mp,chords⟩:=disks (γ u) (reg u).1 (rL.trans_lt (reg u).2) (F u) pr slab (fun i=>f i u) (cv u)
    refine ⟨Q,q0,Q.the_germ_of_a_pointwise_limit_of_true_original_material_lifts_is_contained_in_the_exact_analytic_disk_germ_at_its_own_center bp flat.1 dp ds mp (P ∘ γ) (P.continuous.comp cγ) f F u chords ?_ cv,d,dp,?_⟩
    · filter_upwards [seed,law] with i center ⟨cont,_,along⟩
      exact ⟨center,cont,fun v=>(along v).1⟩
    · intro a ha b hb eq
      have h:=chords a (ball_subset_closedBall ha) b (ball_subset_closedBall hb)
      change P (coordinateToEuclidean (Q.position a))=P (coordinateToEuclidean (Q.position b)) at eq
      rw [eq,dist_self] at h
      by_contra ne
      exact (mul_pos mp (dist_pos.mpr ne)).not_ge h
  refine ⟨F,cf,F0,trace,follows,uniform,?_⟩
  intro G cG seed pr gG
  exact two_paths_following_true_centered_limit_disk_germs_with_locally_injective_projection_agree_if_they_have_the_same_projection_and_one_common_value bp cG cf gG follows
    (fun u=>(pr u).trans (trace u).1.symm) (seed.trans F0.symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrary_actual_original_lifts_with_initial_marks_converging_to_a_strict_secondary_slab_point_converge_uniformly_to_its_unique_spatial_plaque_track
