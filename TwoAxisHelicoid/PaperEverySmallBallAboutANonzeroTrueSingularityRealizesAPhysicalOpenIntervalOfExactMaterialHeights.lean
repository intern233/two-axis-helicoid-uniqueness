import TwoAxisHelicoid.PaperEveryNonzeroOriginalCurvatureSingularityHasQuantitativePhysicalMaterialOnBothSidesOfEveryPlane
import TwoAxisHelicoid.PaperAllOriginalMaterialPointsSufficientlyNearEveryNonzeroBlowdownSingularityAreJoinedInsideAnyPrescribedSpatialBall
import TwoAxisHelicoid.PaperCompactConnectedWindowIsolation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology

theorem the_physical_support_and_every_sufficiently_late_original_surface_fill_a_height_interval_in_any_ball_about_a_nonzero_singularity
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    {L:Set E3}(outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {o:E3}(nz:o≠0)(blow:∀V∈𝓝 o,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (n:E3)(un:‖n‖=1){R:ℝ}(Rp:0<R):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let h:=fun v:E3=>inner ℝ (v-o) n
    ∃d>0,(∀ᶠ i in atTop,∀t∈Icc (-d) d,∃p:s.carrier,X i p∈ball o R ∧ h (X i p)=t) ∧
      ∀t∈Icc (-d) d,∃y∈L,y∈ball o R ∧ h y=t := by
  intro X h
  have hc:Continuous h:=(continuous_id.sub continuous_const).inner continuous_const
  obtain ⟨r,rp,join⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball
    s ap sh nz blow (R/2) (half_pos Rp)
  obtain ⟨u,up,upper⟩:=every_true_off_origin_curvature_singularity_has_original_material_at_positive_height_on_any_designated_side s ap sh nz blow n un rp
  obtain ⟨v,vp,lower⟩:=every_true_off_origin_curvature_singularity_has_original_material_at_positive_height_on_any_designated_side s ap sh nz blow (-n) (by rw [norm_neg,un]) rp
  let d:=min u v
  have dp:0<d:=lt_min up vp
  have crosses:∀ᶠ i in atTop,∀t∈Icc (-d) d,∃p:s.carrier,X i p∈ball o (R/2) ∧ h (X i p)=t:=by
    filter_upwards [upper,lower,join] with i ⟨b,hb,ub⟩ ⟨a₀,ha,va⟩ paths
    rw [inner_neg_right] at va
    obtain ⟨g,within⟩:=paths a₀ b ha hb
    have cc:Continuous (fun t=>h (X i (g t))):=hc.comp
      (((continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)).comp g.continuous)
    intro t ht
    have low:h (X i (g 0))≤t:=by rw [g.source];change -inner ℝ (X i a₀-o) n≥v at va;change inner ℝ (X i a₀-o) n≤t;linarith only [ht.1,min_le_right u v,va]
    have high:t≤h (X i (g 1)):=by rw [g.target];exact ht.2.trans ((min_le_left _ _).trans ub)
    obtain ⟨w,hit⟩:=intermediate_value_univ (f:=fun t=>h (X i (g t))) 0 1 cc ⟨low,high⟩
    exact ⟨g w,within w,hit⟩
  refine ⟨d,dp,crosses.mono (fun i ev t ht=>?_ ),?_⟩
  · obtain ⟨p,inside,level⟩:=ev t ht
    exact ⟨p,ball_subset_ball (half_le_self Rp.le) inside,level⟩
  intro t ht
  let K:=closedBall o (R/2)∩{v:E3|h v=t}
  have ck:IsCompact K:=(isCompact_closedBall _ _).inter_right (isClosed_eq hc continuous_const)
  by_contra! no
  have dis:Disjoint K L:=disjoint_left.mpr (fun y hy yl=>no y yl
    (mem_ball.mpr ((mem_closedBall.mp hy.1).trans_lt (half_lt_self Rp))) hy.2)
  have elim:=eventual_compact_avoidance_of_local_exclusion ck dis X outside
  obtain ⟨i,all,hit⟩:=(elim.and crosses).exists
  obtain ⟨q,qr,qt⟩:=hit t ht
  exact all q ⟨ball_subset_closedBall qr,qt⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_physical_support_and_every_sufficiently_late_original_surface_fill_a_height_interval_in_any_ball_about_a_nonzero_singularity
