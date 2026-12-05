import TwoAxisHelicoid.PaperUnboundedCoincidentCompanionGapsAtANonzeroSingularityForceArbitrarilyLongMaterialDetoursBetweenNearbySamplesInEverySingleContainingBallComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold NNReal
/-- The values on one genuine continuous material path contain the entire prescribed length interval, up to one common scalar translation. The full path stays inside the same preassigned physical ball. -/
theorem every_prescribed_interval_of_relative_actual_companion_heights_is_realized_exactly_on_one_flow_of_material_points_in_any_small_ball_around_the_same_nonzero_singularity
    (s:PaperSurface){K:Set s.carrier}{Y:s.carrier→Fin 3→ℝ}{n:E3}(kc:IsCompact K)
    (law:∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖≤‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0)){l:Filter ℕ}(finer:l≤atTop){x:E3}(nz:x≠0)
    (sing:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun w=>a i • s.position w) p):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let Q:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Y p)
    (∀t:ℝ,∃p b:ℕ→s.carrier,Tendsto (fun i=>X i (p i)) l (𝓝 x) ∧ Tendsto (fun i=>X i (b i)) l (𝓝 x) ∧
      Tendsto (fun i=>inner ℝ (Q i (p i)-Q i (b i)) n) l (𝓝 t)) →
    ∀r>0,r<‖x‖ → ∀T:ℝ,∀ᶠ i in l,∃u v:s.carrier,∃γ:Path u v,
      (∀t:unitInterval,X i (γ t)∈ball x r) ∧ ∀y∈Icc (0:ℝ) T,∃t:unitInterval,
        inner ℝ (Q i (γ t)-Q i u) n=y:=by
  intro X Q all r rp rx T
  obtain ⟨h,hp,conn⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s ap shr nz sing r rp
  obtain ⟨v,u,vp,up,val⟩:=all (T+1)
  have away:(0:E3)∉closedBall x r:=by
    intro bad
    have edge:=mem_closedBall.mp bad
    rw [dist_zero_left] at edge
    exact rx.not_ge edge
  have frontier:=raw_compact_region_away_origin_avoids_original_core shr (isCompact_closedBall x r) away kc
  filter_upwards [vp (ball_mem_nhds x hp),up (ball_mem_nhds x hp),conn.filter_mono finer,frontier.filter_mono finer,val.eventually_const_lt (by linarith:T<T+1)] with i vc uc join off high
  obtain ⟨γ,stay⟩:=join (u i) (v i) uc vc
  let f:=fun t:unitInterval=>inner ℝ (Q i (γ t)-Q i (u i)) n
  have cs:Continuous (Q i ∘ γ):=by
    apply continuous_iff_continuousAt.mpr
    intro t
    have point:γ t∉K:=off _ (ball_subset_closedBall (stay t))
    have near:=original_end_conjugate_centered_chords s K Y law point (by norm_num:1<(2:ℝ)) (a i)
    have cx:Continuous (X i):= (continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    have close:= (cx.comp γ.continuous).continuousAt.tendsto (ball_mem_nhds (X i (γ t)) (half_pos ep))
    filter_upwards [γ.continuous.continuousAt.tendsto.eventually near,close] with z big small
    change dist (Q i (γ z)) (Q i (γ t))≤2*dist (X i (γ z)) (X i (γ t)) at big
    change dist (X i (γ z)) (X i (γ t))<ε/2 at small
    change dist (Q i (γ z)) (Q i (γ t))<ε
    linarith only [big,small]
  have cf:Continuous f:=(cs.sub continuous_const).inner continuous_const
  refine ⟨u i,v i,γ,stay,?_⟩
  intro y hy
  have start:f 0=0:=by simp [f]
  have finish:T<f 1:=by simpa [f] using high
  have interval:y∈Icc (f 0) (f 1):=⟨start ▸ hy.1,hy.2.trans finish.le⟩
  obtain ⟨z,_,eq⟩:=isPreconnected_univ.intermediate_value (mem_univ (0:unitInterval)) (mem_univ (1:unitInterval)) cf.continuousOn interval
  exact ⟨z,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_prescribed_interval_of_relative_actual_companion_heights_is_realized_exactly_on_one_flow_of_material_points_in_any_small_ball_around_the_same_nonzero_singularity
