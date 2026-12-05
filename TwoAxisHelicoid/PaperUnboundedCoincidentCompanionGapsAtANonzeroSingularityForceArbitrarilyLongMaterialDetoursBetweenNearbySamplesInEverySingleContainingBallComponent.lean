import TwoAxisHelicoid.PaperTheActualOriginalEndCompanionDifferenceIsBoundedByThePhysicalSpeedOfEveryMaterialPathAvoidingTheCompactCoreRegardlessOfItsLength
import TwoAxisHelicoid.PaperAllOriginalMaterialPointsSufficientlyNearEveryNonzeroBlowdownSingularityAreJoinedInsideAnyPrescribedSpatialBall
import TwoAxisHelicoid.PaperRawCompactSpatialHeightGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold NNReal
/-- A local weak chord-arc obstruction stated entirely with genuine paths. The two points lie arbitrarily close to the same nonzero singularity inside a single component. Every path confined to the prescribed outer ball has arbitrarily large physical speed budget. -/
def UnboundedLocalMaterialDetoursAt {M:Type*}[TopologicalSpace M](X:ℕ→M→E3)(l:Filter ℕ)(x:E3):Prop:=
  ∀r>0,r<‖x‖ → ∀δ>0,∀D:ℝ,∀ᶠ i in l,∃p q:M,X i p∈ball x δ ∧ X i q∈ball x δ ∧
    JoinedIn ((X i) ⁻¹' ball x r) p q ∧ ∀γ:Path p q,∀k:ℝ≥0,LipschitzWith k (X i ∘ γ) →
      (∀t:unitInterval,X i (γ t)∈ball x r) → D<(k:ℝ)

/-- Arbitrarily large coincident scalar companion gaps on one filter already force unbounded intrinsic detours in every small extrinsic component at the singularity. -/
theorem all_real_coincident_point_companion_gaps_at_a_nonzero_singularity_force_unbounded_material_detours_inside_every_arbitrarily_small_connected_spatial_ball
    (s:PaperSurface){K:Set s.carrier}{Y:s.carrier→Fin 3→ℝ}{n:E3}(un:‖n‖=1)(kc:IsCompact K)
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
    UnboundedLocalMaterialDetoursAt X l x:=by
  intro X Q all r rp rx δ dp D
  obtain ⟨h,hp,connected⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s ap shr nz sing r rp
  obtain ⟨p,b,pp,bq,slope⟩:=all (D+1)
  have away:(0:E3)∉closedBall x r:=by
    intro bad
    have edge:=mem_closedBall.mp bad
    rw [dist_zero_left] at edge
    exact rx.not_ge edge
  have frontier:=raw_compact_region_away_origin_avoids_original_core shr (isCompact_closedBall x r) away kc
  have openD:=ball_mem_nhds x (lt_min hp dp)
  filter_upwards [pp openD,bq openD,connected.filter_mono finer,frontier.filter_mono finer,slope.eventually_const_lt (by linarith:D<D+1)] with i pclose bclose join off big
  refine ⟨p i,b i,ball_subset_ball (min_le_right _ _) pclose,ball_subset_ball (min_le_right _ _) bclose,join _ _ (ball_subset_ball (min_le_left _ _) pclose) (ball_subset_ball (min_le_left _ _) bclose),?_⟩
  intro γ k lip stay
  have small:dist (Q i (b i)) (Q i (p i))≤(k:ℝ):=the_actual_original_companion_chord_is_bounded_by_the_scaled_physical_speed_of_every_material_path_lying_outside_its_compact_core s K Y law (a i) γ lip (fun t=>off _ (ball_subset_closedBall (stay t)))
  rw [dist_comm,dist_eq_norm] at small
  have slopeBound:=real_inner_le_norm (Q i (p i)-Q i (b i)) n
  rw [un,mul_one] at slopeBound
  exact big.trans_le (slopeBound.trans small)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_real_coincident_point_companion_gaps_at_a_nonzero_singularity_force_unbounded_material_detours_inside_every_arbitrarily_small_connected_spatial_ball
