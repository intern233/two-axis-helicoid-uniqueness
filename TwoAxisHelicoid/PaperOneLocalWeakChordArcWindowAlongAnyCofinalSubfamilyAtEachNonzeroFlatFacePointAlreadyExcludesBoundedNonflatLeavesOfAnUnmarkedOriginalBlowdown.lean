import TwoAxisHelicoid.PaperEveryBoundedNonflatLeafOfAnUnmarkedOriginalBlowdownForcesUnboundedIntrinsicDetoursInArbitrarilyTinyConnectedDisksAtANonzeroSingularEndpoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold NNReal
/-- A single spatial window and one finite budget suffice. The endpoints must lie in the same smaller ball component; the return may use a larger fixed ball disjoint from the collapsed core. Only frequently many indices are required. -/
def HasOneLocalBoundedComponentPathWindow {M:Type*}[TopologicalSpace M](X:ℕ→M→E3)(l:Filter ℕ)(x:E3):Prop:=
  ∃r>0,∃R>0,R<‖x‖ ∧ ∃δ>0,∃D:ℝ,∃ᶠ i in l,∀p q:M,X i p∈ball x δ → X i q∈ball x δ →
    JoinedIn ((X i) ⁻¹' ball x r) p q → ∃γ:Path p q,∃k:ℝ≥0,LipschitzWith k (X i ∘ γ) ∧ (k:ℝ)≤D ∧ ∀t:unitInterval,X i (γ t)∈ball x R

/-- For a true singularity, nearby points already belong to one ball component at every spatial scale. A single weak chord-arc window therefore precludes unbounded detours even when its return path is allowed a larger ball. -/
theorem one_frequent_bounded_component_path_window_at_a_genuine_nonzero_singularity_precludes_unbounded_local_material_detours
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0)){l:Filter ℕ}(finer:l≤atTop){x:E3}(nz:x≠0)
    (sing:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun w=>a i • s.position w) p):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    HasOneLocalBoundedComponentPathWindow X l x → ¬UnboundedLocalMaterialDetoursAt X l x:=by
  rintro X ⟨r,rp,R,Rp,rx,δ,dp,D,short⟩ bad
  obtain ⟨h,hp,conn⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s ap shr nz sing r rp
  have long:=bad R Rp rx (min h δ) (lt_min hp dp) D
  obtain ⟨i,bounded,join,p,q,nearP,nearQ,_,all⟩:=(short.and_eventually ((conn.filter_mono finer).and long)).exists
  obtain ⟨γ,k,lip,cost,stay⟩:=bounded p q (ball_subset_ball (min_le_right _ _) nearP) (ball_subset_ball (min_le_right _ _) nearQ)
    (join p q (ball_subset_ball (min_le_left _ _) nearP) (ball_subset_ball (min_le_left _ _) nearQ))
  exact cost.not_gt (all γ k lip stay)

/-- The bounded nonflat leaf alternative is incompatible with even one finite component-path budget near each nonzero singular point on a noncentral flat face of the chosen blowdown. -/
theorem one_frequent_local_window_of_bounded_component_path_lengths_at_each_nonzero_flat_face_singularity_rules_out_all_bounded_nonflat_leaves
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n))
    (windows:∀x∈S,inner ℝ x n≠0 → IsFlatBlowdownPlane A n (inner ℝ x n) →
      HasOneLocalBoundedComponentPathWindow (fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)) (l:Filter ℕ) x):
    ¬∃H:ℝ,∀z∈A.leaf y,|inner ℝ z n|≤H:=by
  intro bound
  obtain ⟨x,xs,height,nz,flat,detours⟩:=every_bounded_nonflat_leaf_of_an_unmarked_original_blowdown_forces_arbitrarily_large_material_detours_in_arbitrarily_small_connected_balls_at_one_nonzero_singular_face_point s finer sh A blow regular hits outside central yr gap bound
  exact one_frequent_bounded_component_path_window_at_a_genuine_nonzero_singularity_precludes_unbounded_local_material_detours s A.positive sh finer nz (blow x xs) (windows x xs height flat) detours
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_frequent_bounded_component_path_window_at_a_genuine_nonzero_singularity_precludes_unbounded_local_material_detours
#print axioms TwoAxisHelicoid.Paper.one_frequent_local_window_of_bounded_component_path_lengths_at_each_nonzero_flat_face_singularity_rules_out_all_bounded_nonflat_leaves
