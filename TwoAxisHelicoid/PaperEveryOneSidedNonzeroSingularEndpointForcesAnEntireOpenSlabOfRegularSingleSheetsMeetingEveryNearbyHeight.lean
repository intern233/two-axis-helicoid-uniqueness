import TwoAxisHelicoid.PaperEachSufficientlyCloseFullFlatHeightForcesANearbyActualSingularityAtMostALinearDistanceAway
import TwoAxisHelicoid.PaperEverySmallBallAboutANonzeroTrueSingularityRealizesAPhysicalOpenIntervalOfExactMaterialHeights

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A one-sided endpoint forces a whole adjoining slab without singularities,
double sheets or horizontal flat levels. Every height near the endpoint has
actual material in an arbitrarily prescribed spatial ball about that endpoint. -/
theorem a_one_sided_singular_endpoint_of_any_original_blowdown_forces_a_nonempty_open_slab_of_regular_single_sheets_with_material_at_every_intermediate_height
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)

    {N:s.carrier→E3}(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {o n:E3}(so:o∈S)(nz:o≠0)(flat:IsFlatBlowdownPlane A n (inner ℝ o n))
    {r:ℝ}(rp:0<r)(terminal:∀w∈S,dist w o<r → inner ℝ w n≤ inner ℝ o n)
    {R:ℝ}(Rp:0<R):
    ∃δ>0,∀t∈Ioo (inner ℝ o n) (inner ℝ o n+δ),
      ¬IsFlatBlowdownPlane A n t ∧ (∀w∈S,inner ℝ w n≠t) ∧
      (∀w:E3,inner ℝ w n=t → ¬HasDoubleNormalSheets s N a l S L w) ∧
      ∃y∈L \ S,dist y o<R ∧ inner ℝ y n=t := by
  obtain ⟨B,b1,capture⟩:=every_nearby_full_flat_level_of_an_arbitrary_original_blowdown_has_a_genuine_singularity_at_a_controlled_distance_from_the_original_one
    s finer sh A blow regular hits outside
  obtain ⟨e,ep,_,support⟩:=the_physical_support_and_every_sufficiently_late_original_surface_fill_a_height_interval_in_any_ball_about_a_nonzero_singularity
    s A.positive sh outside nz (blow o so) n flat.1 Rp
  let b:=inner ℝ o n
  let d:=if b=0 then 1 else |b|
  have dp:0<d:=by dsimp [d];split_ifs with zero;exact zero_lt_one;exact abs_pos.mpr zero
  have bp:0<B:=lt_of_lt_of_le zero_lt_one b1
  let δ:=min e (min d ((min r ‖o‖)/B))
  have δp:0<δ:=lt_min ep (lt_min dp (div_pos (lt_min rp (norm_pos_iff.mpr nz)) bp))
  refine ⟨δ,δp,?_⟩
  intro t ht
  have tp:0<t-b:=sub_pos.mpr ht.1
  have td:t-b<δ:=by have h:t<b+δ:=ht.2;linarith only [h]
  have small:t-b<(min r ‖o‖)/B:=td.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have budget:B*|t-b|< min r ‖o‖:=by
    rw [abs_of_pos tp,mul_comm];exact (lt_div_iff₀ bp).mp small
  have tn:t≠0:=by
    rintro rfl
    have diff:0-b<d:=td.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have bn:b<0:=ht.1
    have eq:d= -b:=by simp [d,bn.ne,abs_of_neg bn]
    rw [eq] at diff
    linarith
  have stop:¬IsFlatBlowdownPlane A n t:=by
    intro fp
    obtain ⟨w,sw,wh,distW⟩:=capture fp o so nz (budget.trans_le (min_le_right _ _))
    have no:=terminal w sw (distW.trans_lt (budget.trans_le (min_le_left _ _)))
    exact ht.1.not_ge (wh ▸ no)
  have none:∀w∈S,inner ℝ w n≠t:=by
    intro w sw wh
    have wn:w≠0:=by rintro rfl;exact tn (wh.symm.trans (inner_zero_left _))
    apply stop
    exact wh ▸ a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s finer sh A blow regular hits outside A.closedL flat w sw wn
  refine ⟨stop,none,?_,?_⟩
  · intro w wh hd
    exact stop (wh ▸ a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet s finer sh A blow regular hits outside nc unit orth flat hd)
  have et:t-b≤e:=td.le.trans (min_le_left _ _)
  obtain ⟨w,wl,ballW,wh⟩:=support (t-b) ⟨by linarith only [tp,ep],et⟩
  change inner ℝ (w-o) n=t-b at wh
  rw [inner_sub_left] at wh
  have eq:inner ℝ w n=t:=by change inner ℝ w n-b=t-b at wh;linarith only [wh]
  exact ⟨w,⟨wl,fun sw=>none _ sw eq⟩,mem_ball.mp ballW,eq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_one_sided_singular_endpoint_of_any_original_blowdown_forces_a_nonempty_open_slab_of_regular_single_sheets_with_material_at_every_intermediate_height
