import TwoAxisHelicoid.PaperOnEveryUnmarkedOriginalEmbeddedMinimalPuncturedTorusTheGenuineFirstMergerAlternativeIsImpossibleAndEveryFixedCoreCapturesAFixedFractionOfEveryLargeMaterialBall
import TwoAxisHelicoid.PaperInAnyUnmarkedBlowdownASingleRegularPositiveFlatFaceForcesEveryBoundedCoreComponentBelowEveryPositiveHeight
import TwoAxisHelicoid.PaperUniformCoreConnectivityPlacesAllBoundedOriginalMarksInOneFixedBlowdownBallComponent
import TwoAxisHelicoid.PaperEachNoncentralFlatLevelOfAnArbitraryOriginalBlowdownContainsAtMostOneGenuineCurvatureSingularity
import TwoAxisHelicoid.PaperOneAffineFlatLevelDeterminesEveryNonzeroSingularAndRegularDoubleLevel

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Every true positive flat plane of an ordinary blowdown of an arbitrary
unmarked original surface meets the actual curvature singular set. -/
theorem each_positive_flat_plane_of_every_genuine_unmarked_original_blowdown_contains_an_actual_singularity
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (core : s.carrier) {m : E3} {c : ℝ} (cp : 0<c) (face : IsFlatBlowdownPlane A m c) :
    ∃ y ∈ S, inner ℝ y m=c := by
  by_contra missing
  have regularFace (v:E3) (level:inner ℝ v m=c) : v∉S := fun vs => missing ⟨v,vs,level⟩
  have access := (on_every_unmarked_original_embedded_minimal_punctured_torus_all_first_mergers_are_impossible_and_every_fixed_core_captures_a_uniform_fraction_of_every_large_material_ball s core).2.1
  obtain ⟨x,xr,level⟩ := face.2.2.1
  let K := ‖x‖+1
  have positive : 0<K := by dsimp [K]; positivity
  obtain ⟨T,_,near⟩ := uniform_physical_core_connectivity_joins_all_bounded_marks_in_one_fixed_rescaled_ball s core access A.positive (sh.mono_left fine) K positive
  have barrier := a_single_positive_regular_flat_face_pins_each_actual_bounded_core_component_below_every_positive_height_in_an_arbitrary_unmarked_blowdown s fine sh A blow reg hits off core cp face regularFace T (c/2) (half_pos cp)
  have openHt : IsOpen {y:E3 | c/2 < inner ℝ y m} := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have nx : ball (0:E3) K ∩ {y:E3 | c/2 < inner ℝ y m} ∈ 𝓝 x :=
    inter_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by dsimp [K]; linarith))) (openHt.mem_nhds (show x ∈ {y:E3 | c/2 < inner ℝ y m} by change c/2 < inner ℝ x m; rw [level]; exact half_lt_self cp))
  obtain ⟨i,hit,cap,low⟩ := ((hits x xr.1 _ nx).filter_mono fine |>.and (near.and barrier)).exists
  obtain ⟨q,hq⟩ := hit
  exact (hq.2.not_gt (low q (cap q (mem_ball_zero_iff.mp hq.1))))

/-- In the given central normal the set of all genuine flat heights equals the
image of the singular set. Each nonzero height in that image has exactly one
material singularity. -/
theorem in_every_unmarked_original_blowdown_every_flat_height_is_a_singular_height_and_each_nonzero_flat_plane_has_exactly_one_curvature_singularity
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (core:s.carrier) (closed : IsClosed L) (zero : (0:E3) ∈ S) {m:E3} (central : IsFlatBlowdownPlane A m 0) :
    {t:ℝ | IsFlatBlowdownPlane A m t} = (fun z:E3 => inner ℝ z m) '' S ∧
      ∀ c:ℝ, c≠0 → IsFlatBlowdownPlane A m c → ∃! y:E3, y∈S ∧ inner ℝ y m=c := by
  have existsPt (c:ℝ) (face:IsFlatBlowdownPlane A m c) : ∃y∈S, inner ℝ y m=c := by
    rcases lt_trichotomy 0 c with pos|eq|neg
    · exact each_positive_flat_plane_of_every_genuine_unmarked_original_blowdown_contains_an_actual_singularity s fine sh A blow reg hits off core pos face
    · exact ⟨0,zero,(inner_zero_left _).trans eq⟩
    · obtain ⟨y,ys,lev⟩ := each_positive_flat_plane_of_every_genuine_unmarked_original_blowdown_contains_an_actual_singularity s fine sh A blow reg hits off core (neg_pos.mpr neg) (flat_plane_neg_normal A face)
      exact ⟨y,ys,by simpa only [inner_neg_right,neg_inj] using lev⟩
  constructor
  · ext c
    constructor
    · exact existsPt _
    · rintro ⟨v,vs,rfl⟩
      change IsFlatBlowdownPlane A m (inner ℝ v m)
      by_cases eq:v=0
      · subst v; simpa only [inner_zero_left] using central
      exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s fine sh A blow reg hits off closed central v vs eq
  intro c nz face
  obtain ⟨y,ys,yh⟩ := existsPt c face
  refine ⟨y,⟨ys,yh⟩,?_⟩
  rintro z ⟨zs,zh⟩
  by_contra different
  have seg := distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them s fine sh A blow reg hits off face zs ys zh yh different
  obtain ⟨a,b,_,_,ab,v⟩ := seg
  have coord := congrArg (fun x:E3 => inner ℝ x m) v
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,zh,yh,←add_mul,ab,one_mul,inner_zero_left] at coord
  exact nz coord

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_positive_flat_plane_of_every_genuine_unmarked_original_blowdown_contains_an_actual_singularity
#print axioms TwoAxisHelicoid.Paper.in_every_unmarked_original_blowdown_every_flat_height_is_a_singular_height_and_each_nonzero_flat_plane_has_exactly_one_curvature_singularity
