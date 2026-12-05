import TwoAxisHelicoid.PaperEveryMaterialLeafOnTheFarSideOfAnyEntirelyRegularPositiveFlatPlaneOfAnUnmarkedBlowdownIsItselfAnEntirelyRegularParallelPlane
import TwoAxisHelicoid.PaperOneGenuineNonzeroSingularityForcesSingularitiesOnEveryActualFlatPlaneOnItsSideOfTheOriginalCentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- One regular positive full plane forces flatness throughout the *whole*
nonnegative halfspace, whether a point lies before, at, or past the plane.
On the central level the origin is the only possible singularity. -/
theorem a_single_regular_positive_flat_plane_forces_every_nonnegative_material_height_to_be_genuinely_flat_and_all_noncore_singularities_strictly_negative
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (core:s.carrier){m:E3}{c:ℝ}(cp:0<c)(face:IsFlatBlowdownPlane A m c)
    (plane:∀v:E3,inner ℝ v m=c→v∉S):
    (∀v∈S,v≠0→inner ℝ v m<0) ∧
    (∀x∈L,0≤ inner ℝ x m→IsFlatBlowdownPlane A m (inner ℝ x m)) ∧
    ∀x∈L,0< inner ℝ x m→A.leaf x={v:E3|inner ℝ v m=inner ℝ x m}:=by
  obtain ⟨n,f0,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s fine sh A blow reg hits off
  have central:IsFlatBlowdownPlane A m 0:=by
    rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh fine A blow reg hits off face f0 with eq|eq
    · rw [eq];exact f0
    · rw [eq];simpa only [neg_zero] using flat_plane_neg_normal A f0
  have neg(v:E3)(vs:v∈S)(nz:v≠0):inner ℝ v m<0:=by
    by_contra! h
    obtain ⟨y,ys,level⟩:=one_nonzero_original_singularity_forces_a_true_singularity_on_every_genuine_flat_height_on_its_same_closed_side s fine sh A blow reg hits off central vs nz (mul_nonneg h cp.le) face
    exact plane y level ys
  have below(v:E3)(vs:v∈S):inner ℝ v m≤0:=by
    by_cases e:v=0
    · simp [e]
    exact (neg v vs e).le
  have results(x:E3)(xl:x∈L)(xp:0≤ inner ℝ x m):IsFlatBlowdownPlane A m (inner ℝ x m):=by
    rcases eq_or_lt_of_le xp with zero|pos
    · rw [←zero];exact central
    rcases lt_or_ge (inner ℝ x m) c with before|after
    · apply any_chosen_genuine_normal_has_flat_material_heights_inside_either_singularity_free_face s fine sh A blow reg hits off face 0 c c c central face (Or.inr rfl) _ x xl ⟨pos,before⟩
      · rw [abs_of_neg (sub_neg.mpr before)];linarith
      · intro v vs
        rw [abs_of_nonpos (by linarith only [below v vs,cp])]
        linarith only [below v vs]
    · exact ((the_whole_far_halfspace_of_any_full_regular_positive_flat_plane_of_an_unmarked_blowdown_has_only_entire_regular_parallel_leaves s fine sh A blow reg hits off core cp face plane).2 x xl after).1
  refine ⟨neg,results,?_⟩
  intro x xl xp
  have f:=results x xl xp.le
  have eq:=(every_genuine_flat_level_of_any_unmarked_original_blowdown_is_the_closure_of_one_regular_punctured_plane s fine sh A blow reg hits off f ⟨xl,fun xs=>xp.not_ge (below x xs)⟩ rfl).1
  rw [eq]
  ext v
  exact ⟨fun h=>h.1,fun h=>⟨h,fun vs=>xp.not_ge ((show inner ℝ v m=inner ℝ x m from h) ▸ below v vs)⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_regular_positive_flat_plane_forces_every_nonnegative_material_height_to_be_genuinely_flat_and_all_noncore_singularities_strictly_negative
