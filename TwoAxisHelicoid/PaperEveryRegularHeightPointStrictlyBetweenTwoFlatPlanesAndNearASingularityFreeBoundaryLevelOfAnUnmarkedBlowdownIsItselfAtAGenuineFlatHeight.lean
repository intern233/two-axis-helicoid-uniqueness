import TwoAxisHelicoid.PaperOneGenuineParallelFlatLevelOnEachSideOfARegularMaterialBlowdownLeafTrapsItsEntireHeightBetweenThoseLevels
import TwoAxisHelicoid.PaperBothBoundaryPlanesOfEveryBoundedNonflatLeafOfAnArbitraryOriginalBlowdownContainGenuineCurvatureSingularities
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- In the height orientation chosen by the two-face theorem, every material
point between two genuine flat planes and near either singularity-free face
is itself at a genuine flat height. -/
theorem an_unmarked_raw_atlas_has_only_genuine_flat_material_heights_just_inside_either_uniformly_singularity_free_face
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    ∃n:E3,IsFlatBlowdownPlane A n 0 ∧ ∀u v t δ:ℝ,IsFlatBlowdownPlane A n u→IsFlatBlowdownPlane A n v→
      (t=u ∨ t=v)→(∀w∈S,δ≤|inner ℝ w n-t|)→∀x∈L,inner ℝ x n∈Ioo u v→|inner ℝ x n-t|<δ→IsFlatBlowdownPlane A n (inner ℝ x n):=by
  obtain ⟨n,cent,faces⟩:=both_boundary_planes_of_every_bounded_height_nonflat_leaf_of_an_arbitrary_unmarked_original_blowdown_contain_genuine_curvature_singularities s fine sh A blow reg hits off
  refine ⟨n,cent,?_⟩
  intro u v t δ low high face free x xl between near
  have xr:x∈L\S:=⟨xl,fun xs=>near.not_ge (free x xs)⟩
  have trapped:=A.two_complete_flat_levels_separate_an_entire_intervening_regular_leaf xr between (fun c endpoint w wr h=>by
    have flat:IsFlatBlowdownPlane A n c:=endpoint.elim (fun e=>e ▸ low) (fun e=>e ▸ high)
    exact (every_genuine_flat_level_of_any_unmarked_original_blowdown_is_the_closure_of_one_regular_punctured_plane s fine sh A blow reg hits off flat wr h).1)
  by_contra gap
  have bound:∃H:ℝ,∀z∈A.leaf x,|inner ℝ z n|≤H:=by
    refine ⟨|u|+|v|,fun z hz=>abs_le.mpr ?_⟩
    obtain ⟨lo,hi⟩:=trapped z hz
    constructor <;> linarith [abs_nonneg u,abs_nonneg v,le_abs_self v,neg_abs_le u]
  obtain ⟨b,bs,c,cs,_,_,str,no⟩:=faces x xr gap bound
  obtain ⟨below,above⟩:=str x (A.mem_leaf_self x)
  rcases face with f|f
  · subst t
    have ub:u ≤ inner ℝ b n:=by
      by_contra! bad
      exact no u ⟨bad,between.1.trans above⟩ low
    have bad:=free b bs
    rw [abs_of_nonneg (sub_nonneg.mpr ub)] at bad
    rw [abs_of_pos (sub_pos.mpr between.1)] at near
    linarith
  · subst t
    have cv:inner ℝ c n≤v:=by
      by_contra! big
      exact no v ⟨below.trans between.2,big⟩ high
    have bad:=free c cs
    rw [abs_of_nonpos (sub_nonpos.mpr cv)] at bad
    rw [abs_of_neg (sub_neg.mpr between.2)] at near
    linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_unmarked_raw_atlas_has_only_genuine_flat_material_heights_just_inside_either_uniformly_singularity_free_face
