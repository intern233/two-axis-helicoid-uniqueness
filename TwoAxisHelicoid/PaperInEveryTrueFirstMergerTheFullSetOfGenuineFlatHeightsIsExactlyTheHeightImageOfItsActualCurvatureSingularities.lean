import TwoAxisHelicoid.PaperEveryGenuineFlatLevelOnTheSameSignedSideAsAnyNonzeroSpatialSingularityOfAnUnmarkedBlowdownContainsATrueCurvatureSingularity
import TwoAxisHelicoid.PaperEveryCentralPlaneOfEveryGenuineFirstMergerContainsExactlyTheOriginAndOneGenuineSingularityAtUnitDistanceApproachedByAllCriticalMaterialBridges
import TwoAxisHelicoid.PaperOneAffineFlatLevelDeterminesEveryNonzeroSingularAndRegularDoubleLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- For the actual first-merger sequence every genuine flat plane contains an
actual singularity. Conversely every singular level is a genuine full plane. -/
theorem FirstMergerRawBlowdown.its_genuine_flat_heights_are_exactly_all_actual_singular_heights
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0):
    {t:ℝ|IsFlatBlowdownPlane D.atlas m t}=(fun w:E3=>inner ℝ w m) '' D.P:=by
  obtain ⟨w,wu,level,pair,_⟩:=on_every_central_plane_of_every_actual_first_merger_the_singular_set_is_exactly_the_origin_and_one_unit_point_approached_by_every_critical_material_bridge D flat
  have ws:w∈D.P:=by
    have hw:w∈D.P∩{v:E3|inner ℝ v m=0}:=by rw [pair];simp
    exact hw.1
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  ext t
  constructor
  · intro face
    exact every_genuine_flat_level_on_the_same_signed_side_as_a_nonzero_spatial_singularity_has_its_own_singularity s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside D.origin flat ws nz face (by
      rw [level]
      rcases le_total 0 t with p|p
      · exact Or.inl ⟨le_rfl,p⟩
      · exact Or.inr ⟨le_rfl,p⟩)
  · rintro ⟨v,vs,rfl⟩
    change IsFlatBlowdownPlane D.atlas m (inner ℝ v m)
    by_cases eq:v=0
    · subst v;simpa only [inner_zero_left] using flat
    exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed flat v vs eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.its_genuine_flat_heights_are_exactly_all_actual_singular_heights
