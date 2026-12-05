import TwoAxisHelicoid.PaperOppositeUnitPointsOfTheSameCentralPlaneCanNeverBothBeGenuineCurvatureSingularitiesAtTheDesignatedFirstMergerScaleOfAnyOriginalUnmarkedSurface
import TwoAxisHelicoid.PaperNoGenuineFirstMergerCanHaveASecondCentralSingularityAtAnyDistanceOnTheRayOppositeItsGenuineUnitCircleContact
import TwoAxisHelicoid.PaperEveryActualConnectedBridgeOfAFirstMergerConfinedToTheClosedUnitBallPassesArbitrarilyCloseToAGenuineUnitSingularityOnEachTrueCentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Every central plane contains just two genuine curvature singularities. Its
unique nonzero singularity lies at the merger radius, belongs to both component
traces, and attracts every material bridge at the critical radius. -/
theorem on_every_central_plane_of_every_actual_first_merger_the_singular_set_is_exactly_the_origin_and_one_unit_point_approached_by_every_critical_material_bridge
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0):
    let Y:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∃w:E3,‖w‖=1 ∧ inner ℝ w m=0 ∧ D.P∩{v:E3|inner ℝ v m=0}={0,w} ∧
      w∈D.coreTrace 1 ∧ w∈D.seedTrace 1 ∧
      ∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∀E:Set s.carrier,IsPreconnected E→core∈E→D.marks.point i∈E→
        (∀q∈E,‖Y i q‖≤1)→∃q∈E,dist (Y i q) w<ε := by
  intro Y
  obtain ⟨_,_,w,ws,wl,wu,wc,wd,cap,_⟩:=each_central_plane_of_a_genuine_first_merger_has_a_singular_unit_contact_of_both_designated_material_traces_and_an_entire_perpendicular_open_strip_free_of_other_singularities D flat
  have only(x:E3)(xs:x∈D.P)(xl:inner ℝ x m=0):x=0 ∨ x=w:=by
    rcases cap x xs xl with eq|eq|⟨t,big,rfl⟩
    · exact Or.inl eq
    · exact Or.inr eq
    rcases eq_or_lt_of_le big with rfl|large
    · exfalso
      exact the_two_opposite_points_of_a_central_unit_diameter_cannot_both_be_genuine_curvature_singularities_of_the_same_first_merger_of_an_unmarked_original_surface D flat ws wl wu (by simpa only [neg_smul,one_smul] using xs)
    · exact False.elim (no_genuine_first_merger_can_have_a_second_central_singularity_anywhere_beyond_its_opposite_unit_direction D flat ws wl wu large xs)
  refine ⟨w,wu,wl,?_,wc,wd,?_⟩
  · ext x
    constructor
    · intro hx
      simpa only [mem_insert_iff,mem_singleton_iff] using only x hx.1 hx.2
    · intro hx
      rcases (mem_insert_iff.mp hx) with rfl|eq
      · exact ⟨D.origin,inner_zero_left _⟩
      · obtain rfl:=mem_singleton_iff.mp eq
        exact ⟨ws,wl⟩
  · intro ε ep
    filter_upwards [every_true_material_bridge_joining_the_designated_first_merger_seed_back_to_the_core_in_the_closed_unit_ball_passes_near_a_central_unit_singularity_of_the_same_blowdown D flat ε ep] with i pass
    intro E ec cin sin small
    obtain ⟨q,qe,v,vs,vl,vu,near⟩:=pass E ec cin sin small
    have nz:v≠0:=norm_ne_zero_iff.mp (by rw [vu];norm_num)
    exact ⟨q,qe,(Or.resolve_left (only v vs vl) nz) ▸ near⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_central_plane_of_every_actual_first_merger_the_singular_set_is_exactly_the_origin_and_one_unit_point_approached_by_every_critical_material_bridge
