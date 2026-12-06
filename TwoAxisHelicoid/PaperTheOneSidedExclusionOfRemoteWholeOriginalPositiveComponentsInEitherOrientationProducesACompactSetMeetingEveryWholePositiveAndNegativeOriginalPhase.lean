import TwoAxisHelicoid.PaperOppositeOrientationsOfTheActualFixedSpiralPlaneGiveTheSamePhysicalCylindersAndOneCommonCompactCoreControlsEntireRemoteOriginalComponentsOnBothSidesOfAnyHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- The one-sided statement allows a finite set of exceptional components
specified by any compact marked set. This permits several distinct choices
of the seed for the primary positive component in the geometric estimates. -/
def WholePositiveComponentsCannotEscapeEveryInnerCylinder (s:PaperSurface){m:E3}(mu:‖m‖=1)(c:ℝ):Prop:=
  let X:=coordinateToEuclidean ∘ s.position
  let r:=fun q:s.carrier=>‖concentrationPlaneProjection mu (X q)‖
  let U:={q:s.carrier|c < inner ℝ (X q) m}
  ∃J:Set s.carrier,IsCompact J ∧ ∃R:ℝ,∀p∈U,Disjoint (connectedComponentIn U p) J→
    (∀q∈connectedComponentIn U p,R<r q)→False

theorem one_true_material_mark_inside_a_fixed_cylinder_in_each_nonprincipal_positive_component_excludes_every_whole_positive_component_avoiding_that_cylinder_and_the_primary_seed
    (s:PaperSurface){m:E3}(mu:‖m‖=1)(c:ℝ)(o:s.carrier)(R:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let U:={q:s.carrier|c < inner ℝ (X q) m}
    (∀p∈U,p∉connectedComponentIn U o→∃q∈connectedComponentIn U p,‖concentrationPlaneProjection mu (X q)‖≤R) →
       WholePositiveComponentsCannotEscapeEveryInnerCylinder s mu c:=by
  intro X U find
  refine ⟨{o},isCompact_singleton,R,?_⟩
  intro p hp avoid outside
  have non:p∉connectedComponentIn U o:=by
    intro same
    have oh:o∈U:=connectedComponentIn_nonempty_iff.mp ⟨p,same⟩
    have see:o∈connectedComponentIn U p:=connectedComponentIn_eq same ▸ mem_connectedComponentIn oh
    exact (Set.disjoint_left.mp avoid) see (mem_singleton o)
  obtain ⟨q,inP,small⟩:=find p hp non
  exact (outside q inP).not_ge small

theorem one_sided_exclusion_of_remote_whole_positive_components_in_both_orientations_forces_one_compact_core_to_meet_every_original_positive_and_negative_height_phase
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    (c:ℝ)(minus:‖-m‖=1)
    (up:WholePositiveComponentsCannotEscapeEveryInnerCylinder s mu c)
    (down:WholePositiveComponentsCannotEscapeEveryInnerCylinder s minus (-c)):
    let X:=coordinateToEuclidean ∘ s.position
    let H:=fun p:s.carrier=>inner ℝ (X p) m
    ∃K:Set s.carrier,IsCompact K ∧
    (∀p:s.carrier,c<H p→(connectedComponentIn {q:s.carrier|c<H q} p∩K).Nonempty) ∧
    (∀p:s.carrier,H p<c→(connectedComponentIn {q:s.carrier|H q<c} p∩K).Nonempty):=by
  intro X H
  obtain ⟨A,ca,R,plus⟩:=up
  obtain ⟨B,cb,S,neg⟩:=down
  let U:={q:s.carrier|c<H q}
  let V:={q:s.carrier|H q<c}
  have Vneg:{q:s.carrier|-c < inner ℝ (X q) (-m)}=V:=by ext q;change (-c < inner ℝ (X q) (-m))↔H q<c;rw [inner_neg_right,neg_lt_neg_iff]
  change ∀p∈{q:s.carrier|-c < inner ℝ (X q) (-m)},Disjoint (connectedComponentIn {q:s.carrier|-c < inner ℝ (X q) (-m)} p) B→(∀q∈connectedComponentIn {q:s.carrier|-c < inner ℝ (X q) (-m)} p,S<‖concentrationPlaneProjection minus (X q)‖)→False at neg
  rw [Vneg] at neg
  obtain ⟨K,ck,keep,high,low⟩:=for_any_original_physical_height_cutoff_radius_and_other_compact_data_one_common_compact_core_makes_every_whole_positive_or_negative_phase_avoiding_it_a_whole_single_component_of_the_same_cylinder_exterior s normal mu fixed c (max R S) (A∪B) (ca.union cb)
  refine ⟨K,ck,?_,?_⟩
  · intro p hp
    by_contra miss
    have avoid:Disjoint (connectedComponentIn U p) K:=Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp miss)
    apply plus p hp (avoid.mono_right (subset_trans subset_union_left keep))
    intro q qC
    exact (le_max_left R S).trans_lt ((high p hp avoid).1 q qC)
  · intro p hp
    by_contra miss
    have avoid:Disjoint (connectedComponentIn V p) K:=Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp miss)
    apply neg p hp (avoid.mono_right (subset_trans subset_union_right keep))
    intro q qC
    rw [reversing_the_orientation_of_an_actual_spatial_plane_preserves_the_norm_of_its_physical_horizontal_projection mu minus]
    exact (le_max_right R S).trans_lt ((low p hp avoid).1 q qC)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_true_material_mark_inside_a_fixed_cylinder_in_each_nonprincipal_positive_component_excludes_every_whole_positive_component_avoiding_that_cylinder_and_the_primary_seed
#print axioms TwoAxisHelicoid.Paper.one_sided_exclusion_of_remote_whole_positive_components_in_both_orientations_forces_one_compact_core_to_meet_every_original_positive_and_negative_height_phase
