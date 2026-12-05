import TwoAxisHelicoid.Vendor.Schoenflies.FaceCyclesLand
import TwoAxisHelicoid.PaperTwoDistinctSheetsCannotJoinOnBothSidesOfOneRegularProjectionSliceInATrueDisk
import TwoAxisHelicoid.PaperTwoSuccessivePairsOfSameHandedLiftedPetalsCannotOccurInOneTruePlanarSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Function Metric
open scoped Topology

private theorem capped_material_access_arcs_in_one_open_side
    {U : Set Schoenflies.Plane} (op : IsOpen U) {p q : Schoenflies.Plane} (different : p≠q)
    {a b : Schoenflies.Plane} {A B : Set Schoenflies.Plane}
    (left : Schoenflies.IsArcBetween A p a) (la : A \ {p} ⊆ U)
    (right : Schoenflies.IsArcBetween B q b) (rb : B \ {q} ⊆ U)
    (cap : JoinedIn U a b) :
    ∃ C, Schoenflies.IsArcBetween C p q ∧ C \ {p,q} ⊆ U := by
  let W := connectedComponentIn U a
  have oa := cap.source_mem
  obtain ⟨f,hf⟩ := cap
  have rc : IsPreconnected (range f) := isPreconnected_range f.continuous
  have ab : b∈W := rc.subset_connectedComponentIn (show a∈range f from ⟨0,f.source⟩)
    (by rintro _ ⟨t,rfl⟩; exact hf t) ⟨1,f.target⟩
  have aw : a∈W := mem_connectedComponentIn oa
  have aa : a∈A \ {p} := ⟨left.right_mem,fun same=>left.ne same.symm⟩
  have bb : b∈B \ {q} := ⟨right.right_mem,fun same=>right.ne same.symm⟩
  have leftW := (the_material_part_of_an_actual_arc_after_its_start_is_preconnected left).subset_connectedComponentIn aa la
  have rightW := (the_material_part_of_an_actual_arc_after_its_start_is_preconnected right).subset_connectedComponentIn bb rb
  obtain ⟨D,arc,arm⟩ := two_arc_accessible_points_of_a_connected_open_plane_domain_admit_a_joining_interior_arc
    (show IsOpen W from op.connectedComponentIn) isPreconnected_connectedComponentIn different (by
      intro z hz
      rcases hz with rfl | rfl
      · exact ⟨a,aw,A,left,leftW⟩
      · exact ⟨b,ab,B,right,by change _ ⊆ connectedComponentIn U a; rw [connectedComponentIn_eq ab]; exact rightW⟩)
  exact ⟨D,arc,arm.trans (connectedComponentIn_subset U a)⟩

/-- At a regular transverse slice, two different sheets over a single
projected point cannot have both their positive arms and their negative
arms joined inside those respective open halfspaces of a material disk.
The endpoints of the two caps need not lie on a common level. -/
theorem two_sheets_over_one_point_of_a_regular_slice_cannot_be_capped_in_both_open_halfspaces_of_one_material_disk
    (H : Schoenflies.Plane→ℂ) (cont : Continuous H) {p q : Schoenflies.Plane}
    (different : p≠q) (same : H p=H q)
    (regular : IsLocalHomeomorphOn H {v | (H v).re=(H p).re})
    (arms : ∀ σ : ℝ, σ=1 ∨ σ= -1 →
      let U := {v | 0<σ*((H v).re-(H p).re)}
      ∃ (a b : Schoenflies.Plane) (A B : Set Schoenflies.Plane),
        Schoenflies.IsArcBetween A p a ∧ A\{p}⊆U ∧
        Schoenflies.IsArcBetween B q b ∧ B\{q}⊆U ∧ JoinedIn U a b) : False := by
  have get (σ:ℝ) (sg : σ=1 ∨ σ= -1) :
      ∃C, Schoenflies.IsArcBetween C p q ∧ C\{p,q}⊆{v | 0<σ*((H v).re-(H p).re)} := by
    obtain ⟨a,b,A,B,la,ls,ra,rs,cap⟩ := arms σ sg
    exact capped_material_access_arcs_in_one_open_side (isOpen_lt continuous_const
      (continuous_const.mul ((Complex.continuous_re.comp cont).sub continuous_const))) different la ls ra rs cap
  obtain ⟨A,ca,pa⟩ := get 1 (Or.inl rfl)
  obtain ⟨B,cb,pb⟩ := get (-1) (Or.inr rfl)
  exact two_distinct_material_sheets_cannot_be_joined_on_both_sides_of_a_single_transverse_projection_slice
    H cont regular ca cb same (by intro z hz; simpa only [mem_ofPred_eq,one_mul,sub_pos] using pa hz) (by intro z hz; simpa only [mem_ofPred_eq,neg_one_mul,neg_pos,sub_neg] using pb hz)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_sheets_over_one_point_of_a_regular_slice_cannot_be_capped_in_both_open_halfspaces_of_one_material_disk
