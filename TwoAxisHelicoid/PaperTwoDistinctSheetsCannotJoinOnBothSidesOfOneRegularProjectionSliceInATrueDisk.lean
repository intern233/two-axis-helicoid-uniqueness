import TwoAxisHelicoid.PaperAnOpenPlanarImageWithOneBoundaryCrossingHeightCannotCrossTheSameVerticalLine
import TwoAxisHelicoid.PaperBoundaryPointsAccessibleByArbitraryArcsCanBeJoinedInsideEveryConnectedPlanarNodalDomain
import Mathlib.Topology.IsLocalHomeomorph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology Function
open scoped Topology

/-- A single transverse slice of an otherwise arbitrary material projection
separates pairs of distinct sheets. Disjoint caps in the positive and
negative halfspaces would force a disk with just one projected boundary
value on that slice. -/
theorem two_distinct_material_sheets_cannot_be_joined_on_both_sides_of_a_single_transverse_projection_slice
    (H:Schoenflies.Plane→ℂ)(cont:Continuous H){A B:Set Schoenflies.Plane}{p q:Schoenflies.Plane}
    (regular:IsLocalHomeomorphOn H {v | (H v).re=(H p).re})
    (a:Schoenflies.IsArcBetween A p q)(b:Schoenflies.IsArcBetween B p q)
    (same:H p=H q)
    (positive:∀z∈A\{p,q},(H p).re<(H z).re)(negative:∀z∈B\{p,q},(H z).re<(H p).re):False:=by
  have jordan:Schoenflies.IsJordanCurve (A∪B):=Schoenflies.IsJordanCurve.of_two_arcs a b.reverse (by
    intro z za zb
    by_contra! away
    have out:z∉({p,q}:Set Schoenflies.Plane):=by simpa only [mem_insert_iff,mem_singleton_iff,not_or] using away
    exact (positive z ⟨za,out⟩).asymm (negative z ⟨zb,out⟩))
  let W:=Schoenflies.inside (A∪B)
  have sep:=Schoenflies.jordan_curve_theorem jordan
  have op:IsOpen W:=sep.isOpen_inside
  obtain ⟨compact,fill,_⟩:=jordan_filling_compact_boundary jordan
  have openAt (v:Schoenflies.Plane) (vw:v∈W) (eq:(H v).re=(H p).re) : H v∈interior (H '' W) := by
    obtain ⟨e,vs,map⟩ := regular v eq
    have sub : e '' (e.source ∩ W) ⊆ H '' W := by
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨w,hw.2,congrFun map w⟩
    rw [mem_interior_iff_mem_nhds]
    apply Filter.mem_of_superset _ sub
    rw [congrFun map v]
    exact (e.isOpen_image_of_subset_source (e.open_source.inter op) inter_subset_left).mem_nhds ⟨v,⟨vs,vw⟩,rfl⟩
  have cut:=a_compact_planar_image_with_one_boundary_crossing_value_has_no_interior_point_on_the_same_vertical_line
    (interior (H '' W)) (H '' closure W) isOpen_interior (compact.image cont) (interior_subset.trans (image_mono subset_closure)) (H p).re (H p).im (by
      rintro w ⟨z,zc,rfl⟩ real notin
      have off:z∉W:=fun hz=>notin (openAt z hz real)
      have onCurve:z∈A∪B:=by
        rw [←sep.frontier_inside]
        exact ⟨zc,fun zi=>off (interior_subset zi)⟩
      by_cases endpt:z∈({p,q}:Set Schoenflies.Plane)
      · obtain rfl|rfl:=endpt
        · rfl
        · exact congrArg Complex.im same.symm
      · rcases onCurve with ha|hb
        · exact ((positive z ⟨ha,endpt⟩).ne real.symm).elim
        · exact ((negative z ⟨hb,endpt⟩).ne real).elim)
  obtain ⟨a',af⟩:=a.nonempty_diff
  obtain ⟨b',bf⟩:=b.nonempty_diff
  have rr:Continuous (fun z=>(H z).re):=continuous_re.comp cont
  obtain ⟨a'',aw,ap⟩:=mem_closure_iff_nhds.mp (fill (Or.inl af.1)) _ (rr.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (positive a' af)))
  obtain ⟨b'',bw,bn⟩:=mem_closure_iff_nhds.mp (fill (Or.inr bf.1)) _ (rr.continuousAt.preimage_mem_nhds (Iio_mem_nhds (negative b' bf)))
  obtain ⟨z,zw,eq⟩:=sep.isConnected_inside.isPreconnected.intermediate_value bn ap rr.continuousOn
    (show (H p).re∈Icc (H b'').re (H a'').re from ⟨bw.le,aw.le⟩)
  exact cut _ (openAt z zw eq) eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_distinct_material_sheets_cannot_be_joined_on_both_sides_of_a_single_transverse_projection_slice
