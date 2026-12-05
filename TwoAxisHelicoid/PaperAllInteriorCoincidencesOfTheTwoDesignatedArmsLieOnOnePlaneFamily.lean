import TwoAxisHelicoid.PaperMutualInteriorOfTheTwoMacroscopicMergerArmsIsSingularOrAFullPlane
import TwoAxisHelicoid.PaperFirstMergerRegularNeckBelongsToCoreImmediatelyAboveThreshold
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- The whole family of interior coincidences of the two macroscopic arms
with their common sphere contact consists, at regular points, of points
on actual flat affine leaves having one common normal. Nonzero raw
singularities on each such plane are removable points of that leaf. -/
theorem TwoArmFirstMergerContact.all_interior_overlaps_lie_on_parallel_full_planes
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}{D:FirstMergerRawBlowdown s core a}(C:TwoArmFirstMergerContact D):
    ∃n:E3,‖n‖=1 ∧ ∀y:E3,‖y‖<1→y∈C.trace (fun _=>core)→y∈C.trace D.marks.point→
      y∈D.P ∨ let H:={z:E3|inner ℝ n z=inner ℝ n y}
        IsFlatBlowdownPlane D.atlas n (inner ℝ n y) ∧ D.atlas.leaf y=H\D.P ∧ closure (D.atlas.leaf y)=H ∧
          ∀z∈H,z≠0→∃t:RemovableLeafPoint (D.atlas.leaf y) D.P,t.position=z:=by
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let dbl:=fun y=>HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a D.l D.P D.L y
  by_cases some:∃u,dbl u
  · obtain ⟨u,du⟩:=some
    let p:IntrinsicBlowdownLeaf D.atlas u:=⟨u,D.atlas.mem_leaf_self _⟩
    obtain ⟨n,unit,all⟩:=raw_all_double_leaves_are_parallel_planes_minus_raw_singular_set nc un orth a D.marks.shrinks
      D.finer D.atlas D.singular D.regular D.hits D.outside u du.1 p du
    refine ⟨n,unit,?_⟩
    intro y low hc hd
    by_cases off:y∈D.P
    · exact Or.inl off
    right
    have dy:=C.interior_overlap_forces_original_double_sheets hc hd low off normal
    let q:IntrinsicBlowdownLeaf D.atlas y:=⟨y,D.atlas.mem_leaf_self _⟩
    have data:=all y dy.1 q dy
    exact ⟨D.atlas.physical_full_plane_is_flat D.lClosed dy.1 unit data.1 data.2.1,data⟩
  · refine ⟨D.x,D.xunit,?_⟩
    intro y low hc hd
    left
    by_contra off
    exact some ⟨y,C.interior_overlap_forces_original_double_sheets hc hd low off normal⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TwoArmFirstMergerContact.all_interior_overlaps_lie_on_parallel_full_planes

