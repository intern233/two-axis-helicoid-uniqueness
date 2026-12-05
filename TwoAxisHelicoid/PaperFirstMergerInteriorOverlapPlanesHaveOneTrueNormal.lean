import TwoAxisHelicoid.PaperSameDetachedFirstMergerComponentInAllCentralSlices
import TwoAxisHelicoid.PaperFirstMergerRegularNeckBelongsToCoreImmediatelyAboveThreshold
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- The whole family of interior regular coincidences of the core and the
specified seed component, at every subcritical radius, consists of points
on actual flat affine leaves having one common normal. Nonzero raw
singularities on each such plane are removable points of that leaf. -/
theorem FirstMergerRawBlowdown.all_regular_subcritical_overlaps_are_parallel_full_flat_planes
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃n:E3,‖n‖=1 ∧ ∀b≤1,∀y:E3,‖y‖<b→y∈D.coreTrace b→y∈D.seedTrace b→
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
    intro b b1 y low hc hd
    by_cases off:y∈D.P
    · exact Or.inl off
    right
    have dy:=D.regular_overlap_forces_true_double_sheets b low hc (D.seed_trace_in_detached_trace_below_threshold b1 hd) off normal
    let q:IntrinsicBlowdownLeaf D.atlas y:=⟨y,D.atlas.mem_leaf_self _⟩
    have data:=all y dy.1 q dy
    exact ⟨D.atlas.physical_full_plane_is_flat D.lClosed dy.1 unit data.1 data.2.1,data⟩
  · refine ⟨D.x,D.xunit,?_⟩
    intro b b1 y low hc hd
    left
    by_contra off
    exact some ⟨y,D.regular_overlap_forces_true_double_sheets b low hc (D.seed_trace_in_detached_trace_below_threshold b1 hd) off normal⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.all_regular_subcritical_overlaps_are_parallel_full_flat_planes

