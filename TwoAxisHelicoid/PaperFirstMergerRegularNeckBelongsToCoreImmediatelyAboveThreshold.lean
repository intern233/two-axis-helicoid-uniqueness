import TwoAxisHelicoid.PaperFirstMergerRegularLeafIsSphereTangentAndNonplanar
import TwoAxisHelicoid.PaperDistinctFirstMergerTracesForceTwoPhysicalSheets
import TwoAxisHelicoid.PaperPhysicalFullPlaneIsFlat
import TwoAxisHelicoid.PaperRawDoublePlaneLamination
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- A regular first-merger neck is necessarily a true single sheet. -/
theorem FirstMergerRawBlowdown.regular_neck_is_a_single_sheet
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)(off:D.x∉D.P)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    ¬HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a D.l D.P D.L D.x:=by
  intro double
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let p:IntrinsicBlowdownLeaf D.atlas D.x:=⟨D.x,D.atlas.mem_leaf_self _⟩
  obtain ⟨n,unit,all⟩:=raw_all_double_leaves_are_parallel_planes_minus_raw_singular_set nc un orth a D.marks.shrinks D.finer
    D.atlas D.singular D.regular D.hits D.outside D.x double.1 p double
  have data:=all D.x double.1 p double
  have flat:=D.atlas.physical_full_plane_is_flat D.lClosed double.1 unit data.1 data.2.1
  apply (D.regular_attachment_tangent_and_nonplanar off).2
  exact ⟨n,unit,flat.2.2.2 D.x double.1 (real_inner_comm _ _)⟩

/-- At every radius strictly above first reconnection, all material marks
in a whole neighborhood of the regular neck already lie in the original
open core component at that radius. The neighborhood can depend on the
excess radius, but is uniform in the true surface indices. -/
theorem FirstMergerRawBlowdown.regular_neck_locally_enters_genus_component_immediately
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)(off:D.x∉D.P){b:ℝ}(above:1<b):
    let Y:=fun (i:ℕ)(q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃r>0,∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,dist (Y i q) D.x<r→q∈connectedComponentIn ((Y i) ⁻¹' ball 0 b) core:=by
  intro Y
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have pos:0<b-1:=sub_pos.mpr above
  obtain ⟨r,rp,parts⟩:=blowdown_single_sheet_all_nearby_points_preconnected_in_given_ball D.finer D.atlas ⟨D.supported,off⟩
    (D.regular D.x off) D.hits D.outside _ nc un orth (D.regular_neck_is_a_single_sheet off normal) pos
  refine ⟨r,rp,?_⟩
  filter_upwards [parts,(D.converges.mono_left D.finer).eventually (ball_mem_nhds D.x rp)] with i ⟨W,con,within,bound⟩ center
  let C:=connectedComponentIn ((Y i) ⁻¹' ball 0 b) core
  have ct:Continuous (Y i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have close:D.marks.attach i∈closure C:=closure_mono (connectedComponentIn_mono core (preimage_mono (ball_subset_ball above.le))) (D.marks.atBoundary i).1
  have attached:D.marks.attach i∈C:=by
    by_contra out
    have front:D.marks.attach i∈frontier C:=⟨close,fun h=>out (interior_subset h)⟩
    have level:=component_frontier_lies_on_level (ct.dist (continuous_const (y:=(0:E3)))) front
    have eq:‖Y i (D.marks.attach i)‖=b:=by simpa only [dist_zero_right] using level
    exact above.ne ((D.marks.unit i).symm.trans eq)
  have sub:W⊆(Y i) ⁻¹' ball 0 b:=by
    intro w hw
    apply mem_ball_zero_iff.mpr
    have tri:=dist_triangle (Y i w) D.x 0
    rw [dist_zero_right,dist_zero_right,D.xunit] at tri
    have near:dist (Y i w) D.x<b-1:=bound _ hw
    linarith
  intro q near
  have joined:=con.subset_connectedComponentIn (within _ center) sub (within _ near)
  exact (connectedComponentIn_eq attached) ▸ joined
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.regular_neck_is_a_single_sheet
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.regular_neck_locally_enters_genus_component_immediately

