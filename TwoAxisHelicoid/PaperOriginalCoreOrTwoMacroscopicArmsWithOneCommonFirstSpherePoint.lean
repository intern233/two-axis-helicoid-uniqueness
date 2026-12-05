import TwoAxisHelicoid.PaperAllInteriorCoincidencesOfTheTwoDesignatedArmsLieOnOnePlaneFamily
import TwoAxisHelicoid.PaperBothMacroscopicArmsSpanEveryCentralSliceUpToTheExactUnitSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology RealInnerProductSpace

/-- A raw punctured minimal torus has uniform physical core access, or two
distinct specified original material components produce compact connected arms
with one common unit-sphere contact, complete projected slice reach, and
one flat-plane family for all interior regular coincidences. -/
theorem original_core_access_or_two_macroscopic_arms_with_one_common_first_sphere_point (s:PaperSurface)(core:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    (∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core) ∨
      ∃(a:ℕ→ℝ)(D:FirstMergerRawBlowdown s core a)(C:TwoArmFirstMergerContact D),
        (∀T:Set E3,T=C.trace (fun _=>core) ∨ T=C.trace D.marks.point→
          IsCompact T ∧ IsConnected T ∧ T⊆closedBall 0 1∩D.L ∧ (0:E3)∈T ∧ C.x∈T ∧
            ∀F:HelicoidSpatialFrame,let K:=connectedComponentIn (T∩(blowdownFrameLinearHeight F) ⁻¹' {0}) 0
              IsCompact K ∧ IsConnected K ∧ 0∈K ∧ ∃z∈K,‖z‖=1) ∧
        ∃n:E3,‖n‖=1 ∧ ∀y∈C.trace (fun _=>core),y∈C.trace D.marks.point→‖y‖<1→
          y∈D.P ∨ let H:={z:E3|inner ℝ n z=inner ℝ n y}
            IsFlatBlowdownPlane D.atlas n (inner ℝ n y) ∧ D.atlas.leaf y=H\D.P ∧ closure (D.atlas.leaf y)=H ∧
            ∀z∈H,z≠0→∃t:RemovableLeafPoint (D.atlas.leaf y) D.P,t.position=z:=by
  intro X
  rcases original_core_access_or_real_first_merger_raw_blowdown s core with yes|⟨a,⟨D⟩⟩
  · exact Or.inl yes
  right
  obtain ⟨C⟩:=D.has_actual_common_two_arm_contact
  refine ⟨a,D,C,?_,?_⟩
  · intro T which
    obtain ⟨tc,tn,ts,zero,x⟩:=C.both_compact_connected_traces_span_origin_and_common_sphere_contact T which
    exact ⟨tc,tn,ts,zero,x,fun F=>C.each_fixed_trace_spans_every_central_slice_up_to_radius_one F which⟩
  · obtain ⟨n,un,planes⟩:=C.all_interior_overlaps_lie_on_parallel_full_planes
    exact ⟨n,un,fun y left right low=>planes y low left right⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_core_access_or_two_macroscopic_arms_with_one_common_first_sphere_point
