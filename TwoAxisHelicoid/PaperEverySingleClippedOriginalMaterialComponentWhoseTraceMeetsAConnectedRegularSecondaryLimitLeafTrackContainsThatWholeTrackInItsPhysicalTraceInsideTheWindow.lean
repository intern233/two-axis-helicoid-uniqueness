import TwoAxisHelicoid.PaperNearAPointOfAnyRegularTrueCenteredLimitDiskEveryNearbyOriginalMaterialComponentInsideAPrescribedSpatialBallPassesArbitrarilyNearEveryPointOfOneFixedOpenSubdisk
import TwoAxisHelicoid.PaperOutsideTrueAreaConcentrationTheEntireMaterialTraceOfAnyCurvatureRegularCenteredOriginalZoomGenuinelyEqualsTheSingleSpatialAnalyticDiskGermAtItsMark
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped RealInnerProductSpace Topology ContDiff
/-- Follow a single selected original component inside one fixed open physical
window along a connected regular leaf track. The same original components
approximate every point of the track, even when many other sheets accumulate. -/
theorem the_trace_of_a_single_clipped_original_material_component_contains_any_connected_regular_secondary_leaf_track_it_meets_inside_the_window
    {T:Type*}[TopologicalSpace T][PreconnectedSpace T]{s:PaperSurface}
    {q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    (p:ℕ→s.carrier){W:Set E3}(op:IsOpen W)(F:T→E3)(cont:Continuous F)(inside:∀t,F t∈W):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    let H:=fun i=>connectedComponentIn (Z i ⁻¹' W) (p i)
    let L:=materialSetTrace l (fun i=>Z i '' H i)
    (∀t:T,∃Q:CenteredOriginalLimitDisk s q b l,∃u∈ball (0:ℂ) Q.radius,
      coordinateToEuclidean (Q.position u)=F t ∧ Filter.map F (𝓝 t) ≤ Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 u)) →
    (∀t:T,∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) (F t)<R → surfaceCurvatureScale (Y i) v≤B) →
    ∀t:T,F t∈L → range F⊆L := by
  intro Y Z H L germs reg t marked
  let A:=F ⁻¹' L
  have closed:IsClosed A:=(materialSetTrace_closed _ _).preimage cont
  have opened:IsOpen A:=by
    apply isOpen_iff_mem_nhds.mpr
    intro v seen
    obtain ⟨Q,u,iu,eq,germ⟩:=germs v
    let P:=coordinateToEuclidean ∘ Q.position
    have root:P u=F v:=eq
    obtain ⟨D,dp,room⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds (inside v))
    obtain ⟨d,de,_,reach⟩:=Q.every_original_component_inside_one_prescribed_physical_window_through_a_near_center_mark_reaches_each_point_of_a_single_open_parameter_subdisk finer bp iu (by simpa only [Function.comp_apply,eq] using reg v) D dp
    apply germ
    apply Filter.mem_of_superset (ball_mem_nhds u de)
    intro z iz U hood
    obtain ⟨ε,ep,sub⟩:=Metric.mem_nhds_iff.mp hood
    obtain ⟨η,he,rows⟩:=(reach z iz).2 ε ep
    have near:= (show F v∈L from seen) (ball (F v) η) (ball_mem_nhds _ he)
    filter_upwards [near,rows] with i hit row
    obtain ⟨_,⟨k,kH,rfl⟩,kn⟩:=hit
    obtain ⟨w,localw,wn⟩:=row k (by simpa only [Function.comp_apply,eq] using mem_ball.mp kn)
    have incl: Z i ⁻¹' ball (P u) D⊆Z i ⁻¹' W:=preimage_mono (root ▸ room)
    have same:connectedComponentIn (Z i ⁻¹' W) k=H i:=(connectedComponentIn_eq kH).symm
    exact ⟨Z i w,⟨w,same ▸ connectedComponentIn_mono k incl localw,rfl⟩,sub (mem_ball.mpr wn)⟩
  have full:A=univ:=(show IsClopen A from ⟨closed,opened⟩).eq_univ ⟨t,marked⟩
  rintro _ ⟨v,rfl⟩
  exact show v∈A from full ▸ mem_univ _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_trace_of_a_single_clipped_original_material_component_contains_any_connected_regular_secondary_leaf_track_it_meets_inside_the_window
