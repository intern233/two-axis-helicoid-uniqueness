import TwoAxisHelicoid.PaperEverySingleClippedOriginalMaterialComponentWhoseTraceMeetsAConnectedRegularSecondaryLimitLeafTrackContainsThatWholeTrackInItsPhysicalTraceInsideTheWindow
import TwoAxisHelicoid.PaperUniformSeedNeighborhood
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff
/-- The original component of each seed near any point of one compact test
set reaches the whole second compact test set. Both compact sets may lie
anywhere on the same connected regular track inside the observation window. -/
theorem every_material_component_through_a_near_seed_of_one_compact_part_of_a_regular_secondary_leaf_track_simultaneously_approaches_every_point_of_another_compact_part
    {T:Type*}[TopologicalSpace T][PreconnectedSpace T]{s:PaperSurface}
    {q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {W:Set E3}(op:IsOpen W)(F:T→E3)(cont:Continuous F)(inside:∀t,F t∈W):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    (∀t:T,∃Q:CenteredOriginalLimitDisk s q b l,∃u∈ball (0:ℂ) Q.radius,
      coordinateToEuclidean (Q.position u)=F t ∧ Filter.map F (𝓝 t) ≤ Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 u)) →
    (∀t:T,∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) (F t)<R → surfaceCurvatureScale (Y i) v≤B) →
    ∀C K:Set E3,IsCompact C → C⊆range F → IsCompact K → K⊆range F → ∀ε>0,
      ∃η>0,∀ᶠ i in (l:Filter ℕ),∀x∈C,∀p:s.carrier,dist (Z i p) x<η →
        ∀y∈K,∃v∈connectedComponentIn (Z i ⁻¹' W) p,dist (Z i v) y<ε := by
  intro Y Z germs reg C K cC inC cK inK ε ep
  let _:Nonempty s.carrier:=⟨q 0⟩
  apply uniform_neighborhood_of_converging_seeds l finer Z _ cC
  intro x xc p lim
  obtain ⟨t,atT⟩:=inC xc
  let H:=fun i=>connectedComponentIn (Z i ⁻¹' W) (p i)
  let L:=materialSetTrace l (fun i=>Z i '' H i)
  have seen:x∈L:=by
    refine materialSetTrace_contains_marked_limit (z:=fun i=>Z i (p i)) ?_ lim
    filter_upwards [lim.eventually (op.mem_nhds (atT ▸ inside t))] with i hp
    exact ⟨p i,mem_connectedComponentIn hp,rfl⟩
  have all:range F⊆L:=
    the_trace_of_a_single_clipped_original_material_component_contains_any_connected_regular_secondary_leaf_track_it_meets_inside_the_window finer bp p op F cont inside germs reg t (atT ▸ seen)
  obtain ⟨J,sub,fin,cov⟩:=cK.finite_cover_balls (half_pos ep)
  have each(y:E3)(yj:y∈J):∀ᶠ i in (l:Filter ℕ),∃v∈H i,dist (Z i v) y<ε/2:=by
    filter_upwards [all (inK (sub yj)) (ball y (ε/2)) (ball_mem_nhds _ (half_pos ep))] with i ⟨_,⟨v,hv,rfl⟩,near⟩
    exact ⟨v,hv,mem_ball.mp near⟩
  filter_upwards [fin.eventually_all.mpr each] with i row y yk
  obtain ⟨v,vJ,near⟩:=mem_iUnion₂.mp (cov yk)
  obtain ⟨w,hw,distw⟩:=row v vJ
  exact ⟨w,hw,(dist_triangle _ v y).trans_lt (by rw [dist_comm v y];linarith [mem_ball.mp near])⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_material_component_through_a_near_seed_of_one_compact_part_of_a_regular_secondary_leaf_track_simultaneously_approaches_every_point_of_another_compact_part
