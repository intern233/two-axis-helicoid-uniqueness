import TwoAxisHelicoid.PaperRawEndLimit
import TwoAxisHelicoid.PaperAllGenuineFlatPlanesInOrdinaryUnmarkedBlowdownsAtTwoComparableObservationScalesHaveTheSameUnorientedNormalAndExactlyTheDilatedHeights
import TwoAxisHelicoid.PaperEveryBlowdownOfEveryUnmarkedOriginalSurfaceHasAGenuineCentralPlaneAndOneClosedSetOfParallelFlatHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Every point of a finite planar disk is approximated at one actual scale
by a nearby original point whose normal approximates the plane normal line. -/
def OriginalCentralPlaneMaterialTest {P:Type*} (X N:P→E3) (a:ℝ) (n:E3) (R ε:ℝ) : Prop :=
  ∀x:E3, ‖x‖≤R → inner ℝ x n=0 → ∃p:P, dist (a • X p) x<ε ∧ (‖N p-n‖<ε ∨ ‖N p+n‖<ε)

theorem RawEndLimit.every_genuine_central_plane_is_simultaneously_sampled_in_position_and_normal_on_its_entire_compact_disk
    {s:PaperSurface} {a:ℕ→ℝ} (D:RawEndLimit s a) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {n:E3} (flat:IsFlatBlowdownPlane D.atlas n 0) (R:ℝ) {ε:ℝ} (ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ᶠ i in (D.l:Filter ℕ), OriginalCentralPlaneMaterialTest X (N ∘ X) (a i) n R ε := by
  intro X
  let K := closedBall (0:E3) R ∩ {x:E3 | inner ℝ x n=0}
  have ck:IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  obtain ⟨T,sub,fin,cover⟩ := ck.finite_cover_balls (half_pos ep)
  obtain ⟨_,un,orth⟩ := original_geometric_normal_in_physical_chart s rfl normal
  have hit (x:E3) (xt:x∈T) := D.atlas.flat_plane_realized_by_original_normals_at_every_point D.finer D.regular D.hits D.outside (N ∘ X) un orth flat D.dimension (sub xt).2 (half_pos ep) ep
  filter_upwards [fin.eventually_all.mpr hit] with i all x bound height
  obtain ⟨y,yt,yx⟩ := mem_iUnion₂.mp (cover (show x∈K from ⟨mem_closedBall_zero_iff.mpr bound,height⟩))
  obtain ⟨p,near,good⟩ := all y yt
  have yp : dist y x < ε/2 := by rw [dist_comm]; exact yx
  change dist (a i • X p) y < ε/2 at near
  exact ⟨p,(dist_triangle _ y _).trans_lt (by linarith only [near,yp]),good⟩

/-- The quantifiers are over all sufficiently large physical radii, without
an original symmetry, chosen orientation, or prescribed scale subsequence. -/
theorem at_every_sufficiently_large_original_physical_scale_one_unit_normal_and_its_whole_central_plane_disk_are_sampled_by_genuine_material_positions_and_normals
    (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N) (R:ℝ) {ε:ℝ} (ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∃δ>0,∀b∈Ioo (0:ℝ) δ,∃n:E3,‖n‖=1 ∧ OriginalCentralPlaneMaterialTest X (N ∘ X) b n R ε := by
  intro X
  by_contra! bad
  let e(i:ℕ):ℝ := 1/((i:ℝ)+1)
  have ep' (i:ℕ):0<e i := by dsimp [e]; positivity
  have ez : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a band missing using fun i:ℕ => bad (e i) (ep' i)
  have ap(i:ℕ):0<a i := (band i).1
  have shr:Tendsto a atTop (𝓝 0) := squeeze_zero (fun i=>(ap i).le) (fun i=>(band i).2.le) ez
  obtain ⟨f,inc,⟨D⟩⟩ := exists_raw_end_limit_on_subsequence s a ap shr
  obtain ⟨n,flat,_⟩ := every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set
    s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside
  obtain ⟨i,good⟩ := (D.every_genuine_central_plane_is_simultaneously_sampled_in_position_and_normal_on_its_entire_compact_disk normal flat R ep).exists
  exact missing (f i) n flat.1 good

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_genuine_central_plane_is_simultaneously_sampled_in_position_and_normal_on_its_entire_compact_disk
#print axioms TwoAxisHelicoid.Paper.at_every_sufficiently_large_original_physical_scale_one_unit_normal_and_its_whole_central_plane_disk_are_sampled_by_genuine_material_positions_and_normals
