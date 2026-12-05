import TwoAxisHelicoid.PaperRegularSingleSupportHasNoSameSphereMinimaNearANonminimum
import TwoAxisHelicoid.PaperFirstMergerLimitJoinsOriginWithinExactUnitBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology

/-- Every disk centered at a single-sheet unit minimum in the critical-ball
component contains a second, genuine unit minimum on every parameter neighborhood.
The connected set in the closed ball continues from the center of the disk to zero. -/
theorem FirstMergerRawBlowdown.unit_single_support_minimum_is_nonisolated_on_its_actual_disk
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {z:E3}(reg:z∈D.L\D.P){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (single:¬HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a D.l D.P D.L z)
    (Q:ActualRegularLimitPatch s a D.l D.L z)
    (zk:z∈connectedComponentIn (closedBall (0:E3) 1 ∩D.L) 0)(zu:‖z‖=1)
    (minimum:IsLocalMinOn (fun y:E3=>‖y‖^2) D.L z):
    ∀U∈𝓝 (0:ℂ),∃w∈U,w≠0 ∧ ‖coordinateToEuclidean (Q.position w)‖=1 ∧
      IsLocalMinOn (fun y:E3=>‖y‖^2) D.L (coordinateToEuclidean (Q.position w)):=by
  intro U un
  let K:=connectedComponentIn (closedBall (0:E3) 1 ∩D.L) 0
  have sub:K⊆closedBall (0:E3) 1∩D.L:=connectedComponentIn_subset _ _
  have ok:(0:E3)∈K:=mem_connectedComponentIn ⟨mem_closedBall_self zero_le_one,D.inside D.origin⟩
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have cover:=single_sheet_actual_patch_fills_nearby_support D.finer D.atlas reg (D.regular z reg.2) D.hits _ nc unit orth single Q un
  have wider:∀ᶠ y in 𝓝 z,y∈D.L→‖z‖^2≤‖y‖^2:=eventually_nhdsWithin_iff.mp minimum
  obtain ⟨W,lower,ow,zw⟩:=_root_.mem_nhds_iff.mp wider
  obtain ⟨d,dp,near⟩:=Metric.mem_nhds_iff.mp (cover.and (ow.mem_nhds zw))
  let b:=min (d/2) (1/2:ℝ)
  have bp:0<b:=lt_min (half_pos dp) (by norm_num)
  have bd:b<d:=(min_le_left _ _).trans_lt (half_lt_self dp)
  have bu:b≤1:=(min_le_right _ _).trans (by norm_num)
  obtain ⟨v,vk,vb⟩:=isPreconnected_connectedComponentIn.intermediate_value zk ok
    ((continuous_id.dist (continuous_const (y:=z))).continuousOn)
    (show b∈Icc (dist z z) (dist (0:E3) z) by rw [dist_self,dist_zero_left,zu]; exact ⟨bp.le,bu⟩)
  have hit:=near (show v∈ball z d from mem_ball.mpr (by change dist v z=b at vb;rwa [vb]))
  have inW:v∈W:=hit.2
  have same:‖v‖=1:=by
    have small:=mem_closedBall_zero_iff.mp (sub vk).1
    have high:=lower inW (sub vk).2
    change ‖z‖^2≤‖v‖^2 at high
    rw [zu] at high
    nlinarith [norm_nonneg v]
  have mv:IsLocalMinOn (fun y:E3=>‖y‖^2) D.L v:=by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [ow.mem_nhds inW] with q qw ql
    simpa only [same,zu] using (lower qw ql)
  obtain ⟨w,wu,eq⟩:=hit.1 (sub vk).2
  change coordinateToEuclidean (Q.position w)=v at eq
  have non:w≠0:=by
    intro zero
    rw [zero,Q.center] at eq
    change dist v z=b at vb
    rw [eq,dist_self] at vb
    exact bp.ne' vb.symm
  exact ⟨w,wu,non,eq ▸ same,eq ▸ mv⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.unit_single_support_minimum_is_nonisolated_on_its_actual_disk
