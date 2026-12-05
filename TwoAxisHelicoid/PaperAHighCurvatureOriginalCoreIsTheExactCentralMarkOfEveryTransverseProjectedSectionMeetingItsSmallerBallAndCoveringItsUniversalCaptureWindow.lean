import TwoAxisHelicoid.PaperLargeOriginalCurvatureTrapsEverySheetMeetingItsScaledBall
import TwoAxisHelicoid.PaperAContinuousTransversePhysicalSectionSeparatesTheTwoSidesForEveryActualMaterialPathWhoseHorizontalProjectionRemainsInItsDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A transverse continuous section over a disk containing the whole projected
component has just one possible lift there. In particular a core with projection
zero which is connected within the cylinder to its central mark equals that mark. -/
theorem a_material_component_inside_a_projection_disk_contains_only_the_section_lift_of_each_projection_if_it_meets_the_section
    {M:Type*}[TopologicalSpace M][T2Space M][LocallyPathConnectedSpace M]
    (P:M→ℂ)(pc:Continuous P){U:Set M}(op:IsOpen U){q:M}{B:ℝ}(bp:0<B)
    (F:C(closedBall (0:ℂ) B,M))(proj:∀z,P (F z)=z.val)(localInj:∀z,∃V∈𝓝 (F z),InjOn P V)
    (zero:P q=0)(reach:F ⟨0,mem_closedBall_self bp.le⟩∈connectedComponentIn U q)
    (room:∀w∈U,‖P w‖≤B):q=F ⟨0,mem_closedBall_self bp.le⟩:=by
  let O:=connectedComponentIn U q
  have oq:q∈U:=connectedComponentIn_nonempty_iff.mp ⟨_,reach⟩
  have conn:IsPathConnected O:=op.connectedComponentIn.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr oq)
  obtain ⟨γ,inside⟩:=conn.joinedIn q (mem_connectedComponentIn oq) _ reach
  let z:=fun t:unitInterval=>(⟨P (γ t),mem_closedBall_zero_iff.mpr (room _ (connectedComponentIn_subset U q (inside t)))⟩:closedBall (0:ℂ) B)
  have zc:Continuous z:=(pc.comp γ.continuous).subtype_mk _
  have start:z 0=⟨0,mem_closedBall_self bp.le⟩:=Subtype.ext (by change P (γ 0)=0;rw [γ.source,zero])
  have finish:z 1=⟨0,mem_closedBall_self bp.le⟩:=Subtype.ext (by change P (γ 1)=0;rw [γ.target,proj])
  by_contra different
  have away:=two_continuous_material_lifts_of_one_path_cannot_meet_once_after_distinct_starts P γ.continuous (F.continuous.comp zc) (fun t=>(proj (z t)).symm) (fun t=>localInj (z t)) (by change γ 0≠F (z 0);rwa [γ.source,start])
  exact away 1 (by change γ 1=F (z 1);rw [γ.target,finish])

/-- Universal capture by a high curvature mark excludes every different projected
section center, even without material on the far side of the section. Both radii
and the distance to the fixed original genus core are in the actual physical units. -/
theorem every_transverse_projected_section_meeting_the_small_window_of_a_remote_high_curvature_original_core_and_covering_its_capture_ball_has_that_same_core_as_its_central_mark:
    ∃P>0,∀s:PaperSurface,∃D>0,∀a>0,∀ρ>0,∀q:s.carrier,
      let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
      let κ:=surfaceCurvatureScale (fun w=>a • s.position w)
      a*D+P*ρ≤‖X q‖ → 1≤ρ*κ q →
      ∀(π:E3→L[ℝ]ℂ), (∀x,‖π x‖≤‖x‖)→∀{B:ℝ}(bp:0<B),P*ρ≤B →
      ∀F:C(closedBall (0:ℂ) B,s.carrier),
      (∀z,π (X (F z)-X q)=z.val) →
      (∀z,∃V∈𝓝 (F z),InjOn (fun w=>π (X w-X q)) V) →
      dist (X (F ⟨0,mem_closedBall_self bp.le⟩)) (X q)<ρ →
        q=F ⟨0,mem_closedBall_self bp.le⟩:=by
  obtain ⟨P,pp,raw⟩:=a_large_original_curvature_center_captures_every_sheet_meeting_the_smaller_ball
  refine ⟨P,pp,?_⟩
  intro s
  let _:LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ _
  obtain ⟨D,dp,all⟩:=raw s
  refine ⟨D,dp,?_⟩
  intro a ap ρ rp q X κ far high π small B bp enough F proj tr near
  have xc:Continuous X:=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul a
  let U:=X ⁻¹' ball (X q) (P*ρ)
  apply a_material_component_inside_a_projection_disk_contains_only_the_section_lift_of_each_projection_if_it_meets_the_section (fun w=>π (X w-X q)) (π.continuous.comp (xc.sub continuous_const)) (U:=U) (isOpen_ball.preimage xc) bp F proj tr (by rw [sub_self,map_zero]) (all a ap ρ rp q far high _ near)
  intro w hw
  exact (small _).trans ((show ‖X w-X q‖<P*ρ from mem_ball.mp hw).le.trans enough)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_material_component_inside_a_projection_disk_contains_only_the_section_lift_of_each_projection_if_it_meets_the_section
#print axioms TwoAxisHelicoid.Paper.every_transverse_projected_section_meeting_the_small_window_of_a_remote_high_curvature_original_core_and_covering_its_capture_ball_has_that_same_core_as_its_central_mark

