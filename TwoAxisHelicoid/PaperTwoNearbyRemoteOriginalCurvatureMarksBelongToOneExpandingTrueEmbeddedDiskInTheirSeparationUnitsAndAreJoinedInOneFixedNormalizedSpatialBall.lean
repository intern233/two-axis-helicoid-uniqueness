import TwoAxisHelicoid.PaperDilationCenteredDisks
import TwoAxisHelicoid.PaperLargeOriginalCurvatureTrapsEverySheetMeetingItsScaledBall
import TwoAxisHelicoid.PaperRecenteredDiskScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- Normalize by the separation of two actual marks. A single genuine
large sphere-cut disk contains an actual material path from the origin to
the unit endpoint, with the entire path in a universal normalized ball. -/
theorem two_nearby_remote_material_marks_of_large_separation_times_curvature_share_one_expanding_disk_and_admit_a_path_in_a_fixed_ball_in_their_separation_units:
    ∃P>0,∀s:PaperSurface,∃B>0,∀{a:ℝ},0<a→∀p q:s.carrier,
    let X:=fun y:s.carrier=>a • coordinateToEuclidean (s.position y)
    let t:=dist (X q) (X p)
    let Y:=fun y:s.carrier=>t⁻¹ • (a • s.position y-a • s.position p)
    0<t→a*B+1/4≤‖X p‖→P*t<1/5→1≤t*surfaceCurvatureScale (fun v=>a • s.position v) p→
      ∃R∈Ioo (1/5:ℝ) (1/4),∃V:Set s.carrier,p∈V ∧ q∈V ∧ ThinSlabVerticalDisk s.carrier Y V (R/(2*t)) 2 ∧
        ∃β:Path p q,∀u:unitInterval,β u∈V ∧ ‖coordinateToEuclidean (Y (β u))‖<P := by
  obtain ⟨P,pp,all⟩:=a_large_original_curvature_center_captures_every_sheet_meeting_the_smaller_ball
  refine ⟨2*P,by positivity,?_⟩
  intro s
  obtain ⟨B₀,bp₀,capture⟩:=all s
  obtain ⟨B₁,_,cuts⟩:=paper_dilated_centered_disks s
  refine ⟨max B₀ B₁,bp₀.trans_le (le_max_left _ _),?_⟩
  intro a ap p q X t Y positive far tiny large
  have pfar:a*B₀+P*(2*t)≤‖X p‖:=by
    nlinarith only [far,tiny,mul_le_mul_of_nonneg_left (le_max_left B₀ B₁) ap.le]
  have bfar:a*B₁+5*(1/20)≤‖X p‖:=by
    linarith only [far,mul_le_mul_of_nonneg_left (le_max_right B₀ B₁) ap.le]
  obtain ⟨R,rb,pin,disk,_⟩:=cuts a ap (1/20) (by norm_num) p bfar
  let V:=connectedComponentIn (X ⁻¹' ball (X p) R) p
  let U:=X ⁻¹' ball (X p) (P*(2*t))
  let C:=connectedComponentIn U p
  have rp:1/5<R:=by linarith only [rb.1]
  have room:P*(2*t)≤R:=by nlinarith only [tiny,rp]
  have small:C⊆V:=connectedComponentIn_mono p (preimage_mono (ball_subset_ball room))
  have reach:q∈C:=capture a ap (2*t) (by positivity) p pfar (by nlinarith only [large]) q (by change t<2*t;linarith)
  have center:p∈U:=mem_ball_self (by positivity)
  have cont:Continuous X:=(continuous_const (y:=a)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  let _ :LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ s.carrier
  have op:IsOpen U:=isOpen_ball.preimage cont
  have connected:IsPathConnected C:=op.connectedComponentIn.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr center)
  obtain ⟨β,inside⟩:=connected.joinedIn p (mem_connectedComponentIn center) q reach
  have rescaled:ThinSlabVerticalDisk s.carrier Y V (R/(2*t)) 2:=by
    have h:=disk.positive_dilation (inv_pos.mpr positive)
    convert h using 1
    ring
  refine ⟨R,⟨rp,by linarith only [rb.2]⟩,V,pin,small reach,rescaled,β,?_⟩
  intro u
  refine ⟨small (inside u),?_⟩
  have bound:=mem_ball.mp (connectedComponentIn_subset U p (inside u))
  have norm:‖coordinateToEuclidean (Y (β u))‖=t⁻¹*dist (X (β u)) (X p):=by simp only [Y,X,map_smul,map_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr positive).le,dist_eq_norm]
  rw [norm,←div_eq_inv_mul,div_lt_iff₀ positive]
  nlinarith only [bound]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_nearby_remote_material_marks_of_large_separation_times_curvature_share_one_expanding_disk_and_admit_a_path_in_a_fixed_ball_in_their_separation_units
