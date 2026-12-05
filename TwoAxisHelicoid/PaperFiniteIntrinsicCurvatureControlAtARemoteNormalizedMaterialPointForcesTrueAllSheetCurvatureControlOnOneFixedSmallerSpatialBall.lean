import TwoAxisHelicoid.PaperScaledOriginalIntrinsicCurvatureControlTrapsTheWholeConnectedSubball
import TwoAxisHelicoid.PaperLargeOriginalCurvatureTrapsEverySheetMeetingItsScaledBall
set_option maxHeartbeats 600000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- At any finite, intrinsically controlled material point remote from
the genus, a second sheet of very large curvature would capture that
point inside its own small component. This gives a spatial bound for
all original material on a smaller ball of definite radius. -/
theorem finite_intrinsic_curvature_control_at_a_remote_original_material_point_gives_actual_all_sheet_curvature_control_on_a_fixed_smaller_spatial_ball {A:ℝ}(Ap:0<A):
    ∃β>0,∃H>0,∃J>0,∀s:PaperSurface,∃B>0,∀b>0,∀p:s.carrier,
    let X:=fun u:s.carrier=>b • coordinateToEuclidean (s.position u)
    let κ:=surfaceCurvatureScale (fun v=>b • s.position v)
    b*B+J≤‖X p‖→(∀u:s.carrier,HasShortPhysicalPath X p u A→κ u≤2)→
    ∀u:s.carrier,dist (X u) (X p)≤β→κ u≤H := by
  obtain ⟨δ,dp,_,trap⟩:=scaled_original_intrinsic_curvature_control_traps_a_uniform_small_component
  obtain ⟨P,pp,all⟩:=a_large_original_curvature_center_captures_every_sheet_meeting_the_smaller_ball
  let E:=max 1 (2/A)
  have one:1≤E:=le_max_left _ _
  have Ep:0<E:=zero_lt_one.trans_le one
  have large:2≤E*A:=(div_le_iff₀ Ap).mp (le_max_right _ _)
  let r:=E⁻¹/4*δ
  have rp:0<r:=by dsimp only [r];positivity
  let β:=r/(2*P+2)
  have bp:0<β:=by dsimp only [β];positivity
  have eq:β*(2*P+2)=r:=div_mul_cancel₀ _ (by positivity : (2*P+2:ℝ)≠0)
  let J:=(2*P+1)*β
  have jp:0<J:=by dsimp only [J];positivity
  let H:=max (2*E) (1/(2*β))
  have hp:0<H:=(mul_pos (by norm_num) Ep).trans_le (le_max_left _ _)
  refine ⟨β,bp,H,hp,J,jp,?_⟩
  intro s
  obtain ⟨B,Bp,catchAll⟩:=all s
  refine ⟨B,Bp,?_⟩
  intro b scale p X κ remote control u near
  by_contra! high
  have factor:1≤2*β*κ u:=by
    have h:=((div_le_iff₀ (show 0<2*β by positivity)).mp ((le_max_right _ _).trans high.le))
    linarith only [h,mul_comm (κ u) (2*β)]
  have room:b*B+P*(2*β)≤‖X u‖:=by
    have tri:=norm_le_norm_add_norm_sub (X u) (X p)
    rw [←dist_eq_norm] at tri
    dsimp only [J] at remote
    linarith only [remote,near,tri,show P*(2*β)=(2*P)*β by ring,show (2*P+1)*β=(2*P)*β+β by ring]
  have pin:=catchAll b scale (2*β) (by positivity) u room factor p (by rw [dist_comm];linarith only [near,bp])
  have sub:X ⁻¹' ball (X u) (P*(2*β)) ⊆ X ⁻¹' ball (X p) r:=by
    intro v hv
    change dist (X v) (X u)<P*(2*β) at hv
    change dist (X v) (X p)<r
    have tri:=dist_triangle (X v) (X u) (X p)
    nlinarith only [tri,hv,near,eq,bp]
  have ain:u∈connectedComponentIn (X ⁻¹' ball (X p) r) p:=by
    apply connectedComponentIn_mono p sub
    rw [←connectedComponentIn_eq pin]
    apply mem_connectedComponentIn
    change dist (X u) (X u)<P*(2*β)
    rw [dist_self];positivity
  have fit:2*E⁻¹≤A:=by rw [←div_eq_mul_inv,div_le_iff₀ Ep];linarith only [large,mul_comm E A]
  have bound:=trap s p b E E⁻¹ scale Ep (inv_pos.mpr Ep) (by rw [mul_inv_cancel₀ Ep.ne']) (fun v short=> (control v (short.mono fit)).trans (by linarith only [one])) u ain
  exact (not_lt_of_ge (bound.2.trans (le_max_left _ _))) high
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_intrinsic_curvature_control_at_a_remote_original_material_point_gives_actual_all_sheet_curvature_control_on_a_fixed_smaller_spatial_ball
