import TwoAxisHelicoid.PaperLargeOriginalCurvatureTrapsEverySheetMeetingItsScaledBall
import Mathlib.Topology.Connected.LocallyPathConnected
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff Manifold
/-- All material samples near a nonzero true singularity can be joined
on the original surface without leaving the prescribed spatial ball.
No symmetry, choice of leaf, or a priori curvature rate is assumed. -/
theorem every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    {z:E3}(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun q=>a i • s.position q) p) :
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀ε>0,∃δ>0,∀ᶠ i in atTop,∀u v:s.carrier,X i u∈ball z δ → X i v∈ball z δ → JoinedIn ((X i) ⁻¹' ball z ε) u v:=by
  intro X ε ep
  let _:LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ s.carrier
  obtain ⟨P,pp,all⟩:=a_large_original_curvature_center_captures_every_sheet_meeting_the_smaller_ball
  obtain ⟨B,_,capture⟩:=all s
  let ρ:=min ε ‖z‖/(8*(P+1))
  have zn:=norm_pos_iff.mpr nz
  have rp:0<ρ:=div_pos (lt_min ep zn) (by positivity)
  have bound:ρ*(8*(P+1))=min ε ‖z‖:=div_mul_cancel₀ _ (by positivity)
  have rε:=bound.le.trans (min_le_left ε ‖z‖)
  have rz:=bound.le.trans (min_le_right ε ‖z‖)
  have small:∀ᶠ i in atTop,a i*B<‖z‖/4:=(show Tendsto (fun i=>a i*B) atTop (𝓝 0) by simpa only [zero_mul] using shr.mul_const B).eventually_lt_const (by positivity)
  obtain pts:=sing (ball z (ρ/4)) (ball_mem_nhds _ (by positivity)) (1/ρ)
  refine ⟨ρ/4,by positivity,?_⟩
  filter_upwards [pts,small] with i point tiny
  obtain ⟨p,pz,large⟩:=point
  change dist (X i p) z<ρ/4 at pz
  have zbound:‖z‖≤dist (X i p) z+‖X i p‖:=by simpa only [dist_zero_right,dist_comm z (X i p)] using dist_triangle z (X i p) 0
  have far:a i*B+P*ρ≤‖X i p‖:=by nlinarith only [zbound,tiny,pz,rz,mul_nonneg pp.le rp.le,rp]
  have curvature:1≤ρ*surfaceCurvatureScale (fun q=>a i • s.position q) p:=by
    have h:1<surfaceCurvatureScale (fun q=>a i • s.position q) p*ρ:=(div_lt_iff₀ rp).mp large
    linarith only [h,mul_comm ρ (surfaceCurvatureScale (fun q=>a i • s.position q) p)]
  let V:=(X i) ⁻¹' ball (X i p) (P*ρ)
  let C:=connectedComponentIn V p
  have cont:Continuous (X i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have op:IsOpen V:=isOpen_ball.preimage cont
  have pin:p∈V:=mem_ball_self (mul_pos pp rp)
  have pc:IsPathConnected C:=(op.connectedComponentIn.isConnected_iff_isPathConnected).mp (isConnected_connectedComponentIn_iff.mpr pin)
  have inc:C⊆(X i) ⁻¹' ball z ε:=by
    intro w hw
    have here:dist (X i w) (X i p)<P*ρ:=mem_ball.mp (connectedComponentIn_subset V p hw)
    apply mem_ball.mpr
    nlinarith only [dist_triangle (X i w) (X i p) z,here,pz,rε,mul_nonneg pp.le rp.le,rp]
  have covered(w:s.carrier)(ww:X i w∈ball z (ρ/4)):w∈C:=by
    apply capture (a i) (ap i) ρ rp p far curvature
    have d:=dist_triangle (X i w) z (X i p)
    rw [dist_comm z] at d
    linarith only [d,mem_ball.mp ww,pz,rp]
  intro u v pu pv
  exact (pc.joinedIn u (covered u pu) v (covered v pv)).mono inc
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball
