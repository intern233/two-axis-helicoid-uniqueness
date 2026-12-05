import TwoAxisHelicoid.PaperActualCurvatureConcentrationsInAnyMovingSecondaryZoomFormAClosedSetAndEachAdmitsNormalizedConvergingOriginalCoresWithGrowingSelfControlledIntrinsicWindowsOnTheSameFilter
import TwoAxisHelicoid.PaperTwoNearbyRemoteOriginalCurvatureMarksBelongToOneExpandingTrueEmbeddedDiskInTheirSeparationUnitsAndAreJoinedInOneFixedNormalizedSpatialBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Curvature concentration tested on the indicated sequence of actual
material domains with their original centered immersion. -/
def ActualDiskCurvatureConcentrations (s:PaperSurface)(Y:ℕ→s.carrier→Fin 3→ℝ)(V:ℕ→Set s.carrier)(l:Filter ℕ):Set E3:=
  {x:E3|∀ε>0,∀H:ℝ,∀ᶠ i in l,∃q∈V i,dist (coordinateToEuclidean (Y i q)) x<ε ∧ H<surfaceCurvatureScale (Y i) q}

theorem every_expanding_true_embedded_disk_through_a_secondary_concentration_core_captures_all_original_sheets_on_bounded_normalized_sets_and_has_exactly_the_full_secondary_curvature_concentration_set
    (s:PaperSurface){a t R:ℕ→ℝ}{lo:ℕ→s.carrier}{V:ℕ→Set s.carrier}{l:Filter ℕ}
    (ap:∀i,0<a i)(az:Tendsto a l (𝓝 0))(tp:∀ᶠ i in l,0<t i)(tz:Tendsto t l (𝓝 0))(grow:Tendsto R l atTop):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let o:=fun i=>X i (lo i)
    let Y:=fun i (q:s.carrier)=>(t i)⁻¹ • (a i • s.position q-a i • s.position (lo i))
    Tendsto (fun i=>‖o i‖) l (𝓝 1)→Tendsto (fun i=>surfaceCurvatureScale (Y i) (lo i)) l atTop→
    (∀ᶠ i in l,lo i∈V i ∧ ThinSlabVerticalDisk s.carrier (Y i) (V i) (R i) 2)→
    (∀M:ℝ,∀ᶠ i in l,∀q:s.carrier,‖coordinateToEuclidean (Y i q)‖≤M→q∈V i) ∧
    ActualDiskCurvatureConcentrations s Y V l=ActualSecondaryCurvatureConcentrations s a t o l := by
  intro X o Y location high disks
  obtain ⟨P,pp,all⟩:=a_large_original_curvature_center_captures_every_sheet_meeting_the_smaller_ball
  obtain ⟨B,_,trap⟩:=all s
  let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
  have scale(i:ℕ)(q:s.carrier):coordinateToEuclidean (Y i q)=(t i)⁻¹ • (X i q-o i):=by simp only [Y,X,o,map_smul,map_sub]
  have cur(i:ℕ)(q:s.carrier)(pos:0<t i):surfaceCurvatureScale (Y i) q=t i*κ i q:=by
    have eq:=paper_recentered_dilation_curvature s (ap i) (inv_pos.mpr pos) (o i) q
    simpa only [Y,X,o,map_smul,show surfaceCartesianEquiv (coordinateToEuclidean (s.position (lo i)))=s.position (lo i) from rfl,div_eq_mul_inv,inv_inv,mul_comm (t i),κ] using eq
  have complete(M:ℝ):∀ᶠ i in l,∀q:s.carrier,‖coordinateToEuclidean (Y i q)‖≤M→q∈V i:=by
    let H:=|M|+2
    have h1:1≤H:=by dsimp only [H];linarith only [abs_nonneg M]
    have hp:0<H:=zero_lt_one.trans_le h1
    have lim:Tendsto (fun i=>a i*B+(P*H)*t i) l (𝓝 0):=by simpa only [zero_mul,mul_zero,zero_add] using (az.mul_const B).add (tz.const_mul (P*H))
    filter_upwards [disks,tp,lim.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),location.eventually_const_lt (show (1:ℝ)/2<1 by norm_num),grow.eventually_ge_atTop (P*H),high.eventually_ge_atTop 1] with i data pos small big rad large
    have far:a i*B+P*(H*t i)≤‖o i‖:=by linarith only [mul_assoc P H (t i),small,big]
    have power:1≤(H*t i)*κ i (lo i):=by
      rw [cur i _ pos] at large
      nlinarith only [mul_le_mul_of_nonneg_left large hp.le,h1]
    let U:=(X i) ⁻¹' ball (o i) (P*(H*t i))
    let C:=connectedComponentIn U (lo i)
    have norm(q:s.carrier):‖coordinateToEuclidean (Y i q)‖=dist (X i q) (o i)/t i:=by rw [scale,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,←dist_eq_norm,div_eq_inv_mul]
    have center:lo i∈C:=mem_connectedComponentIn (mem_ball_self (mul_pos pp (mul_pos hp pos)))
    intro q nearby
    have less:dist (X i q) (o i)<H*t i:=by
      rw [norm,div_le_iff₀ pos] at nearby
      have mh:M<H:=by dsimp only [H];linarith only [le_abs_self M]
      exact nearby.trans_lt (mul_lt_mul_of_pos_right mh pos)
    have qc:q∈C:=trap (a i) (ap i) (H*t i) (mul_pos hp pos) (lo i) far power q less
    by_contra away
    have cover:C⊆closure (V i) ∪ (V i)ᶜ:=fun y _=>by by_cases hy:y∈V i;exact Or.inl (subset_closure hy);exact Or.inr hy
    obtain ⟨z,zc,zcl,zout⟩:=isPreconnected_closed_iff.mp ((show IsPreconnected C from isPreconnected_connectedComponentIn)) (closure (V i)) (V i)ᶜ isClosed_closure data.2.openV.isClosed_compl cover ⟨lo i,center,subset_closure data.1⟩ ⟨q,qc,away⟩
    apply zout
    apply data.2.mem_V_of_mem_closure_of_dist_lt zcl
    rw [dist_zero_right,norm,div_lt_iff₀ pos]
    have here:=mem_ball.mp (connectedComponentIn_subset U (lo i) zc)
    nlinarith only [here,mul_le_mul_of_nonneg_right rad pos.le,mul_pos (mul_pos pp hp) pos]
  refine ⟨complete,Set.ext (fun x=>⟨?_,?_⟩)⟩
  · intro hd ε ep H
    filter_upwards [hd ε ep H,tp] with i ⟨q,_,near,large⟩ pos
    rw [scale] at near
    rw [cur i q pos] at large
    exact ⟨q,near,large⟩
  · intro hd ε ep H
    filter_upwards [hd ε ep H,tp,complete (‖x‖+ε)] with i ⟨q,near,large⟩ pos cap
    rw [←scale i q] at near
    rw [←cur i q pos] at large
    refine ⟨q,cap q ?_,near,large⟩
    have tri:=dist_triangle (coordinateToEuclidean (Y i q)) x 0
    rw [dist_zero_right,dist_zero_right] at tri
    linarith only [tri,near]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_expanding_true_embedded_disk_through_a_secondary_concentration_core_captures_all_original_sheets_on_bounded_normalized_sets_and_has_exactly_the_full_secondary_curvature_concentration_set
