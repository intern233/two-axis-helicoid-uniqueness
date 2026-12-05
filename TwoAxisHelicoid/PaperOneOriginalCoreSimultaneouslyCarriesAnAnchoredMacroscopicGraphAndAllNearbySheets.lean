import TwoAxisHelicoid.PaperOriginalCenteredEndDisksCarryTheirIntrinsicBlowupGraphsAtFixedOuterRadius
import TwoAxisHelicoid.PaperAllSheetsInAnyMultipleOfTheSelectedOriginalCurvatureLengthAdmitShortPaths
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold

/-- The same selected center close in material length to the prescribed
original sample simultaneously carries its own macroscopic anchored CM graph
and captures every sheet in an arbitrary prescribed curvature window. -/
theorem the_same_materially_selected_core_carries_an_anchored_graph_and_captures_all_sheets
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      K<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    {N:ℕ}{σ:ℝ}(turns:3≤N)(slope:0<σ)(small:σ≤1/1000):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let Y:=fun i (q:s.carrier)=>a i • s.position q
    let κ:=fun i=>surfaceCurvatureScale (Y i)
    ∃L b c:ℝ,0<L ∧ 0<b ∧ 0<c ∧ ∀T>0,∃C>0,∀ε>0,∀K:ℝ,∃h>0,∀ᶠ i in atTop,∀p:s.carrier,
      X i p∈ball z h → ∃q:s.carrier,HasShortPhysicalPath (X i) p q ε ∧ K<κ i q ∧ 0<κ i q ∧
        Nonempty (OriginalAnchoredBlowupGraph (X i) (Y i) q (c/κ i q) L N σ b) ∧
        ∀w:s.carrier,dist (X i w) (X i q)<T/κ i q →
          HasShortPhysicalPath (X i) q w (C/κ i q) ∧ κ i w≤2*κ i q:=by
  intro X Y κ
  obtain ⟨c,d,b,c1,d8,bp,graphs⟩:=original_centered_surface_disks_have_anchored_graphs_of_their_intrinsic_centers turns slope small
  obtain ⟨B,bp',build⟩:=graphs s
  let R:=‖z‖/20
  have rp:0<R:=div_pos (norm_pos_iff.mpr nz) (by norm_num)
  have cp:=zero_lt_one.trans_le c1
  have dp:0<d:=by linarith
  refine ⟨R/(2*d),b,c,div_pos rp (by positivity),bp,cp,?_⟩
  intro T tp
  obtain ⟨C,J,cpos,jpos,all⟩:=all_original_sheets_in_any_multiple_of_a_controlled_curvature_length_have_short_paths T tp
  obtain ⟨B',bp'',capture⟩:=all s
  refine ⟨C,cpos,?_⟩
  intro ε ep K
  let H:=max (9*c) (C+1)
  let M:=max (max K (4*d*c/R)) (J/R)
  have hp:0<H:=(by positivity:0<9*c).trans_le (le_max_left _ _)
  obtain ⟨h,hh,cores⟩:=every_genuine_sample_near_a_nonzero_raw_singularity_has_an_intrinsically_controlled_blowup_pair s ap shr z nz sing
    (min ε R) (lt_min ep rp) H hp M
  have far:∀ᶠ i in atTop,a i*max B B'<R:=(tendsto_order.mp (show Tendsto (fun i=>a i*max B B') atTop (𝓝 0) by simpa using shr.mul_const (max B B'))).2 _ rp
  refine ⟨min h R,lt_min hh rp,?_⟩
  filter_upwards [cores,far] with i gen ai
  intro p pn
  obtain ⟨q,pq,qk,qp,ctrl⟩:=gen p (ball_subset_ball (min_le_left _ _) pn)
  have point:dist (X i p) z<R:=(mem_ball.mp pn).trans_le (min_le_right _ _)
  have qdist:dist (X i q) z<2*R:=by linarith [dist_triangle (X i q) (X i p) z,pq.dist_le.trans (min_le_right ε R)]
  have size:J/κ i q<R:=by
    apply (div_lt_iff₀ qp).mpr
    have h:=(div_lt_iff₀ rp).mp ((le_max_right (max K (4*d*c/R)) (J/R)).trans_lt qk)
    linarith
  have zcap:‖z‖≤dist (X i q) z+‖X i q‖:=by simpa only [dist_zero_right,dist_comm z (X i q)] using dist_triangle z (X i q) 0
  have farB:a i*B≤a i*max B B':=mul_le_mul_of_nonneg_left (le_max_left _ _) (ap i).le
  have farB':a i*B'≤a i*max B B':=mul_le_mul_of_nonneg_left (le_max_right _ _) (ap i).le
  have free:a i*B'+J/κ i q≤‖X i q‖:=by dsimp [R] at *;linarith
  have room:a i*B+5*R≤‖X i q‖:=by dsimp [R] at *;linarith
  have fit:4*d*(c/κ i q)<R:=by
    rw [←mul_div_assoc,div_lt_iff₀ qp]
    have h:=(div_lt_iff₀ rp).mp (((le_max_right K (4*d*c/R)).trans (le_max_left _ (J/R))).trans_lt qk)
    linarith
  have left:9*(c/κ i q)≤H/κ i q:=by rw [←mul_div_assoc];exact div_le_div_of_nonneg_right (le_max_left _ _) qp.le
  have right:(C+1)/κ i q≤H/κ i q:=div_le_div_of_nonneg_right (le_max_right _ _) qp.le
  exact ⟨q,pq.mono (min_le_left _ _),((le_max_left K _).trans (le_max_left _ _)).trans_lt qk,qp,
    build (a i) (ap i) R rp q room qp fit (fun w path=>ctrl w (path.mono left)),
    capture (a i) (ap i) q qp free (fun w path=>ctrl w (path.mono right))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_same_materially_selected_core_carries_an_anchored_graph_and_captures_all_sheets

