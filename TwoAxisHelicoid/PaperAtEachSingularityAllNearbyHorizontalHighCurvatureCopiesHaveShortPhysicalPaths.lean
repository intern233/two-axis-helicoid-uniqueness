import TwoAxisHelicoid.PaperNearlyHorizontalNearbyCopiesOfTheSameCurvatureCannotEscapeTheSelectedCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold
/-- At each marked sample near a true singularity we select its own
macroscopic graph. Every nearby point of at least the center curvature
in the indicated equatorial cone joins the center by an arbitrarily short
physical path. Both the spatial window and angular aperture are fixed. -/
theorem marked_raw_samples_have_cores_joined_to_all_their_equatorial_high_curvature_copies :
    ∃η>0,η≤1/64 ∧ ∀(s:PaperSurface){a:ℕ→ℝ},(∀i,0<a i)→Tendsto a atTop (𝓝 0)→
    ∀z:E3,z≠0→
    (∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      K<surfaceCurvatureScale (fun p=>a i • s.position p) q) →
    ∀{N:ℕ}{σ:ℝ},3≤N→0<σ→σ≤1/1000→σ≤η →
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let Y:=fun i (q:s.carrier)=>a i • s.position q
    let κ:=fun i=>surfaceCurvatureScale (Y i)
    ∃L b c γ:ℝ,0<L ∧ 0<b ∧ 0<c ∧ 0<γ ∧ ∀ε>0,∀K:ℝ,∃h>0,∀ᶠ i in atTop,∀p:s.carrier,
      X i p∈ball z h → ∃q:s.carrier,∃G:OriginalAnchoredBlowupGraph (X i) (Y i) q (c/κ i q) L N σ b,
        HasShortPhysicalPath (X i) p q ε ∧ K<κ i q ∧ 0<κ i q ∧
        ∀w:s.carrier,κ i q≤κ i w → dist (X i w) (X i q)<γ →
          |(G.T (Y i w-Y i q)) 2|≤η*dist (X i w) (X i q) →
          HasShortPhysicalPath (X i) q w ε:=by
  obtain ⟨η,Q,ep,es,Qp,all⟩:=every_high_curvature_copy_on_a_nearly_horizontal_chord_lies_in_the_central_curvature_window
  refine ⟨η,ep,es,?_⟩
  intro s a ap shr z nz sing N σ N3 sp sm se X Y κ
  obtain ⟨B,Bp,horizontal⟩:=all s
  obtain ⟨L,b,c,lp,bp,cp,cores⟩:=the_same_materially_selected_core_carries_an_anchored_graph_and_captures_all_sheets
    s ap shr z nz sing N3 sp sm
  obtain ⟨T,tp,box⟩:=horizontal (N:=N) (by omega) c cp
  obtain ⟨C,Cp,select⟩:=cores T tp
  let R:=‖z‖/16
  have rp:0<R:=div_pos (norm_pos_iff.mpr nz) (by norm_num)
  let γ:=min (L/4) (min R (R/Q))
  have gp:0<γ:=lt_min (by positivity) (lt_min rp (div_pos rp Qp))
  have gR:γ≤R:=(min_le_right _ _).trans (min_le_left _ _)
  have gQ:Q*γ≤R:=by have e:=(le_div_iff₀ Qp).mp ((min_le_right (L/4) (min R (R/Q))).trans (min_le_right _ _));linarith
  refine ⟨L,b,c,γ,lp,bp,cp,gp,?_⟩
  intro ε ep' K
  obtain ⟨h,hp,ev⟩:=select (min ε R) (lt_min ep' rp) (max K (C/ε))
  have small:∀ᶠ i in atTop,a i*B<R:=(tendsto_order.mp (show Tendsto (fun i=>a i*B) atTop (𝓝 0) by simpa using shr.mul_const B)).2 _ rp
  refine ⟨min h R,lt_min hp rp,?_⟩
  filter_upwards [ev,small] with i gen ai
  intro p pn
  obtain ⟨q,pq,large,pos,⟨G⟩,capture⟩:=gen p (ball_subset_ball (min_le_left _ _) pn)
  refine ⟨q,G,pq.mono (min_le_left _ _),(le_max_left _ _).trans_lt large,pos,?_⟩
  intro w bigger near angle
  have nearP:dist (X i p) z<R:=(mem_ball.mp pn).trans_le (min_le_right _ _)
  have nearQ:dist (X i q) z<2*R:=by linarith [dist_triangle (X i q) (X i p) z,pq.dist_le.trans (min_le_right ε R)]
  have nearW:dist (X i w) z<3*R:=by linarith [dist_triangle (X i w) (X i q) z]
  have lower:‖z‖≤dist (X i w) z+‖X i w‖:=by simpa only [dist_zero_right,dist_comm z (X i w)] using dist_triangle z (X i w) 0
  have enough:a i*B+Q*dist (X i w) (X i q)≤‖X i w‖:=by
    have ud:Q*dist (X i w) (X i q)≤R:=(mul_le_mul_of_nonneg_left near.le Qp.le).trans gQ
    dsimp [R] at *;linarith
  have width:2*dist (X i w) (X i q)<L:=by linarith [min_le_left (L/4) (min R (R/Q))]
  have clos:=box (a i) (ap i) q w G pos bigger sp.le se width angle enough
  have cost:C/κ i q≤ε:=by
    apply (div_le_iff₀ pos).mpr
    have h:=(div_lt_iff₀ ep').mp ((le_max_right K (C/ε)).trans_lt large)
    linarith
  exact (capture w clos).1.mono cost
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.marked_raw_samples_have_cores_joined_to_all_their_equatorial_high_curvature_copies

