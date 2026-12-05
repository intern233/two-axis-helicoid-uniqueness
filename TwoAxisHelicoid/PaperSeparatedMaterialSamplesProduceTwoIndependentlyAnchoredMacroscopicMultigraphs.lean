import TwoAxisHelicoid.PaperOriginalCenteredEndDisksCarryTheirIntrinsicBlowupGraphsAtFixedOuterRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold

/-- At a nonzero original singularity, two sufficiently close samples
which are separated in material length force two actual macroscopic CM
graphs. Their outer radius is independent of the requested closeness,
curvature threshold and separation, while each inner circle is accessible
from its own sample. The two inner anchors remain physically path-separated. -/
theorem separated_original_samples_generate_two_independently_anchored_macroscopic_multigraphs
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      K<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    {N:ℕ}{σ:ℝ}(turns:3≤N)(slope:0<σ)(small:σ≤1/1000):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let Y:=fun i (q:s.carrier)=>a i • s.position q
    let κ:=fun i=>surfaceCurvatureScale (Y i)
    ∃L b c:ℝ,0<L ∧ 0<b ∧ 0<c ∧ ∀ε>0,∀D>0,∀K:ℝ,∃h>0,∀ᶠ i in atTop,∀p p':s.carrier,
      X i p∈ball z h → X i p'∈ball z h → ¬HasShortPhysicalPath (X i) p p' D →
      ∃q q':s.carrier,HasShortPhysicalPath (X i) p q ε ∧ HasShortPhysicalPath (X i) p' q' ε ∧
        K<κ i q ∧ K<κ i q' ∧ 0<κ i q ∧ 0<κ i q' ∧
        Nonempty (OriginalAnchoredBlowupGraph (X i) (Y i) q (c/κ i q) L N σ b) ∧
        Nonempty (OriginalAnchoredBlowupGraph (X i) (Y i) q' (c/κ i q') L N σ b) ∧
        ∀u v:s.carrier,HasShortPhysicalPath (X i) q u (3*(c/κ i q)) →
          HasShortPhysicalPath (X i) q' v (3*(c/κ i q')) → ¬HasShortPhysicalPath (X i) u v (D/8):=by
  intro X Y κ
  obtain ⟨c,d,b,c1,d8,bp,graphs⟩:=original_centered_surface_disks_have_anchored_graphs_of_their_intrinsic_centers turns slope small
  obtain ⟨B,Bp,build⟩:=graphs s
  let R:=‖z‖/20
  have rp:0<R:=div_pos (norm_pos_iff.mpr nz) (by norm_num)
  have cp:=zero_lt_one.trans_le c1
  have dp:0<d:=by linarith
  refine ⟨R/(2*d),b,c,div_pos rp (by positivity),bp,cp,?_⟩
  intro ε ep D Dp K
  let J:=max K (4*d*c/R)
  obtain ⟨h,hp,cores⟩:=separated_raw_samples_force_two_genuine_disjoint_controlled_blowup_cores s ap shr z nz sing
    (min ε R) (lt_min ep rp) D Dp (9*c) (by positivity) J
  have far:∀ᶠ i in atTop,a i*B<R:=by
    apply (tendsto_order.mp (show Tendsto (fun i=>a i*B) atTop (𝓝 0) by simpa using shr.mul_const B)).2 _ rp
  refine ⟨min h R,lt_min hp rp,?_⟩
  filter_upwards [cores,far] with i point core
  intro p p' pn pn' sep
  obtain ⟨q,q',pq,pq',qk,qk',qp,qp',ctrl,ctrl',different⟩:=point p p'
    (ball_subset_ball (min_le_left _ _) pn) (ball_subset_ball (min_le_left _ _) pn') sep
  have graph(w v:s.carrier)(near:X i w∈ball z (min h R))(path:HasShortPhysicalPath (X i) w v (min ε R))
      (large:J<κ i v)(kpos:0<κ i v)(cap:∀y:s.carrier,HasShortPhysicalPath (X i) v y (9*c/κ i v) → κ i y≤2*κ i v):
      Nonempty (OriginalAnchoredBlowupGraph (X i) (Y i) v (c/κ i v) (R/(2*d)) N σ b):=by
    have hw:dist (X i w) z<R:=(mem_ball.mp near).trans_le (min_le_right _ _)
    have hv:dist (X i v) z<2*R:=by linarith [dist_triangle (X i v) (X i w) z,path.dist_le.trans (min_le_right ε R)]
    have hz:‖z‖≤dist (X i v) z+‖X i v‖:=by simpa only [dist_zero_right,dist_comm z (X i v)] using dist_triangle z (X i v) 0
    have far':a i*B+5*R≤‖X i v‖:=by dsimp [R] at *;linarith
    have fit:4*d*(c/κ i v)<R:=by
      rw [←mul_div_assoc,div_lt_iff₀ kpos]
      have e:=(div_lt_iff₀ rp).mp ((le_max_right K (4*d*c/R)).trans_lt large)
      linarith
    exact build (a i) (ap i) R rp v far' kpos fit (by
      intro y py;exact cap y (by rwa [mul_div_assoc]))
  refine ⟨q,q',pq.mono (min_le_left _ _),pq'.mono (min_le_left _ _),(le_max_left _ _).trans_lt qk,
    (le_max_left _ _).trans_lt qk',qp,qp',graph p q pn pq qk qp ctrl,graph p' q' pn' pq' qk' qp' ctrl',?_⟩
  intro u v qu qv
  exact different u v (qu.mono (by rw [mul_div_assoc];nlinarith [div_pos cp qp]))
    (qv.mono (by rw [mul_div_assoc];nlinarith [div_pos cp qp']))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.separated_original_samples_generate_two_independently_anchored_macroscopic_multigraphs

