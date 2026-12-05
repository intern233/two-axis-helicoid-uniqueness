import TwoAxisHelicoid.PaperAnAnchoredMultigraphExcludesEveryHighCurvatureCenterInItsIntermediateEquatorialCone
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- A change of scale and a moving translation are both allowed in the
spatial ball. The conclusion controls every material point of the
connected component through the actual center of the logarithmic chart. -/
theorem any_material_component_in_a_spatial_ball_meeting_the_middle_of_a_true_log_quarter_disk_and_missing_its_rim_is_contained_in_its_open_original_patch
    {s:PaperSurface}{a t:ℝ}(ap:0<a)(tp:0<t)(o y:E3){p:s.carrier}{ℓ L σ b:ℝ}{N:ℕ}
    (G:OriginalAnchoredBlowupGraph (fun q=>a • coordinateToEuclidean (s.position q)) (fun q=>a • s.position q) p ℓ L N σ b)
    (u:ℂ)(inside:closedBall u (1/4)⊆almostFlatLogRegion (ℓ/4) L G.α N){R:ℝ}:
    let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    let Z:=fun q:s.carrier=>t⁻¹ • (X q-o)
    dist (Z (G.Ψ u)) y+R≤(3/16:ℝ)*‖Complex.exp u‖/t →
    connectedComponentIn (Z ⁻¹' ball y R) (G.Ψ u) ⊆ G.Ψ '' ball u (1/4) := by
  intro X Z room
  let _ :T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let Y:=fun q:s.carrier=>a • s.position q
  have phys(q:s.carrier):X q=coordinateToEuclidean (Y q):=(map_smul _ _ _).symm
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp s.closedEmbedding
  have reg(q:s.carrier):RegularImmersionChart Y (chartAt ℂ q):=by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) ap 0
  have op:=G.isOpen_material_log_patch emb.isEmbedding reg isOpen_ball (ball_subset_closedBall.trans inside)
  have cont:=G.graph.continuous.mono inside
  let K:=G.Ψ '' closedBall u (1/4)
  let O:=G.Ψ '' ball u (1/4)
  let C:=connectedComponentIn (Z ⁻¹' ball y R) (G.Ψ u)
  have closed:IsClosed K:=((isCompact_closedBall _ _).image_of_continuousOn cont).isClosed
  have inc:O⊆K:=image_mono ball_subset_closedBall
  have away(w:ℂ)(edge:w∈sphere u (1/4)):R≤dist (Z (G.Ψ w)) y:=by
    have gap:=log_polar_quarter_circle_boundary_has_horizontal_gap u w (mem_sphere.mp edge)
    have pr:=orthogonal_frame_horizontal_distance_not_larger_than_spatial_distance G.T G.graph.orthogonal
      (Y (G.Ψ w)-Y p) (Y (G.Ψ u)-Y p)
    rw [G.graph.graph w (inside (sphere_subset_closedBall edge)),G.graph.graph u (inside (mem_closedBall_self (by norm_num:(0:ℝ)≤1/4)))] at pr
    have eq:dist (coordinateToEuclidean (Y (G.Ψ w)-Y p)) (coordinateToEuclidean (Y (G.Ψ u)-Y p))=dist (X (G.Ψ w)) (X (G.Ψ u)):=by
      rw [map_sub,map_sub,dist_sub_right,phys,phys]
    rw [eq] at pr
    change ‖Complex.exp w-Complex.exp u‖≤_ at pr
    have distZ(q v:s.carrier):dist (Z q) (Z v)=dist (X q) (X v)/t:=by
      dsimp only [Z];rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr tp).le,dist_sub_right,div_eq_inv_mul]
    have low:3/16*‖Complex.exp u‖/t≤dist (Z (G.Ψ w)) (Z (G.Ψ u)):=by rw [distZ];exact div_le_div_of_nonneg_right (gap.trans pr) tp.le
    linarith only [room,low,dist_triangle (Z (G.Ψ w)) y (Z (G.Ψ u)),dist_comm y (Z (G.Ψ u))]
  have dis:C∩(K∩Oᶜ)=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨c,⟨w,hw,rfl⟩,out⟩
    have edge:w∈sphere u (1/4):=mem_sphere.mpr (le_antisymm (mem_closedBall.mp hw) (le_of_not_gt (fun h=>out ⟨w,mem_ball.mpr h,rfl⟩)))
    exact (away w edge).not_gt (show dist (Z (G.Ψ w)) y<R from connectedComponentIn_subset (Z ⁻¹' ball y R) (G.Ψ u) c)
  have cov:C⊆K∪Oᶜ:=fun v _=>by by_cases h:v∈O;exact Or.inl (inc h);exact Or.inr h
  intro v hv
  have base:G.Ψ u∈C:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨v,hv⟩)
  have kill:C⊆K:=(isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn K Oᶜ closed op.isClosed_compl cov dis).resolve_right (fun outside=>outside base ⟨u,mem_ball_self (by norm_num),rfl⟩)
  by_contra out
  have bad:v∈C∩(K∩Oᶜ):=⟨hv,kill hv,out⟩
  rw [dis] at bad
  exact bad
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_material_component_in_a_spatial_ball_meeting_the_middle_of_a_true_log_quarter_disk_and_missing_its_rim_is_contained_in_its_open_original_patch
