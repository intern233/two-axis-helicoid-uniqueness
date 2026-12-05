import TwoAxisHelicoid.PaperEachIntermediateHorizontalDirectionHasAFullMaterialLogWindow
import TwoAxisHelicoid.PaperLargeOriginalCurvatureTrapsEverySheetMeetingItsScaledBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

private theorem vertical_difference_norm_in_rotated_frame (v:Fin 3→ℝ)(t:ℂ)(u:ℂ→ℝ)
    (horizontal:exp t=spatialGraphProjection 0 1 v):
    ‖coordinateToEuclidean (logarithmicGraph u t-v)‖=|u t-v 2|:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [norm_coord_sq,sq_abs]
  have r:(exp t).re=v 0:=congrArg Complex.re horizontal
  have i:(exp t).im=v 1:=congrArg Complex.im horizontal
  change ((exp t).re-v 0)^2+((exp t).im-v 1)^2+(u t-v 2)^2=(u t-v 2)^2
  rw [r,i];ring

/-- An anchored macroscopic CM graph excludes large curvature throughout
a cone about its frame plane, on every scale between its inner and outer
radii. The second point may belong to any part of the original surface. -/
theorem a_macroscopic_anchored_graph_excludes_high_original_curvature_in_its_intermediate_equatorial_cone :
    ∃δ Q:ℝ,0<δ ∧ δ≤1/16 ∧ 0<Q ∧ ∀s:PaperSurface,∃B>0,∀a>0,∀q p:s.carrier,
    let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
    let Y:=fun w:s.carrier=>a • s.position w
    ∀{ℓ L σ b:ℝ}{N:ℕ}(G:OriginalAnchoredBlowupGraph X Y q ℓ L N σ b),
      let v:=G.T (Y p-Y q)
      let r:=‖spatialGraphProjection 0 1 v‖
      2≤N → 0<ℓ → 0≤σ → σ≤1 → ℓ≤r → 2*r<L →
      3*ℓ+σ*(2*Real.pi*(N:ℝ)*ℓ+r)+|v 2|<δ*r →
      a*B+Q*r≤‖X p‖ → δ*r*surfaceCurvatureScale Y p<1:=by
  obtain ⟨P,pp,cap⟩:=a_large_original_curvature_center_captures_every_sheet_meeting_the_smaller_ball
  let δ:=min (1/16:ℝ) (1/(16*(P+1)))
  have dp:0<δ:=lt_min (by norm_num) (by positivity)
  have dsmall:δ≤1/16:=min_le_left _ _
  have pδ:P*δ≤1/16:=by
    have e:=(le_div_iff₀ (by positivity:0<16*(P+1))).mp (min_le_right (1/16:ℝ) (1/(16*(P+1))))
    change δ*(16*(P+1))≤1 at e
    nlinarith
  refine ⟨δ,P*δ,dp,dsmall,mul_pos pp dp,?_⟩
  intro s
  obtain ⟨B,bp,use⟩:=cap s
  refine ⟨B,bp,?_⟩
  intro a ap q p X Y ℓ L σ b N G v r turns lp sn s1 inner outer height room
  have rp:0<r:=lp.trans_le inner
  let ζ:=spatialGraphProjection 0 1 v
  obtain ⟨t,proj,re,window,radial⟩:=every_intermediate_horizontal_point_has_an_interior_log_quarter_disk
    (α:=G.α) lp turns ζ inner outer
  have tin:t∈almostFlatLogRegion (ℓ/4) L G.α N:=window (mem_closedBall_self (by norm_num:(0:ℝ)≤1/4))
  have phys(w:s.carrier):X w=coordinateToEuclidean (Y w):=(map_smul _ _ _).symm
  have transformed(w:s.carrier):G.T (Y w-Y p)=G.T (Y w-Y q)-v:=by
    dsimp only [v];rw [←map_sub];congr 1;abel
  have move(w:ℂ)(wm:w∈almostFlatLogRegion (ℓ/4) L G.α N):
      dist (X (G.Ψ w)) (X p)=‖coordinateToEuclidean (logarithmicGraph G.u w-v)‖:=by
    rw [phys,phys,dist_eq_norm,←map_sub,←orthogonal_coord_norm_eq G.graph.orthogonal (Y (G.Ψ w)-Y p),
      transformed,G.graph.graph w wm]
  have et:Real.exp t.re=r:=by rw [re,Real.exp_log rp]
  have high:=G.height_le_of_inner_anchor phys lp (by linarith) sn tin (re ▸ Real.log_le_log lp inner)
  rw [et] at high
  have hit:dist (X (G.Ψ t)) (X p)<δ*r:=by
    rw [move t tin,vertical_difference_norm_in_rotated_frame v t G.u proj]
    linarith [abs_sub (G.u t) (v 2)]
  by_contra! large
  have same:=use a ap (δ*r) (mul_pos dp rp) p (by simpa only [mul_assoc] using room) large (G.Ψ t) hit
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp s.closedEmbedding
  have reg(w:s.carrier):RegularImmersionChart Y (chartAt ℂ w):=by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) ap 0
  have trapped:=connected_material_component_meeting_a_graph_patch_is_trapped X G.Ψ
    (p:=p) (e:=t) (R:=1/4) (b:=P*(δ*r)) (by positivity) (G.graph.continuous.mono window)
    (G.isOpen_material_log_patch emb.isEmbedding reg isOpen_ball (ball_subset_closedBall.trans window))
    (⟨t,mem_ball_self (by norm_num),same⟩) (by
      intro w ew
      have wm:=window (sphere_subset_closedBall ew)
      have gap:=log_polar_quarter_circle_boundary_has_horizontal_gap t w (mem_sphere.mp ew)
      have pr:=orthogonal_frame_horizontal_distance_not_larger_than_spatial_distance G.T G.graph.orthogonal
        (Y (G.Ψ w)-Y q) (Y p-Y q)
      rw [G.graph.graph w wm] at pr
      change ‖exp w-ζ‖≤_ at pr
      rw [←proj] at pr
      have fd:dist (coordinateToEuclidean (Y (G.Ψ w)-Y q)) (coordinateToEuclidean (Y p-Y q))=dist (X (G.Ψ w)) (X p):=by rw [map_sub,map_sub,dist_sub_right,phys,phys]
      rw [fd] at pr
      have dr:=gap.trans pr
      rw [proj] at dr
      change (3/16:ℝ)*r≤_ at dr
      nlinarith [mul_le_mul_of_nonneg_right pδ rp.le])
  obtain ⟨w,wm,wp⟩:=trapped
  have edge:=G.graph.curvature w (window (ball_subset_closedBall wm))
  rw [wp] at edge
  have rad:=radial w (ball_subset_closedBall wm)
  change r/2≤Real.exp w.re at rad
  have K:0≤ surfaceCurvatureScale Y p:=by by_contra! neg;nlinarith [mul_neg_of_pos_of_neg (mul_pos dp rp) neg]
  have sq:1≤Real.sqrt 2:=by nlinarith [Real.sq_sqrt (by norm_num:0≤(2:ℝ)),Real.sqrt_nonneg 2]
  have e:(surfaceCurvatureScale Y p)*(r/2)≤σ:=
    (mul_le_mul_of_nonneg_left rad K).trans ((mul_le_mul_of_nonneg_right
      (show surfaceCurvatureScale Y p≤Real.sqrt 2*surfaceCurvatureScale Y p by nlinarith [mul_le_mul_of_nonneg_right sq K]) (Real.exp_pos _).le).trans edge)
  nlinarith [mul_le_mul_of_nonneg_right dsmall (mul_nonneg rp.le K)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_macroscopic_anchored_graph_excludes_high_original_curvature_in_its_intermediate_equatorial_cone

