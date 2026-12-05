import TwoAxisHelicoid.PaperEveryNonzeroOriginalCurvatureSingularityHasQuantitativePhysicalMaterialOnBothSidesOfEveryPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- A single high-curvature sample outside the compact core gives a
two-sided height witness at the stated radius, uniformly in the center
and the scale. -/
theorem a_high_curvature_mark_in_a_core_free_physical_window_forces_a_quantitative_original_point_on_each_prescribed_side_at_the_same_scale
    (s:PaperSurface):∃B>0,∀a>0,∀o:E3,∀(n:E3),‖n‖=1 → ∀r>0,
      let X:=coordinateToEuclidean ∘ s.position
      let ζ:=min 1 paper_unconditional_one_sided_disk_estimate.choose
      let α:=ζ*r/8
      a*B+16*r≤‖o‖ →
      (∃p:s.carrier,dist (a • X p) o<α/4 ∧ r⁻¹<surfaceCurvatureScale (fun q=>a • s.position q) p) →
      ∃q:s.carrier,a • X q∈ball o (16*r) ∧ α/2≤ inner ℝ (a • X q-o) n := by
  obtain ⟨B,bp,cuts⟩:=paper_dilated_transverse_disk_cuts_in_every_window s
  refine ⟨B,bp,?_⟩
  intro a ap o n un r rp X ζ α clear curve
  let cm:=paper_unconditional_one_sided_disk_estimate
  have ep:0<cm.choose:=cm.choose_spec.1
  have positive:0<ζ:=lt_min zero_lt_one ep
  have hp:0<α:=by dsimp [α];positivity
  have hr:α≤r/8:=by dsimp [α];linarith only [mul_le_mul_of_nonneg_right (show ζ≤1 from min_le_left _ _) rp.le]
  have he:α≤cm.choose*r/8:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (show ζ≤cm.choose from min_le_right _ _) rp.le) (by norm_num)
  let c:=o+α • n
  have gap:dist c o=α:=by simp only [c,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp.le,un,mul_one]
  obtain ⟨p,near0,high⟩:=curve
  by_contra! control
  let Y:=fun q=>a • s.position q
  let Z:=coordinateToEuclidean ∘ Y
  have coord:Z=fun w=>a • X w:=funext (fun w=>map_smul _ _ _)
  have distP:dist (Z p) o<α/4:=coord ▸ near0
  have near:dist (Z p) c<α/4+α:=(dist_triangle (Z p) o c).trans_lt (by rw [dist_comm o,gap];linarith only [distP])
  have lower:=dist_triangle o c 0
  rw [dist_zero_right,dist_zero_right,dist_comm o,gap] at lower
  obtain ⟨t,ts,cut⟩:=cuts a ap c (2*r) (3*r) (by positivity) (by linarith) (by linarith only [clear,lower,hr,rp])
  have actual:regularDiskCutAt Y c t:=by
    unfold regularDiskCutAt
    change (_ ∧ _)
    change _ at cut
    dsimp only at cut
    change (∀q:s.carrier,dist (Z q) c=t → _) ∧ _
    rw [coord];exact cut
  have nearR:dist (Z p) c<t/2:=by linarith only [near,hr,ts.1,rp]
  have nearE:dist (Z p) c<cm.choose*(t/2):=by nlinarith only [near,he,mul_lt_mul_of_pos_left ts.1 ep,ep,rp]
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp s.closedEmbedding
  have reg:∀q,RegularImmersionChart Y (chartAt ℂ q):=fun q=>by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) ap 0
  have minimal:∀q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0:=fun q=>by
    simpa only [Y,Function.comp_def,sub_zero] using coordinate_minimal_dilation_translation ap.ne' 0 (s.minimal q)
  let U:=connectedComponentIn (Z ⁻¹' ball c t) p
  have pu:p∈U:=mem_connectedComponentIn (show Z p∈ball c t from nearR.trans (half_lt_self (by linarith only [ts.1,rp])))
  have zc:Continuous Z:=coordinateToEuclidean.continuous.comp emb.continuous
  have closed:closure U⊆Z ⁻¹' closedBall c t:=closure_minimal
    ((connectedComponentIn_subset _ _).trans (preimage_mono ball_subset_closedBall)) (isClosed_closedBall.preimage zc)
  have side(q:s.carrier)(hq:q∈closure U):0 < inner ℝ (Z q-c) (-n):=by
    have ltd:dist (Z q) c≤t:=closed hq
    have nearO:dist (Z q) o<16*r:=(dist_triangle (Z q) c o).trans_lt (by rw [gap];linarith only [ltd,ts.2,hr,rp])
    have smallHeight:=control q (by change dist (a • X q) o<16*r;simpa only [coord] using nearO)
    change inner ℝ ((a • X q)-o) n<α/2 at smallHeight
    rw [←show Z q=a • X q from congrFun coord q] at smallHeight
    rw [inner_neg_right,inner_sub_left,show c=o+α • n from rfl,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,un,one_pow,mul_one]
    rw [inner_sub_left] at smallHeight
    linarith only [smallHeight,hp]
  have bd:=curvature_bound_of_single_transverse_disk_on_one_side cm emb reg minimal p c (-n)
    (by rw [norm_neg,un]) (by linarith only [rp,ts.1]) actual nearR nearE side
  have size:r≤t/2:=by linarith only [ts.1]
  exact (bd.trans (inv_anti₀ rp size)).not_gt high
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_high_curvature_mark_in_a_core_free_physical_window_forces_a_quantitative_original_point_on_each_prescribed_side_at_the_same_scale
