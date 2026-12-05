import TwoAxisHelicoid.PaperOneSidedCurvatureAtActualTransverseDiskCuts
import TwoAxisHelicoid.PaperDilatedDiskCutWindow
import TwoAxisHelicoid.CurvatureScaleDilation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- At any genuine off-origin curvature singularity, arbitrarily small
fixed physical balls contain original material on the prescribed strict
side of any plane by a fixed positive amount, at every large index. -/
theorem every_true_off_origin_curvature_singularity_has_original_material_at_positive_height_on_any_designated_side
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    {o:E3}(nz:o≠0)(blow:∀V∈𝓝 o,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,
      a i • coordinateToEuclidean (s.position q)∈V ∧ B<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (n:E3)(un:‖n‖=1){R:ℝ}(Rp:0<R):
    ∃η>0,∀ᶠ i in atTop,∃q:s.carrier, a i • coordinateToEuclidean (s.position q)∈ball o R ∧
      η ≤ inner ℝ (a i • coordinateToEuclidean (s.position q)-o) n:=by
  let X:=coordinateToEuclidean ∘ s.position
  let cm:=paper_unconditional_one_sided_disk_estimate
  have ep:0<cm.choose:=cm.choose_spec.1
  let ζ:ℝ:=min 1 cm.choose
  have positive:0<ζ:=lt_min zero_lt_one ep
  let r:=min ‖o‖ R/16
  have rp:0<r:=div_pos (lt_min (norm_pos_iff.mpr nz) Rp) (by norm_num)
  have core:16*r≤‖o‖:=by dsimp [r];linarith only [min_le_left ‖o‖ R]
  have rsmall:16*r≤R:=by dsimp [r];linarith only [min_le_right ‖o‖ R]
  let α:=ζ*r/8
  have hp:0<α:=by dsimp [α];positivity
  have hr:α≤r/8:=by dsimp [α];linarith only [mul_le_mul_of_nonneg_right (show ζ≤1 from min_le_left _ _) rp.le]
  have he:α≤cm.choose*r/8:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (show ζ≤cm.choose from min_le_right _ _) rp.le) (by norm_num)
  let c:=o+α • n
  have gap:dist c o=α:=by simp only [c,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp.le,un,mul_one]
  obtain ⟨B,_,cuts⟩:=paper_dilated_transverse_disk_cuts_in_every_window s
  have small:Tendsto (fun i=>a i*B) atTop (𝓝 0):=by simpa only [zero_mul] using sh.mul_const B
  refine ⟨α/2,half_pos hp,?_⟩
  filter_upwards [small.eventually (gt_mem_nhds rp),blow (ball o (α/4)) (ball_mem_nhds _ (by positivity)) r⁻¹] with i far curve
  obtain ⟨p,near0,high⟩:=curve
  by_contra! control
  let Y:=fun q=>a i • s.position q
  let Z:=coordinateToEuclidean ∘ Y
  have coord:Z=fun w=>a i • X w:=funext (fun w=>map_smul _ _ _)
  have distP:dist (Z p) o<α/4:=coord ▸ near0
  have near:dist (Z p) c<α/4+α:=(dist_triangle (Z p) o c).trans_lt (by rw [dist_comm o,gap];linarith only [distP])
  have lower:=dist_triangle o c 0
  rw [dist_zero_right,dist_zero_right,dist_comm o,gap] at lower
  obtain ⟨t,ts,cut⟩:=cuts (a i) (ap i) c (2*r) (3*r) (by positivity) (by linarith) (by linarith only [far,lower,core,hr,rp])
  have actual:regularDiskCutAt Y c t:=by
    unfold regularDiskCutAt
    change (_ ∧ _)
    change _ at cut
    dsimp only at cut
    change (∀q:s.carrier,dist (Z q) c=t → _) ∧ _
    rw [coord];exact cut
  have nearR:dist (Z p) c<t/2:=by linarith only [near,hr,ts.1,rp]
  have nearE:dist (Z p) c<cm.choose*(t/2):=by nlinarith only [near,he,mul_lt_mul_of_pos_left ts.1 ep,ep,rp]
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero (a i) (ap i).ne').isClosedEmbedding.comp s.closedEmbedding
  have reg:∀q,RegularImmersionChart Y (chartAt ℂ q):=fun q=>by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (ap i) 0
  have minimal:∀q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0:=fun q=>by
    simpa only [Y,Function.comp_def,sub_zero] using coordinate_minimal_dilation_translation (ap i).ne' 0 (s.minimal q)
  let U:=connectedComponentIn (Z ⁻¹' ball c t) p
  have pu:p∈U:=mem_connectedComponentIn (show Z p∈ball c t from nearR.trans (half_lt_self (by linarith only [ts.1,rp])))
  have zc:Continuous Z:=coordinateToEuclidean.continuous.comp emb.continuous
  have closed:closure U⊆Z ⁻¹' closedBall c t:=closure_minimal
    ((connectedComponentIn_subset _ _).trans (preimage_mono ball_subset_closedBall)) (isClosed_closedBall.preimage zc)
  have side(q:s.carrier)(hq:q∈closure U):0 < inner ℝ (Z q-c) (-n):=by
    have ltd:dist (Z q) c≤t:=closed hq
    have nearO:dist (Z q) o<R:=(dist_triangle (Z q) c o).trans_lt (by rw [gap];linarith only [ltd,ts.2,hr,rsmall,rp])
    have smallHeight:=control q (by change dist (a i • X q) o<R;simpa only [coord] using nearO)
    change inner ℝ ((a i • X q)-o) n<α/2 at smallHeight
    rw [←show Z q=a i • X q from congrFun coord q] at smallHeight
    rw [inner_neg_right,inner_sub_left,show c=o+α • n from rfl,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,un,one_pow,mul_one]
    rw [inner_sub_left] at smallHeight
    linarith only [smallHeight,hp]
  have bd:=curvature_bound_of_single_transverse_disk_on_one_side cm emb reg minimal p c (-n)
    (by rw [norm_neg,un]) (by linarith only [rp,ts.1]) actual nearR nearE side
  have size:r≤t/2:=by linarith only [ts.1]
  exact (bd.trans (inv_anti₀ rp size)).not_gt high
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_off_origin_curvature_singularity_has_original_material_at_positive_height_on_any_designated_side
