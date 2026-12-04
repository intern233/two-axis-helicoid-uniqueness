import TwoAxisHelicoid.PaperUniformLimitDiskDerivativeMargin
import TwoAxisHelicoid.PaperUniformBoundedGaussBilipschitz
import TwoAxisHelicoid.PaperUniformBoundedActualGaussPatch
import TwoAxisHelicoid.PaperQuadraticCenteredGaussDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- One regular neighborhood has a common size and speed for centered genuine
limit plaques through every nearby support point, including points on other leaves. -/
theorem BlowdownRegularAtlas.uniform_raw_limit_plaques_at_regular_point
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀y∈L,∀V∈𝓝 y,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀y∉L,∃V∈𝓝 y,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    ∃r d b:ℝ,0<r ∧ 0<d ∧ 0<b ∧ ∀y∈L∩ball x r,∃Q:ActualRegularLimitPatch s a l L y,
      let Y:=coordinateToEuclidean ∘ Q.position
      (∀w∈closedBall (0:ℂ) d,Y w∈A.leaf y ∧ dist (Y w) y≤20*b*‖w‖ ∧
          DifferentiableAt ℝ Y w ∧ ‖fderiv ℝ Y w-fderiv ℝ Y 0‖≤b/32) ∧
      ∀v:ℂ,b/2*‖v‖≤‖fderiv ℝ Y 0 v‖:=by
  obtain ⟨V,vx,B,bd⟩:=regular
  obtain ⟨R,rp,inV⟩:=Metric.mem_nhds_iff.mp (inter_mem vx (A.closedS.isOpen_compl.mem_nhds reg.2))
  let b:ℝ:=(max 1 (max B (4/(R/2))))⁻¹
  have bp:0<b:=inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨δ,δp,small,margin⟩:=bounded_gauss_patches_uniform_center_derivative_margin
  obtain ⟨e,ep,es,bilip⟩:=bounded_gauss_patches_uniform_bilipschitz_subdisk
  let d:=min (min δ e) (R/(80*b))
  have dp:0<d:=lt_min (lt_min δp ep) (div_pos rp (by positivity))
  have dδ:d≤δ:=(min_le_left _ _).trans (min_le_left _ _)
  have de:d≤e:=(min_le_left _ _).trans (min_le_right _ _)
  have dR:20*b*d≤R/4:=by have h:=(le_div_iff₀ (by positivity:0<80*b)).mp (min_le_right (min δ e) (R/(80*b)));nlinarith only [h]
  let D:=d/2
  refine ⟨R/4,D,b,by positivity,half_pos dp,bp,?_⟩
  intro y h
  have yd:=mem_ball.mp h.2
  obtain ⟨p,conv⟩:=local_set_hits_have_full_converging_selection _ (hits y h.1)
  obtain ⟨Q,g,ag,gb,der⟩:=paper_uniform_scale_actual_bounded_gauss_patch s l finer a A.positive p conv (R/2) (half_pos rp)
    (fun z hz=>(inV (mem_ball.mpr (by linarith only [dist_triangle z y x,mem_ball.mp hz,yd,rp]))).1) B bd outside
  let Y:=coordinateToEuclidean ∘ Q.position
  have diff(z:ℂ)(hz:z∈ball 0 (1/4096:ℝ)):HasFDerivAt Y
      (b • coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple (g z) 1))) z:=by
    convert coordinateToEuclidean.hasFDerivAt.comp z (der z hz) using 1
    apply ContinuousLinearMap.ext;intro w;exact (map_smul coordinateToEuclidean b _).symm
  have center:Y 0=y:=Q.center
  have c:=bilip g Y b bp ag gb diff
  have bound(w:ℂ)(hw:w∈closedBall (0:ℂ) d):dist (Y w) y≤20*b*‖w‖:=by
    simpa only [center,dist_zero_right] using (c w (closedBall_subset_closedBall de hw) 0 (mem_closedBall_self ep.le)).2
  have sub:ball (0:ℂ) d⊆ball 0 (1/4096:ℝ):=ball_subset_ball (de.trans es.le)
  have all(w:ℂ)(hw:w∈ball (0:ℂ) d):Y w∈L \ S:=by
    refine ⟨Q.in_limit w (sub hw),(inV (mem_ball.mpr ?_)).2⟩
    have len:dist (Y w) y≤R/4:=(bound _ (ball_subset_closedBall hw)).trans ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le (by positivity)).trans dR)
    linarith only [dist_triangle (Y w) y x,len,yd,rp]
  have leaf:=A.leaf_patch_connected_stays_in_leaf (A.mem_leaf_self y) Q isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self dp) sub all
  have SD:closedBall (0:ℂ) D⊆ball 0 d:=closedBall_subset_ball (half_lt_self dp)
  refine ⟨Q,fun w hw=>⟨leaf w (SD hw),bound w (ball_subset_closedBall (SD hw)),(diff w (sub (SD hw))).differentiableAt,
    margin g Y b bp ag gb diff w (closedBall_subset_closedBall dδ (ball_subset_closedBall (SD hw)))⟩,?_⟩
  intro v
  rw [(diff 0 (mem_ball_self (by norm_num))).fderiv,_root_.smul_apply,norm_smul,Real.norm_of_nonneg bp.le,ContinuousLinearMap.comp_apply,finite_gauss_differential_speed]
  nlinarith [mul_nonneg (mul_nonneg bp.le (normSq_nonneg (g 0))) (norm_nonneg v)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.uniform_raw_limit_plaques_at_regular_point
