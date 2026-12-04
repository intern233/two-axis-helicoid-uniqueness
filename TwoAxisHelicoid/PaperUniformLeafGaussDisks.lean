import TwoAxisHelicoid.PaperRegularTruncationOfActualLeaf
import TwoAxisHelicoid.PaperRawRegularUniformLeafDisks
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section
/-- Nearby intrinsic leaves admit a common parameter radius and the same positive scale in their physical Gauss formulas. -/
theorem regular_leaf_patches_with_common_gauss_scale {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    {x:E3} (ns:x∉S)
    (regular:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) :
    ∃ η d b:ℝ,0<η ∧ 0<d ∧ d<1/4096 ∧ 0<b ∧
      ∀ y∈L,dist y x<η → ∃ (Q:ActualRegularLimitPatch s a l L y) (g:ℂ→ℂ),
        AnalyticOnNhd ℂ g (ball 0 d) ∧ (∀ z∈ball 0 d,‖g z‖≤6) ∧
        (∀ z∈ball 0 d,HasFDerivAt Q.position (b • nullRealDerivative (finiteGaussTriple (g z) 1)) z) ∧
        ∀ z∈ball 0 d,coordinateToEuclidean (Q.position z)∈A.leaf y := by
  obtain ⟨V,near,B,bounded⟩:=regular
  obtain ⟨R,Rp,inside⟩:=Metric.mem_nhds_iff.mp (inter_mem near (A.closedS.isOpen_compl.mem_nhds ns))
  let r:=R/2
  have rp:0<r:=half_pos Rp
  let b:=(max 1 (max B (4/r)))⁻¹
  have bp:0<b:=inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨δ,dp,dr,all⟩:=bounded_gauss_patches_uniform_bilipschitz_subdisk
  let η:=R/4
  let C:=20*b
  have ep:0<η:=div_pos Rp (by norm_num)
  have Cp:0<C:=mul_pos (by norm_num) bp
  let d:=min (δ/2) (η/(2*C))
  have dpos:0<d:=lt_min (half_pos dp) (div_pos ep (mul_pos (by norm_num) Cp))
  have twoD:2*d≤δ:=by linarith only [show d≤δ/2 from min_le_left _ _]
  have Cd:2*C*d≤η:=by
    have h: d≤η/(2*C):=min_le_right _ _
    linarith only [(le_div_iff₀ (mul_pos (by norm_num:0<(2:ℝ)) Cp)).mp h,mul_comm d (2*C)]
  have dδ:d<δ:=by linarith
  refine ⟨η,d,b,ep,dpos,dδ.trans dr,bp,?_⟩
  intro y yl nearY
  have ydisk:ball y r⊆V:=by
    intro w hw
    apply (inside ?_).1
    apply mem_ball.mpr
    change dist y x<R/4 at nearY
    have h:dist w y<R/2:=mem_ball.mp hw
    linarith [dist_triangle w y x]
  obtain ⟨p,conv⟩:=local_set_hits_have_full_converging_selection
    (fun j t=>a j • coordinateToEuclidean (s.position t)) (hits y yl)
  obtain ⟨Q,g,ag,gb,dg⟩:=paper_uniform_scale_actual_bounded_gauss_patch s l finer a A.positive p conv r rp ydisk B bounded outside
  let Y:=coordinateToEuclidean ∘ Q.position
  have derivative (z:ℂ) (hz:z∈ball 0 (1/4096)):HasFDerivAt Y (b • coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple (g z) 1))) z:=by
    convert coordinateToEuclidean.hasFDerivAt.comp z (dg z hz) using 1
    apply ContinuousLinearMap.ext
    intro w
    exact (map_smul coordinateToEuclidean b _).symm
  have chord:=all g Y b bp ag gb derivative
  have center:Y 0=y:=Q.center
  have z0:(0:ℂ)∈closedBall 0 δ:=mem_closedBall_self dp.le
  let t:=2*d
  have tp:0<t:=mul_pos (by norm_num) dpos
  have opD:ball (0:ℂ) t⊆closedBall 0 δ:=fun _ hz=>mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hz).le.trans twoD)
  have opBig:ball (0:ℂ) t⊆ball 0 (1/4096):=opD.trans (closedBall_subset_ball dr)
  have allreg (w:ℂ) (hw:w∈ball 0 t) : Y w∈L \ S := by
    refine ⟨Q.in_limit w (opBig hw),?_⟩
    apply (inside ?_).2
    apply mem_ball.mpr
    have ch:dist (Y w) y≤C*‖w‖:=by simpa only [center,dist_zero_right] using (chord w (opD hw) 0 z0).2
    have h:‖w‖≤2*d:=(mem_ball_zero_iff.mp hw).le
    have h2:C*‖w‖≤η:=(mul_le_mul_of_nonneg_left h Cp.le).trans (by linarith only [Cd,mul_comm C (2*d),mul_assoc (2:ℝ) C d,mul_comm C d])
    have tri:=dist_triangle (Y w) y x
    change dist y x<R/4 at nearY
    change C*‖w‖≤R/4 at h2
    linarith
  have members:=A.leaf_patch_connected_stays_in_leaf (A.mem_leaf_self y) Q isOpen_ball
    (convex_ball _ _).isPreconnected (mem_ball_self tp) opBig allreg
  have small:closedBall (0:ℂ) d⊆ball 0 t:=closedBall_subset_ball (by change d<2*d;linarith)
  have smallD:ball (0:ℂ) d⊆ball 0 (1/4096):=ball_subset_ball (dδ.trans dr).le
  exact ⟨Q,g,fun z h=>ag z (smallD h),fun z h=>gb z (smallD h),fun z h=>dg z (smallD h),
    fun z h=>members z (small (ball_subset_closedBall h))⟩
end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regular_leaf_patches_with_common_gauss_scale
