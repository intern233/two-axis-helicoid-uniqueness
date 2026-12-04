import TwoAxisHelicoid.PaperQuadraticDecayAnnularPatches
import TwoAxisHelicoid.PaperUniformBoundedGaussBilipschitz
import TwoAxisHelicoid.PositiveHarmonicDiskGradient

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped ContDiff Manifold Topology RealInnerProductSpace

/-- Uniform physical Gauss disks with spatial chord control and a lower
bound for the differential speed at their centers. -/
theorem BlowdownRegularAtlas.quadratic_decay_uniform_centered_gauss_disks
    {s:PaperSurface} {C R₀:ℝ} (cp:0<C) (quad:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    {a:ℕ→ℝ} (shrinks:Tendsto a atTop (𝓝 0)) {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (hits:∀y∈L,∀V∈𝓝 y,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (outside:∀y∉L,∃V∈𝓝 y,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∉V) :
    ∃d c:ℝ,0<d ∧ d<1/4096 ∧ 0<c ∧ ∀y∈L\S,y≠0 →
      ∃Q:ActualRegularLimitPatch s a l L y,
        (∀w∈closedBall (0:ℂ) d,coordinateToEuclidean (Q.position w)∈A.leaf y) ∧
        (∀v∈closedBall (0:ℂ) d,dist (coordinateToEuclidean (Q.position v)) y≤20*‖y‖*‖v‖) ∧
        ∀w:ℂ,(c*‖y‖)*‖w‖≤‖coordinateToEuclidean (fderiv ℝ Q.position 0 w)‖ := by
  obtain ⟨k,kp,k1,patch⟩:=quadratic_decay_gives_actual_annular_scale_patch s cp quad
    A.positive shrinks finer hits outside
  obtain ⟨δ,dp,ds,all⟩:=bounded_gauss_patches_uniform_bilipschitz_subdisk
  let d:=δ/2
  have dp':0<d:=half_pos dp
  refine ⟨d,k/4,dp',(by dsimp [d];linarith),by positivity,?_⟩
  intro y reg yn
  have yp:=norm_pos_iff.mpr yn
  let b:=k*‖y‖
  have bp:0<b:=mul_pos kp yp
  obtain ⟨Q,g,ag,gb,dg⟩:=patch y reg.1 yn
  let Y:=coordinateToEuclidean ∘ Q.position
  have derivative (z:ℂ) (hz:z∈ball 0 (1/4096)):HasFDerivAt Y
      (b • coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple (g z) 1))) z:=by
    convert coordinateToEuclidean.hasFDerivAt.comp z (dg z hz) using 1
    apply ContinuousLinearMap.ext;intro w
    exact (map_smul coordinateToEuclidean b _).symm
  have chord:=all g Y b bp ag gb derivative
  have center:Y 0=y:=Q.center
  have subset:ball (0:ℂ) δ⊆ball 0 (1/4096):=ball_subset_ball ds.le
  have regular(z:ℂ)(hz:z∈ball 0 δ):Y z∈L \ S:=by
    refine ⟨Q.in_limit z (subset hz),?_⟩
    intro sing
    have eq:Y z=0:=iso sing
    have bound:dist (Y z) y≤20*b*‖z‖:=by
      simpa only [center,dist_zero_right] using (chord z (ball_subset_closedBall hz) 0 (mem_closedBall_self dp.le)).2
    rw [eq,dist_zero_left] at bound
    have small:‖z‖<1/4096:=(mem_ball_zero_iff.mp hz).trans ds
    have b1:b≤‖y‖:=by simpa [b] using mul_le_mul_of_nonneg_right k1 yp.le
    have near:=mul_lt_mul_of_pos_left small (by positivity : 0<20*b)
    linarith
  have member:=A.leaf_patch_connected_stays_in_leaf (A.mem_leaf_self y) Q isOpen_ball
    (convex_ball _ _).isPreconnected (mem_ball_self dp) subset regular
  have sub:closedBall (0:ℂ) d⊆ball 0 δ:=closedBall_subset_ball (by dsimp [d];linarith)
  refine ⟨Q,fun w hw=>member w (sub hw),?_,?_⟩
  · intro w hw
    have bd:= (chord w (ball_subset_closedBall (sub hw)) 0 (mem_closedBall_self dp.le)).2
    have bb:b≤‖y‖:=by simpa only [b,one_mul] using mul_le_mul_of_nonneg_right k1 yp.le
    have bd':dist (Y w) y≤20*b*‖w‖:=by simpa only [center,dist_zero_right] using bd
    exact bd'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bb (by norm_num)) (norm_nonneg _))
  · intro w
    have zero:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
    rw [(dg 0 zero).fderiv,_root_.smul_apply,map_smul,norm_smul,Real.norm_of_nonneg bp.le,finite_gauss_differential_speed]
    have e:(k/4)*‖y‖=b/4:=by dsimp [b];ring
    rw [e]
    have nb:=normSq_nonneg (g 0)
    nlinarith [mul_nonneg (mul_nonneg bp.le nb) (norm_nonneg w),mul_nonneg bp.le (norm_nonneg w)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.quadratic_decay_uniform_centered_gauss_disks
