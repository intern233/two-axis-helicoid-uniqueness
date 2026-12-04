import TwoAxisHelicoid.PaperRawEquatorialGaussPatches
import TwoAxisHelicoid.PaperUniformBoundedGaussBilipschitz
import TwoAxisHelicoid.PositiveHarmonicDiskGradient

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped ContDiff Manifold Topology RealInnerProductSpace

/-- Centered disks on low sheets have a common parameter radius,
bilipschitz scale, and derivative lower bound. -/
theorem raw_equatorial_uniform_centered_gauss_disks
    (s:PaperSurface) {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (iso:S⊆{0})
    (m:E3)(flat:IsFlatBlowdownPlane A m 0):
    ∃η d c:ℝ,0<η ∧ 0<d ∧ d<1/4096 ∧ 0<c ∧ ∀y∈L \ S,y≠0 → |inner ℝ y m|≤η*‖y‖ →
      ∃Q:ActualRegularLimitPatch s a l L y,
        (∀w∈closedBall (0:ℂ) d,coordinateToEuclidean (Q.position w)∈A.leaf y) ∧
        (∀v∈closedBall (0:ℂ) d,dist (coordinateToEuclidean (Q.position v)) y≤20*‖y‖*‖v‖) ∧
        (∀w:ℂ,(c*‖y‖)*‖w‖≤‖coordinateToEuclidean (fderiv ℝ Q.position 0 w)‖) ∧
        ∀u∈closedBall (0:ℂ) d,∀v∈closedBall 0 d,
          (c*‖y‖)*dist u v≤dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v)) :=by
  obtain ⟨η,k,hη,kp,k1,patch⟩:=raw_equatorial_angular_finite_gauss_patches s A finer shrinks regular hits outside iso
  obtain ⟨δ,dp,ds,all⟩:=bounded_gauss_patches_uniform_bilipschitz_subdisk
  let d:=δ/2
  have dp':0<d:=half_pos dp
  refine ⟨η,d,k/4,hη,dp',(by dsimp [d];linarith),by positivity,?_⟩
  intro y reg yn low
  have yp:=norm_pos_iff.mpr yn
  let b:=k*‖y‖
  have bp:0<b:=mul_pos kp yp
  obtain ⟨Q,g,ag,gb,dg⟩:=patch m flat y reg.1 yn low
  let Y:=coordinateToEuclidean ∘ Q.position
  have derivative (z:ℂ) (hz:z∈ball 0 (1/4096)):HasFDerivAt Y
      (b • coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple (g z) 1))) z:=by
    convert coordinateToEuclidean.hasFDerivAt.comp z (dg z hz) using 1
    apply ContinuousLinearMap.ext;intro w
    exact (map_smul coordinateToEuclidean b _).symm
  have chord:=all g Y b bp ag gb derivative
  have center:Y 0=y:=Q.center
  have subset:ball (0:ℂ) δ⊆ball 0 (1/4096):=ball_subset_ball ds.le
  have valid(z:ℂ)(hz:z∈ball 0 δ):Y z∈L \ S:=by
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
    (convex_ball _ _).isPreconnected (mem_ball_self dp) subset valid
  have sub:closedBall (0:ℂ) d⊆ball 0 δ:=closedBall_subset_ball (by dsimp [d];linarith)
  refine ⟨Q,fun w hw=>member w (sub hw),?_,?_,?_⟩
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
  · intro u hu v hv
    have e:(k/4)*‖y‖=b/4:=by dsimp [b];ring
    rw [e]
    exact (chord _ (ball_subset_closedBall (sub hu)) _ (ball_subset_closedBall (sub hv))).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_equatorial_uniform_centered_gauss_disks
