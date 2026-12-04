import TwoAxisHelicoid.PaperQuadraticDecayAnnularPatches
import TwoAxisHelicoid.PaperUniformBoundedGaussBilipschitz
import TwoAxisHelicoid.PositiveHarmonicDiskGradient

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped ContDiff Manifold Topology RealInnerProductSpace

/-- For the quadratic-decay alternative every one-sided blowdown leaf
has a scale-invariant logarithmic height bound. In particular the tangent
planes approach the support plane uniformly over all spatial scales as
the ratio of height to radius tends to zero. -/
theorem BlowdownRegularAtlas.quadratic_decay_uniform_log_height_slope
    {s:PaperSurface} {C R₀:ℝ} (cp:0<C) (quad:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    {a:ℕ→ℝ} (shrinks:Tendsto a atTop (𝓝 0)) {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (hits:∀y∈L,∀V∈𝓝 y,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (outside:∀y∉L,∃V∈𝓝 y,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∉V) :
    ∃K:ℝ,0<K ∧ ∀y∈L \ S,y≠0 → ∀m:E3,(∀q∈A.leaf y,0 < inner ℝ q m) →
      ∀u∈A.tangentPlane y,‖y‖*|inner ℝ (coordinateToEuclidean u) m|≤
        (K*inner ℝ y m)*‖coordinateToEuclidean u‖:=by
  obtain ⟨k,kp,k1,patch⟩:=quadratic_decay_gives_actual_annular_scale_patch s cp quad
    A.positive shrinks finer hits outside
  obtain ⟨δ,dp,ds,all⟩:=bounded_gauss_patches_uniform_bilipschitz_subdisk
  let K:=8/(k*δ)
  have Kp:0<K:=by dsimp [K];positivity
  refine ⟨K,Kp,?_⟩
  intro y reg yn m pos u tangent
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
  have zero:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  rw [←A.tangentPlane_eq_of_patch reg Q zero Q.center] at tangent
  obtain ⟨w,rfl⟩:=tangent
  let F:=coordinateToEuclidean.comp (fderiv ℝ Q.position 0)
  have dy:HasFDerivAt Y F 0:=coordinateToEuclidean.hasFDerivAt.comp 0 (Q.analytic 0 zero).differentiableAt.hasFDerivAt
  have speed:‖F w‖=b*((1+normSq (g 0))/2)*‖w‖:=by
    change ‖coordinateToEuclidean (fderiv ℝ Q.position 0 w)‖=_
    rw [(dg 0 zero).fderiv,_root_.smul_apply,map_smul,norm_smul,Real.norm_of_nonneg bp.le,finite_gauss_differential_speed]
    ring
  have speedLower:(b/2)*‖w‖≤‖F w‖:=by
    rw [speed];apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith [mul_nonneg bp.le (normSq_nonneg (g 0))]
  let T:=innerSL ℝ m
  have action(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
  let h:=T ∘ Y
  have harm:HarmonicOnNhd h (ball 0 δ):=fun z hz=>((Q.harmonic z (subset hz)).comp_CLM coordinateToEuclidean).comp_CLM T
  have height:h 0=inner ℝ y m:=by change T (Y 0)=_;rw [action,center]
  have hp:0 < inner ℝ y m:=pos y (A.mem_leaf_self y)
  have grad:=positive_harmonic_disk_gradient dp harm (height ▸ hp) (fun z hz=>by
    change 0≤T (Y z);rw [action];exact (pos _ (member z hz)).le) w
  have dh:HasFDerivAt h (T.comp F) 0:=T.hasFDerivAt.comp 0 dy
  rw [dh.fderiv] at grad
  have gbound:|inner ℝ (F w) m|≤(4*inner ℝ y m/δ)*‖w‖:=by
    simpa only [ContinuousLinearMap.comp_apply,action,Real.norm_eq_abs,height] using grad
  apply (mul_le_mul_of_nonneg_left gbound yp.le).trans
  have e:‖y‖*((4*inner ℝ y m/δ)*‖w‖)=(K*inner ℝ y m)*((b/2)*‖w‖):=by
    dsimp [K,b];field_simp;ring
  rw [e]
  exact mul_le_mul_of_nonneg_left speedLower (mul_nonneg Kp.le hp.le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.quadratic_decay_uniform_log_height_slope
