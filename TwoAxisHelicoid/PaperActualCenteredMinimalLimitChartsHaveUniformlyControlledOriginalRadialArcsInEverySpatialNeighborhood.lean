import TwoAxisHelicoid.PaperEveryNonzeroSingularityFromEveryMaterialSequenceHasAnEntireNonflatPointedMinimalSupportProperlyCoveredByThePlaneWithCofinalRegularCompactSections
import TwoAxisHelicoid.PaperRealRadialSubpathsOnOriginalLimitPlaques
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Function Filter Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace NNReal
/-- On a fixed compact subdisk of an actual regular limit plaque, all
original physical charts have a common Lipschitz constant eventually
on the original ultrafilter. -/
theorem CenteredOriginalLimitDisk.recentered_original_uniform_physical_lipschitz
    {s:PaperSurface}{q:ℕ→s.carrier}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q a l)
    {d:ℝ}(dr:d<Q.radius):∃K:ℝ≥0,∀ᶠ j in (l:Filter ℕ),
      LipschitzOnWith K (fun z=>coordinateToEuclidean (centeredCurvatureDilation s.position (q j) (a j) (Q.parameter j z))) (closedBall (0:ℂ) d):=by
  let U:=closedBall (0:ℂ) d
  have sub:U⊆ball 0 (Q.radius):=closedBall_subset_ball dr
  have smooth:ContinuousOn (fderiv ℝ Q.position) U:=fun z hz=>
    (((Q.analytic z (sub hz)).contDiffAt : ContDiffAt ℝ ∞ Q.position z).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨B,bd⟩:=(isCompact_closedBall (0:ℂ) d).exists_bound_of_continuousOn smooth
  let K:ℝ≥0:=⟨|B|+1,by positivity⟩
  have ek:(K:ℝ)=|B|+1:=rfl
  have unif:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) d)).mp
    (Q.derivatives.mono sub)
  refine ⟨‖coordinateToEuclidean‖₊*K,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp unif 1 zero_lt_one] with j close
  let F(z:ℂ):=centeredCurvatureDilation s.position (q j) (a j) (Q.parameter j z)
  have lip:LipschitzOnWith K F U:=by
    apply (convex_closedBall (0:ℂ) d).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ) (fun z hz=>Q.differentiable _ _ (sub hz))
    intro z hz
    change ‖fderiv ℝ F z‖≤(K:ℝ)
    have near:=close z hz
    have tri:=norm_le_norm_add_norm_sub (fderiv ℝ Q.position z) (fderiv ℝ F z)
    rw [ek]
    rw [dist_eq_norm] at near
    change ‖fderiv ℝ Q.position z-fderiv ℝ F z‖<1 at near
    linarith [bd z hz,le_abs_self B]
  have total:=coordinateToEuclidean.lipschitzWith.comp_lipschitzOnWith lip
  exact total
/-- All radial parameter segments of one smaller plaque lie in a prescribed
physical ball and have uniformly bounded actual Euclidean velocity. -/
theorem CenteredOriginalLimitDisk.recentered_original_radial_subpaths_in_ball
    {s:PaperSurface}{q:ℕ→s.carrier}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q a l)
    {R:ℝ}(rp:0<R):
    let Z:=fun i z=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (a i) (Q.parameter i z))
    let x:=coordinateToEuclidean (Q.position 0)
    ∃d K:ℝ,0<d ∧ d<Q.radius ∧ 0<K ∧ ∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) d,
      ∀t∈Icc (0:ℝ) 1,Z i (t • z)∈ball x R ∧
        HasDerivAt (fun t:ℝ=>Z i (t • z)) (fderiv ℝ (Z i) (t • z) z) t ∧ ‖fderiv ℝ (Z i) (t • z) z‖≤K:=by
  intro Z x
  let b:ℝ:=min (Q.radius/2) (1/2)
  have bp:0<b:=lt_min (half_pos Q.positive) (by norm_num)
  have bb:b<Q.radius:=(min_le_left _ _).trans_lt (half_lt_self Q.positive)
  obtain ⟨k,lip⟩:=Q.recentered_original_uniform_physical_lipschitz bb
  let K:ℝ:=(k:ℝ)+1
  have kp:0<K:=by dsimp [K];positivity
  let d:=min (b/2) (R/(2*K))
  have dp:0<d:=lt_min (half_pos bp) (div_pos rp (by positivity))
  have db:d<b:=lt_of_le_of_lt (min_le_left _ _) (half_lt_self bp)
  have d1:d<1:=db.trans ((min_le_right _ _).trans_lt (by norm_num))
  have z0:(0:ℂ)∈ball 0 (Q.radius):=mem_ball_self Q.positive
  have cv:Tendsto (fun i=>Z i 0) (l:Filter ℕ) (𝓝 x):=by
    have h:=coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at z0)
    exact h
  refine ⟨d,K,dp,db.trans bb,kp,?_⟩
  filter_upwards [lip,(Metric.tendsto_nhds.mp cv) _ (half_pos rp)] with i lips near
  intro z hz t ht
  have zsmall:=mem_ball_zero_iff.mp hz
  have normt:‖t • z‖≤‖z‖:=by rw [norm_smul,Real.norm_of_nonneg ht.1];exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have tin:t • z∈ball (0:ℂ) b:=mem_ball_zero_iff.mpr (normt.trans_lt (zsmall.trans db))
  have t0:(0:ℂ)∈closedBall 0 b:=mem_closedBall_self bp.le
  have localK:‖fderiv ℝ (Z i) (t • z)‖≤(k:ℝ):= norm_fderiv_le_of_lipschitzOn ℝ (mem_of_superset (isOpen_ball.mem_nhds tin) ball_subset_closedBall) lips
  have speed:‖fderiv ℝ (Z i) (t • z) z‖≤K:=by
    refine ((fderiv ℝ (Z i) (t • z)).le_opNorm z).trans ?_
    exact ((mul_le_mul_of_nonneg_right localK (norm_nonneg _)).trans (mul_le_of_le_one_right k.coe_nonneg (zsmall.le.trans d1.le))).trans (by dsimp [K];linarith)
  have coord:t • z∈ball 0 (Q.radius):=ball_subset_ball bb.le tin
  have smooth:DifferentiableAt ℝ (Z i) (t • z):=by
    have h:=coordinateToEuclidean.differentiableAt.comp (t • z) (Q.differentiable i _ coord)
    exact h
  have seg:HasDerivAt (fun t:ℝ=>t • z) z t:=by simpa only [id_eq,one_smul] using (hasDerivAt_id t).smul_const z
  refine ⟨?_,?_,speed⟩
  swap
  · simpa only [Function.comp_def] using smooth.hasFDerivAt.comp_hasDerivAt t seg
  have move:=lips.dist_le_mul _ (ball_subset_closedBall tin) _ t0
  rw [dist_zero_right] at move
  have room:K*d≤R/2:=by
    have h: d*(2*K)≤R:=(le_div_iff₀ (show 0<2*K by positivity)).mp (min_le_right _ _)
    linarith
  have tiny:dist (Z i (t • z)) (Z i 0)≤R/2:=move.trans ((mul_le_mul (by dsimp [K];linarith : (k:ℝ)≤K) (normt.trans zsmall.le) (norm_nonneg _) kp.le).trans room)
  exact mem_ball.mpr (by linarith only [dist_triangle (Z i (t • z)) (Z i 0) x,tiny,near])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.recentered_original_uniform_physical_lipschitz
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.recentered_original_radial_subpaths_in_ball
