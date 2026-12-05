import TwoAxisHelicoid.PaperOriginalPlaqueUniformLipschitz
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace NNReal
/-- All radial parameter segments of one smaller plaque lie in a prescribed
physical ball and have uniformly bounded actual Euclidean velocity. -/
theorem ActualRegularLimitPatch.original_radial_subpaths_in_ball
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}(Q:ActualRegularLimitPatch s a l L x)
    {R:ℝ}(rp:0<R):
    let Z:=fun i z=>a i • coordinateToEuclidean (s.position (Q.parameter i z))
    ∃d K:ℝ,0<d ∧ d<1/4096 ∧ 0<K ∧ ∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) d,
      ∀t∈Icc (0:ℝ) 1,Z i (t • z)∈ball x R ∧
        HasDerivAt (fun t:ℝ=>Z i (t • z)) (fderiv ℝ (Z i) (t • z) z) t ∧ ‖fderiv ℝ (Z i) (t • z) z‖≤K:=by
  intro Z
  let b:ℝ:=1/8192
  have bp:0<b:=by norm_num [b]
  have bb:b<1/4096:=by norm_num [b]
  obtain ⟨k,lip⟩:=Q.original_uniform_physical_lipschitz bb
  let K:ℝ:=(k:ℝ)+1
  have kp:0<K:=by dsimp [K];positivity
  let d:=min (b/2) (R/(2*K))
  have dp:0<d:=lt_min (half_pos bp) (div_pos rp (by positivity))
  have db:d<b:=lt_of_le_of_lt (min_le_left _ _) (half_lt_self bp)
  have d1:d<1:=db.trans (by norm_num [b])
  have z0:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  have cv:Tendsto (fun i=>Z i 0) (l:Filter ℕ) (𝓝 x):=by
    have h:=coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at z0)
    simpa only [Z,Function.comp_def,map_smul,Q.center] using h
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
  have coord:t • z∈ball 0 (1/4096):=ball_subset_ball bb.le tin
  have smooth:DifferentiableAt ℝ (Z i) (t • z):=by
    have h:=coordinateToEuclidean.differentiableAt.comp (t • z) (Q.differentiable i _ coord)
    simpa only [Function.comp_def,map_smul] using h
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
#print axioms TwoAxisHelicoid.Paper.ActualRegularLimitPatch.original_radial_subpaths_in_ball
