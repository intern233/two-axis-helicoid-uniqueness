import TwoAxisHelicoid.PaperRealRadialSubpathsOnOriginalLimitPlaques
import TwoAxisHelicoid.PaperRawRegularUniformLeafDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff NNReal

/-- A uniform upper chord bound on a real limit disk controls the speed of
every original radial parameter segment by a constant times its parameter length.
The constant is independent of the disk and its conformal scale. -/
theorem ActualRegularLimitPatch.original_radial_velocity_from_limit_chord_bound
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}(Q:ActualRegularLimitPatch s a l L x)
    {d C:ℝ}(dp:0<d)(db:d<1/4096)(cp:0<C)
    (chord:∀u∈closedBall (0:ℂ) d,∀v∈closedBall (0:ℂ) d,
      dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v))≤C*dist u v)
    {R:ℝ}(rp:0<R):
    let Z:=fun i z=>a i • coordinateToEuclidean (s.position (Q.parameter i z))
    ∃b>0,b<d ∧ ∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) b,∀t∈Icc (0:ℝ) 1,
      Z i (t • z)∈ball x R ∧ HasDerivAt (fun t:ℝ=>Z i (t • z)) (fderiv ℝ (Z i) (t • z) z) t ∧
        ‖fderiv ℝ (Z i) (t • z) z‖≤(C+‖coordinateToEuclidean‖)*‖z‖:=by
  intro Z
  let F:=coordinateToEuclidean ∘ Q.position
  let Y:=fun (i:ℕ)(z:ℂ)=>a i • s.position (Q.parameter i z)
  let K:ℝ≥0:=⟨C,cp.le⟩
  have lip:LipschitzOnWith K F (closedBall (0:ℂ) d):=LipschitzOnWith.of_dist_le_mul chord
  obtain ⟨d₀,_,hp,_,_,paths⟩:=Q.original_radial_subpaths_in_ball rp
  let b:=min (d/2) d₀
  have bp:0<b:=lt_min (half_pos dp) hp
  have bd:b<d:=lt_of_le_of_lt (min_le_left _ _) (half_lt_self dp)
  have sub:closedBall (0:ℂ) b⊆ball 0 (1/4096):=closedBall_subset_ball (bd.trans db)
  have unif:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) b)).mp
    (Q.derivatives.mono sub)
  refine ⟨b,bp,bd,?_⟩
  filter_upwards [paths,Metric.tendstoUniformlyOn_iff.mp unif 1 zero_lt_one] with i path near
  intro z hz t ht
  have bt:=path z (ball_subset_ball (min_le_right _ _) hz) t ht
  refine ⟨bt.1,bt.2.1,?_⟩
  let u:=t • z
  have uz:‖u‖≤‖z‖:=by change ‖t • z‖≤‖z‖;rw [norm_smul,Real.norm_of_nonneg ht.1];exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _) |>.trans_eq (one_mul _)
  have ub:u∈closedBall (0:ℂ) b:=mem_closedBall_zero_iff.mpr (uz.trans (mem_ball_zero_iff.mp hz).le)
  have ud:u∈ball (0:ℂ) d:=closedBall_subset_ball bd ub
  have hy:DifferentiableAt ℝ (Y i) u:=Q.differentiable i u (sub ub)
  have derivative:fderiv ℝ (Z i) u=coordinateToEuclidean.comp (fderiv ℝ (Y i) u):=by
    simpa only [comp_def,Y,Z,map_smul] using (coordinateToEuclidean.hasFDerivAt.comp u hy.hasFDerivAt).fderiv
  have fder:fderiv ℝ F u=coordinateToEuclidean.comp (fderiv ℝ Q.position u):=
    (coordinateToEuclidean.hasFDerivAt.comp u (Q.analytic u (sub ub)).differentiableAt.hasFDerivAt).fderiv
  have normF:‖fderiv ℝ F u‖≤C:=norm_fderiv_le_of_lipschitzOn ℝ
    (mem_of_superset (isOpen_ball.mem_nhds ud) ball_subset_closedBall) lip
  have diff:‖fderiv ℝ (Y i) u-fderiv ℝ Q.position u‖≤1:=by
    have val:=near u ub
    rw [dist_comm,dist_eq_norm] at val
    exact val.le
  have eq:fderiv ℝ (Z i) u-fderiv ℝ F u=coordinateToEuclidean.comp (fderiv ℝ (Y i) u-fderiv ℝ Q.position u):=by
    rw [derivative,fder];apply ContinuousLinearMap.ext;intro w;simp only [sub_apply,ContinuousLinearMap.comp_apply,map_sub]
  have dif:‖fderiv ℝ (Z i) u-fderiv ℝ F u‖≤‖coordinateToEuclidean‖:=by
    rw [eq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left diff (norm_nonneg _)).trans_eq (mul_one _))
  have upper:‖fderiv ℝ (Z i) u‖≤C+‖coordinateToEuclidean‖:=by
    have tri:=norm_add_le (fderiv ℝ (Z i) u-fderiv ℝ F u) (fderiv ℝ F u)
    rw [sub_add_cancel] at tri
    linarith
  exact ((fderiv ℝ (Z i) u).le_opNorm z).trans (mul_le_mul_of_nonneg_right upper (norm_nonneg _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualRegularLimitPatch.original_radial_velocity_from_limit_chord_bound
