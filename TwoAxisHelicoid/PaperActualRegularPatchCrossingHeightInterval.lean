import TwoAxisHelicoid.PaperUniformBoundedActualGaussPatch
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- Every height sufficiently close to a transverse limit-patch value is
attained in the same prescribed ambient neighborhood by the genuine
approximating surface, uniformly on the original blowdown filter. No
multiplicity hypothesis is used. -/
theorem raw_regular_patch_fills_uniform_height_interval
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {L:Set E3} {x:E3} (Q:ActualRegularLimitPatch s a l L x)
    (H:E3→L[ℝ]ℝ) (transverse:fderiv ℝ (H ∘ coordinateToEuclidean ∘ Q.position) 0≠0)
    {V:Set E3} (vx:V∈𝓝 x):
    ∃ ε:ℝ,0<ε ∧ ∀ᶠ j in (l:Filter ℕ),∀ t∈ball (H x) ε,∃ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V ∧ H (a j • coordinateToEuclidean (s.position p))=t := by
  let U:=ball (0:ℂ) (1/4096)
  let P:=coordinateToEuclidean ∘ Q.position
  let F:=H ∘ P
  have z0:(0:ℂ)∈U:=mem_ball_self (by norm_num)
  have pc:ContinuousAt P 0:=coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic 0 z0).continuousAt
  have ctr:P 0=x:=Q.center
  have df:DifferentiableAt ℝ F 0:=H.differentiableAt.comp 0 (coordinateToEuclidean.differentiableAt.comp 0 (Q.analytic 0 z0).differentiableAt)
  obtain ⟨R,Rp,inside⟩:=Metric.mem_nhds_iff.mp vx
  have small:∀ᶠ z in 𝓝 (0:ℂ),dist (P z) x<R/3:=by simpa only [ctr] using Metric.tendsto_nhds.mp pc (R/3) (by positivity)
  obtain ⟨s₀,sp,rang⟩:=Metric.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds z0) small)
  let d:=s₀/2
  have dp:0<d:=half_pos sp
  have domain:closedBall (0:ℂ) d⊆ball 0 s₀:=closedBall_subset_ball (by change s₀/2<s₀;linarith)
  have du:closedBall (0:ℂ) d⊆U:=fun _ hz=>(rang (domain hz)).1
  have neg:∃ u∈ball (0:ℂ) d,F u<F 0:=by
    by_contra! h
    have min:IsLocalMin F 0:=by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self dp:(0:ℂ)∈ball 0 d)] with z hz
      exact h z hz
    exact transverse (min.hasFDerivAt_eq_zero df.hasFDerivAt)
  have pos:∃ v∈ball (0:ℂ) d,F 0<F v:=by
    by_contra! h
    have max:IsLocalMax F 0:=by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self dp:(0:ℂ)∈ball 0 d)] with z hz
      exact h z hz
    exact transverse (max.hasFDerivAt_eq_zero df.hasFDerivAt)
  obtain ⟨u,ud,lo⟩:=neg
  obtain ⟨v,vd,hi⟩:=pos
  have fc:F 0=H x:=congrArg H ctr
  rw [fc] at lo hi
  let ε:=min ((H x-F u)/3) ((F v-H x)/3)
  have ep:0<ε:=lt_min (div_pos (sub_pos.mpr lo) (by norm_num)) (div_pos (sub_pos.mpr hi) (by norm_num))
  let X (j:ℕ)(z:ℂ):=coordinateToEuclidean (a j • s.position (Q.parameter j z))
  have values:TendstoUniformlyOn X P (l:Filter ℕ) (closedBall 0 d):=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) d)).mp
      ((coordinateToEuclidean.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.values).mono du)
  have heights:TendstoUniformlyOn (fun j=>H ∘ X j) F (l:Filter ℕ) (closedBall 0 d):=H.uniformContinuous.comp_tendstoUniformlyOn values
  refine ⟨ε,ep,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp values (R/3) (by positivity),Metric.tendstoUniformlyOn_iff.mp heights ε ep] with j close approx
  intro t ht
  let G:=H ∘ X j
  have cg:ContinuousOn G (closedBall 0 d):=fun z hz=>(H.continuous.continuousAt.comp
    (coordinateToEuclidean.continuous.continuousAt.comp (Q.differentiable j z (du hz)).continuousAt)).continuousWithinAt
  have au:dist (F u) (G u)<ε:=approx u (ball_subset_closedBall ud)
  have av:dist (F v) (G v)<ε:=approx v (ball_subset_closedBall vd)
  have at':dist t (H x)<ε:=mem_ball.mp ht
  rw [Real.dist_eq,abs_lt] at au av at'
  have between:t∈Icc (G u) (G v):=by
    constructor
    · linarith only [au.1,at'.1,show ε≤(H x-F u)/3 from min_le_left _ _,ep]
    · linarith only [av.2,at'.2,show ε≤(F v-H x)/3 from min_le_right _ _,ep]
  obtain ⟨z,zd,hit⟩:=(convex_closedBall (0:ℂ) d).isPreconnected.intermediate_value (ball_subset_closedBall ud) (ball_subset_closedBall vd) cg between
  have cr:dist (P z) (X j z)<R/3:=close z zd
  have cn:dist (P z) x<R/3:=(rang (domain zd)).2
  have point:X j z∈V:=by
    apply inside
    rw [mem_ball,dist_comm (X j z) x]
    rw [dist_comm (P z) x] at cn
    linarith [dist_triangle x (P z) (X j z)]
  refine ⟨Q.parameter j z,?_,?_⟩
  · simpa only [X,map_smul] using point
  · simpa only [G,X,Function.comp_apply,map_smul] using hit
end
end TwoAxisHelicoid.Paper
