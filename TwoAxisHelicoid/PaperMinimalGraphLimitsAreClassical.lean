import TwoAxisHelicoid.PaperImmersedGraphLimitRegularity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

theorem physical_uniform_limit_on_moving_parameters {T B:Type*} [PseudoMetricSpace T] [PseudoMetricSpace B]
    {ι:Type*} {f:Filter ι} {U:Set T} {u:ι→T→B} {v:T→B} {p:ι→T} {q:T}
    (hu:TendstoUniformlyOn u v f U) (continuous:ContinuousAt v q) (cv:Tendsto p f (𝓝 q))
    (inside:∀ᶠ i in f,p i∈U) : Tendsto (fun i=>u i (p i)) f (𝓝 (v q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have c:=continuous.tendsto.comp cv
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε/2) (half_pos ep),
    Metric.tendsto_nhds.mp c (ε/2) (half_pos ep),inside] with i hi near ip
  have diff:=hi (p i) ip
  rw [dist_comm] at diff
  linarith only [dist_triangle (u i (p i)) (v (p i)) (v q),show dist (v (p i)) (v q)<ε/2 from near,diff]

/-- A differentiable uniform limit of classical minimal graphs is itself
smooth and classically minimal at every interior differentiability point.
The immersed limiting disk is produced using the actual bounded holomorphic
Gauss data of the approximating graphs. -/
theorem minimal_graph_uniform_limit_is_classical {ι:Type*} (l:Ultrafilter ι)
    (u:ι→ℂ→ℝ) (v:ℂ→ℝ) {p:ℂ} {R:ℝ} (rp:0<R)
    (data:∀ i z,z∈ball p R → ContDiffAt ℝ ∞ (u i) z ∧ MinimalGraphEquation (u i) z)
    (hu:TendstoUniformlyOn u v (l:Filter ι) (ball p R)) (vc:ContinuousOn v (ball p R))
    (dv:DifferentiableAt ℝ v p) : ContDiffAt ℝ ∞ v p ∧ MinimalGraphEquation v p := by
  choose φ G cen analyt charts using fun i=>minimal_graph_actual_conformal_disk rp
    (fun z h=>(data i z h).1) (fun z h=>(data i z h).2)
  let F (i:ι):ℂ→Fin 3→ℝ:=fun w=>euclideanGraph (u i) (φ i w)-euclideanGraph (u i) p
  have deriv (i:ι) (z:ℂ) (h:z∈ball (0:ℂ) (R/64)):
      HasFDerivAt (F i) (nullRealDerivative (finiteGaussTriple (G i z) 1)) z:=(charts i z h).2.2.2.sub_const _
  obtain ⟨_,X,_,_,_,_,zero,sX,_,der,conv,_⟩:=bounded_gauss_minimal_disk_limit l F G (by positivity : 0<R/64)
    (by norm_num : (0:ℝ)<6) (fun i=>by simp [F,cen]) analyt (fun i w h=>(charts i w h).2.1) deriv
  let c:=euclideanGraph v p
  let Y:=fun w=>X w+c
  let π:=spatialGraphProjection 0 1
  have zeroIn: (0:ℂ)∈ball (0:ℂ) (R/64):=mem_ball_self (by positivity)
  have dcenter (i:ι):euclideanGraph (u i) p=![p.re,p.im,u i p]:=rfl
  have centers:Tendsto (fun i=>euclideanGraph (u i) p) (l:Filter ι) (𝓝 c):=by
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact hu.tendsto_at (mem_ball_self rp)
  have convY (w:ℂ) (hw:w∈ball (0:ℂ) (R/64)):Tendsto (fun i=>euclideanGraph (u i) (φ i w)) (l:Filter ι) (𝓝 (Y w)):=by
    simpa only [F,Y,Pi.add_apply,sub_add_cancel] using (conv.tendsto_at hw).add centers
  have sY:ContDiffAt ℝ ∞ Y 0:=(sX _ zeroIn).contDiffAt.add contDiffAt_const
  have inj:Injective (fderiv ℝ Y 0):=by
    rw [show fderiv ℝ Y 0=fderiv ℝ X 0 from ((sX _ zeroIn).differentiableAt.hasFDerivAt.add_const _).fderiv]
    exact (der _ zeroIn).2.1
  have minY:coordinateMeanCurvature Y 0=0:=by
    simpa only [Y,one_smul,sub_neg_eq_add] using coordinate_minimal_dilation_translation (a:=(1:ℝ)) one_ne_zero (-c) (der _ zeroIn).2.2
  have proj (z:ℂ) (f:ℂ→ℝ):π (euclideanGraph f z)=z:=rfl
  apply minimal_graph_regular_of_immersed_germ sY inj minY dv (by simpa only [Y,zero,zero_add] using proj p v)
  filter_upwards [ball_mem_nhds (0:ℂ) (by positivity : 0<R/64)] with w hw
  let q:=π (Y w)
  have qp:Tendsto (fun i=>φ i w) (l:Filter ι) (𝓝 q):=(π.continuous.tendsto _).comp (convY w hw)
  have sp(i:ι):φ i w∈ball p (R/2):=(charts i w hw).1
  have hq:q∈closedBall p (R/2):=isClosed_closedBall.mem_of_tendsto qp (Eventually.of_forall (fun i=>ball_subset_closedBall (sp i)))
  have small: R/2<R:=half_lt_self rp
  have inner:q∈ball p R:=closedBall_subset_ball small hq
  have zlim:=physical_uniform_limit_on_moving_parameters hu (vc.continuousAt (isOpen_ball.mem_nhds inner)) qp
    (Eventually.of_forall (fun i=>ball_subset_ball small.le (sp i)))
  have hi:Tendsto (fun i=>u i (φ i w)) (l:Filter ι) (𝓝 (Y w 2)):=(continuous_apply 2 |>.tendsto _).comp (convY w hw)
  have eq:v q=Y w 2:=tendsto_nhds_unique zlim hi
  funext j
  fin_cases j
  · rfl
  · rfl
  · exact eq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.minimal_graph_uniform_limit_is_classical
