import TwoAxisHelicoid.PaperBothOpenMaterialSidesReachEachTrueFirstMergerMark
import Mathlib.Analysis.Normed.Affine.AddTorsor
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology ContDiff Manifold NNReal

/-- Two material sets whose closures contain the same original point can
be joined by a genuine original arc in any prescribed neighborhood, with
arbitrarily small Lipschitz constant after any fixed physical rescaling. -/
theorem short_physical_arc_between_two_material_sets_approaching_same_point
    (s:PaperSurface)(a:ℝ)(o:s.carrier){P Q:Set s.carrier}(hp:o∈closure P)(hq:o∈closure Q)
    {U:Set s.carrier}(near:U∈𝓝 o)(ε:ℝ≥0)(ep:0<ε):
    ∃γ:unitInterval→s.carrier,Continuous γ ∧ γ 0∈P ∧ γ 1∈Q ∧ (∀t,γ t∈U) ∧
      LipschitzWith ε (fun t=>a • coordinateToEuclidean (s.position (γ t))):=by
  let e:=chartAt ℂ o
  let z:=e o
  let X:=fun w:ℂ=>a • coordinateToEuclidean (s.position (e.symm w))
  have os:o∈e.source:=mem_chart_source ℂ o
  have zt:z∈e.target:=e.map_source os
  have back:e.symm z=o:=e.left_inv os
  have sx:ContDiffAt ℝ 1 X z:=(coordinateToEuclidean.contDiff.contDiffAt.comp z ((s.regular_charts o z zt).1.of_le (by simp))).const_smul a
  obtain ⟨K,W,nw,lip⟩:=sx.exists_lipschitzOnWith
  have cv:Tendsto e.symm (𝓝 z) (𝓝 o):=by simpa only [back] using (e.continuousAt_symm zt).tendsto
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp (inter_mem nw (inter_mem (e.open_target.mem_nhds zt) (cv.eventually near)))
  let d:=min r ((ε:ℝ)/(2*((K:ℝ)+1)))
  have dp:0<d:=lt_min rp (div_pos (show 0<(ε:ℝ) from ep) (by positivity))
  have small:2*d*((K:ℝ)+1)≤(ε:ℝ):=by
    have hm:= (le_div_iff₀ (show 0<2*((K:ℝ)+1) by positivity)).mp (min_le_right r ((ε:ℝ)/(2*((K:ℝ)+1))))
    change 2*d*((K:ℝ)+1)≤(ε:ℝ)
    dsimp [d]
    linarith only [hm]
  have ballIn:ball z d⊆W∩(e.target∩e.symm ⁻¹' U):=(ball_subset_ball (min_le_left _ _)).trans inside
  have n: e.source ∩ e ⁻¹' ball z d ∈𝓝 o:=inter_mem (e.open_source.mem_nhds os) ((e.continuousAt os).eventually (ball_mem_nhds _ dp))
  obtain ⟨p,⟨ps,pp⟩,pin⟩:=mem_closure_iff_nhds.mp hp _ n
  obtain ⟨q,⟨qs,qp⟩,qin⟩:=mem_closure_iff_nhds.mp hq _ n
  let line:=fun t:unitInterval=>AffineMap.lineMap (e p) (e q) (t:ℝ)
  have ln:Continuous line:=by fun_prop
  have dome(t:unitInterval):line t∈ball z d:=(convex_ball z d).lineMap_mem pp qp t.property
  let γ:=e.symm ∘ line
  have cγ:Continuous γ:=e.continuousOn_symm.comp_continuous ln (fun t=>(ballIn (dome t)).2.1)
  have lp:line 0=e p:=by simp [line]
  have lq:line 1=e q:=by simp [line]
  refine ⟨γ,cγ,by simpa only [γ,comp_apply,lp,e.left_inv ps] using pin,
    by simpa only [γ,comp_apply,lq,e.left_inv qs] using qin,fun t=>(ballIn (dome t)).2.2,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro t v
  have nd:dist (e p) (e q)≤2*d:=by
    have tri:=dist_triangle (e p) z (e q)
    rw [dist_comm z (e q)] at tri
    linarith [(mem_ball.mp pp),(mem_ball.mp qp)]
  have bd:=lip.dist_le_mul (line t) (ballIn (dome t)).1 (line v) (ballIn (dome v)).1
  have ld:dist (line t) (line v)=dist t v*dist (e p) (e q):=dist_lineMap_lineMap _ _ _ _
  rw [ld] at bd
  change dist (X (line t)) (X (line v))≤(ε:ℝ)*dist t v
  have factor:(K:ℝ)*dist (e p) (e q)≤(ε:ℝ):=(mul_le_mul_of_nonneg_left nd K.coe_nonneg).trans (by nlinarith only [small,dp])
  exact bd.trans (by nlinarith only [mul_le_mul_of_nonneg_right factor (dist_nonneg (x:=t) (y:=v))])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.short_physical_arc_between_two_material_sets_approaching_same_point

