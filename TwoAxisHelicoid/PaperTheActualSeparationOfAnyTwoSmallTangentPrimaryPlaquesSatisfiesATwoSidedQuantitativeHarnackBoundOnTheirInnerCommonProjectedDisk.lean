import TwoAxisHelicoid.PaperTheTruePhysicalHeightOfEveryTransverseRegularPrimaryPlaqueIsAnAnalyticClassicalCartesianMinimalGraphOnItsActualOpenProjectedBase
import TwoAxisHelicoid.MinimalGraphDivergenceDifference
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace NNReal
namespace ActualTangentGraphPlaque
variable {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    {A:BlowdownRegularAtlas s a l S L}{n:E3}{un:‖n‖=1}{B:Set ℂ}{x y:E3}

theorem actual_cartesian_height_gradient_bound_of_quarter_lipschitz
    (G:ActualTangentGraphPlaque A n un B x)(op:IsOpen B)
    (slope:∀u v:B,|inner ℝ n (G.space u)-inner ℝ n (G.space v)|≤(1/4)*dist u.val v.val)
    {z:ℂ}(hz:z∈B):
    fderiv ℝ G.physicalHeight z 1 ^ 2+fderiv ℝ G.physicalHeight z Complex.I ^ 2≤1/4:=by
  let c:ℝ≥0:=⟨1/4,by norm_num⟩
  have lip:LipschitzOnWith c G.physicalHeight B:=LipschitzOnWith.of_dist_le_mul fun u hu v hv=>by
    rw [Real.dist_eq,G.height_on_base hu,G.height_on_base hv]
    exact slope ⟨u,hu⟩ ⟨v,hv⟩
  have nd:‖fderiv ℝ G.physicalHeight z‖≤1/4:=norm_fderiv_le_of_lipschitzOn ℝ (op.mem_nhds hz) lip
  have unit(v:ℂ)(nv:‖v‖=1):|fderiv ℝ G.physicalHeight z v|≤1/4:=by
    have vv:=(fderiv ℝ G.physicalHeight z).le_opNorm v
    simpa only [Real.norm_eq_abs,nv,mul_one] using vv.trans (mul_le_mul_of_nonneg_right nd (norm_nonneg v))
  have f:=abs_le.mp (unit 1 norm_one)
  have g:=abs_le.mp (unit Complex.I Complex.norm_I)
  nlinarith only [mul_nonneg (sub_nonneg.mpr f.2) (sub_nonneg.mpr f.1),mul_nonneg (sub_nonneg.mpr g.2) (sub_nonneg.mpr g.1)]

theorem physical_height_separation_harnack_on_a_common_inner_projected_disk
    [PreconnectedSpace B](G:ActualTangentGraphPlaque A n un B x)(J:ActualTangentGraphPlaque A n un B y)(op:IsOpen B)
    (gs:∀u v:B,|inner ℝ n (G.space u)-inner ℝ n (G.space v)|≤(1/4)*dist u.val v.val)
    (js:∀u v:B,|inner ℝ n (J.space u)-inner ℝ n (J.space v)|≤(1/4)*dist u.val v.val)
    {c:ℂ}{r:ℝ}(rp:0<r)(closed:closedBall c r⊆B){u v:ℂ}(hu:u∈ball c (r/2))(hv:v∈ball c (r/2)):
    |J.physicalHeight u-G.physicalHeight u| ≤ minimalGraphSeparationHarnackConstant*|J.physicalHeight v-G.physicalHeight v|:=by
  have sub:ball c (r/2)⊆B:=(ball_subset_ball (half_le_self rp.le)).trans (ball_subset_closedBall.trans closed)
  have ub:=sub hu
  have vb:=sub hv
  have compare {x y:E3}(G:ActualTangentGraphPlaque A n un B x)(J:ActualTangentGraphPlaque A n un B y)
      (gs:∀u v:B,|inner ℝ n (G.space u)-inner ℝ n (G.space v)|≤(1/4)*dist u.val v.val)
      (js:∀u v:B,|inner ℝ n (J.space u)-inner ℝ n (J.space v)|≤(1/4)*dist u.val v.val)
      (order:G.physicalHeight v < J.physicalHeight v):
      |J.physicalHeight u-G.physicalHeight u| ≤ minimalGraphSeparationHarnackConstant*|J.physicalHeight v-G.physicalHeight v|:=by
    rw [G.height_on_base vb,J.height_on_base vb] at order
    have all(w:ℂ)(wb:w∈B):G.physicalHeight w < J.physicalHeight w:=by
      rw [G.height_on_base wb,J.height_on_base wb];exact G.strictly_ordered_throughout_of_order_at_one_point J order _
    rw [abs_of_pos (sub_pos.mpr (all u ub)),abs_of_pos (sub_pos.mpr (all v vb))]
    exact minimal_graph_separation_harnack op rp closed
      (fun q hq=>(G.analytic_cartesian_minimal_height op hq).1.contDiffAt)
      (fun q hq=>(J.analytic_cartesian_minimal_height op hq).1.contDiffAt)
      (fun q hq=>(G.analytic_cartesian_minimal_height op hq).2)
      (fun q hq=>(J.analytic_cartesian_minimal_height op hq).2)
      (fun q hq=>G.actual_cartesian_height_gradient_bound_of_quarter_lipschitz op gs hq)
      (fun q hq=>J.actual_cartesian_height_gradient_bound_of_quarter_lipschitz op js hq)
      (fun q hq=>all q (closed (ball_subset_closedBall hq))) hu hv
  rcases lt_trichotomy (G.physicalHeight v) (J.physicalHeight v) with lt|eq|gt
  · exact compare G J gs js lt
  · rw [G.height_on_base vb,J.height_on_base vb] at eq
    have same:=G.equal_everywhere_of_contact J (G.equal_space_of_equal_height J eq) ⟨u,ub⟩
    rw [G.height_on_base ub,J.height_on_base ub,same,sub_self,abs_zero,G.height_on_base vb,J.height_on_base vb,eq,sub_self,abs_zero,mul_zero]
  · simpa only [abs_sub_comm (G.physicalHeight u) (J.physicalHeight u),abs_sub_comm (G.physicalHeight v) (J.physicalHeight v)] using compare J G js gs gt
end ActualTangentGraphPlaque
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualTangentGraphPlaque.physical_height_separation_harnack_on_a_common_inner_projected_disk
