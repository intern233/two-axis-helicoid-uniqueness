import TwoAxisHelicoid.PaperTranslatedLogRadiusIsSubharmonicInTheTrueAxialDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric Matrix InnerProductSpace Laplacian
open scoped ContDiff Topology RealInnerProductSpace

theorem TrueAxisDiameterParameter.translated_log_dist_analytic_subharmonic
    {D:Set E3}{m:E3}{t:ℝ}{J:Set ℝ}(h:TrueAxisDiameterParameter D m t J)(p:E3){z:ℂ}
    (hz:z∈complexUnitDisk)(away:h.W (h.forward z)≠p):
    let v:=fun w=>Real.log ‖h.W (h.forward w)-p‖
    AnalyticAt ℝ v z ∧ 0≤(Δ v) z:=by
  refine ⟨?_,(h.translated_log_dist_is_subharmonic p hz away).2⟩
  let X:=fun w=>h.W (h.forward w)-p
  have hh:HarmonicAt X z:=(h.forward_physical_geometry hz).1.sub (harmonicAt_const p)
  let f (i:Fin 3) (w:ℂ):=X w i
  have an(i:Fin 3):AnalyticAt ℝ (f i) z:=_root_.HarmonicAt.analyticAt ((hh.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM (ContinuousLinearMap.proj i))
  let Q:=fun w:ℂ=>f 0 w*f 0 w+f 1 w*f 1 w+f 2 w*f 2 w
  have eq(w:ℂ):Q w=‖X w‖^2:=by
    rw [←real_inner_self_eq_norm_sq,inner_eq_dot];simp only [Q,f,dotProduct,Fin.sum_univ_three]
  have aq:AnalyticAt ℝ Q z:=((an 0).mul (an 0)).add ((an 1).mul (an 1)) |>.add ((an 2).mul (an 2))
  have pos:0<Q z:=by rw [eq];exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr away))
  have id:(fun w=>Real.log ‖X w‖)=fun w=>(1/2:ℝ)*Real.log (Q w):=funext fun w=>by rw [eq,Real.log_pow];push_cast;ring
  change AnalyticAt ℝ (fun w=>Real.log ‖X w‖) z
  rw [id]
  exact analyticAt_const.mul ((analyticAt_log pos).comp aq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TrueAxisDiameterParameter.translated_log_dist_analytic_subharmonic
