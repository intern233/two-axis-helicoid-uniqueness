import TwoAxisHelicoid.PaperParabolicDirectionalRules
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex
open scoped ContDiff
theorem parabolicD_differentiable {w:ℂ→ℝ} {z:ℂ} (sm:ContDiffAt ℝ 2 w z) (i:Fin 2):
    DifferentiableAt ℝ (parabolicD i w) z:=by
  let E:(ℂ→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ (parabolicBasis i)
  exact E.differentiableAt.comp z ((sm.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))

theorem parabolicOp_linear_sub (a:ℂ→Fin 2→Fin 2→ℝ) (b:ℂ→Fin 2→ℝ) (c:ℝ) {f w:ℂ→ℝ} {z:ℂ}
    (fs:ContDiffAt ℝ 2 f z) (ws:ContDiffAt ℝ 2 w z):
    parabolicOp a b (fun x=>c*f x-w x) z=c*parabolicOp a b f z-parabolicOp a b w z:=by
  have first {q:ℂ} (i:Fin 2) (fd:ContDiffAt ℝ 2 f q) (wd:ContDiffAt ℝ 2 w q):
      parabolicD i (fun x=>c*f x-w x) q=c*parabolicD i f q-parabolicD i w q:=by
    have d:=fd.differentiableAt (by norm_num)
    rw [parabolicD_sub i (d.const_mul c) (wd.differentiableAt (by norm_num)),parabolicD_scale i c d]
  have second (i j:Fin 2):parabolicD i (parabolicD j (fun x=>c*f x-w x)) z=c*parabolicD i (parabolicD j f) z-parabolicD i (parabolicD j w) z:=by
    have localEq:parabolicD j (fun x=>c*f x-w x)=ᶠ[𝓝 z] (fun q=>c*parabolicD j f q-parabolicD j w q):=by
      filter_upwards [fs.eventually (by norm_num),ws.eventually (by norm_num)] with q fd wd using first j fd wd
    have df:=parabolicD_differentiable fs j
    have dw:=parabolicD_differentiable ws j
    calc _=parabolicD i (fun q=>c*parabolicD j f q-parabolicD j w q) z:=congrArg (fun L:ℂ→L[ℝ]ℝ=>L (parabolicBasis i)) (localEq.fderiv_eq (𝕜:=ℝ))
         _=_:=by rw [parabolicD_sub i (df.const_mul c) dw,parabolicD_scale i c df]
  simp only [parabolicOp,Fin.sum_univ_two,second,first _ fs ws];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolicOp_linear_sub
