import TwoAxisHelicoid.PaperParabolicEllipticMaximum
import Mathlib.Analysis.Complex.Harmonic.Analytic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Laplacian
open scoped Topology ContDiff
theorem all_first_and_second_physical_logarithmic_partial_derivatives_of_a_twice_continuously_differentiable_test_are_continuous_at_its_mark
    {f:ℂ→ℝ}{z:ℂ}(sm:ContDiffAt ℝ 2 f z)(i j:Fin 2):
    ContinuousAt (parabolicD i f) z ∧ ContinuousAt (parabolicD i (parabolicD j f)) z:=by
  have part(k:Fin 2):ContDiffAt ℝ 1 (parabolicD k f) z:=(sm.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  exact ⟨(part i).continuousAt,((part j).fderiv_right (m:=0) (by norm_num) |>.clm_apply (contDiffAt_const (c:=parabolicBasis i))).continuousAt⟩
theorem real_logarithmic_coordinate_trace_is_the_euclidean_laplacian_of_any_twice_continuously_differentiable_test
    {f:ℂ→ℝ}{z:ℂ}(sm:ContDiffAt ℝ 2 f z):
    parabolicD 0 (parabolicD 0 f) z+parabolicD 1 (parabolicD 1 f) z=(Δ f) z:=by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrArg₂ (·+·) (parabolic_hessian_apply sm 1 1) (parabolic_hessian_apply sm I I)
theorem any_sequence_of_normalized_real_logarithmic_sheet_operators_with_principal_matrix_tending_to_identity_and_drift_tending_to_zero_converges_on_smooth_tests_at_moving_material_marks_to_the_true_euclidean_laplacian
    {ι:Type*}(L:Filter ι)(q:ι→ℂ){z:ℂ}(qz:Tendsto q L (𝓝 z))
    (a:ι→ℂ→Fin 2→Fin 2→ℝ)(b:ι→ℂ→Fin 2→ℝ)
    (pa:∀i j,Tendsto (fun t=>a t (q t) i j) L (𝓝 (if i=j then 1 else 0)))
    (pb:∀i,Tendsto (fun t=>b t (q t) i) L (𝓝 0)){f:ℂ→ℝ}(sm:ContDiffAt ℝ 2 f z):
    Tendsto (fun t=>parabolicOp (a t) (b t) f (q t)) L (𝓝 ((Δ f) z)):=by
  let A(i j:Fin 2):ℝ:=if i=j then 1 else 0
  have second(i j:Fin 2):Tendsto (fun t=>parabolicD i (parabolicD j f) (q t)) L (𝓝 (parabolicD i (parabolicD j f) z)):=(all_first_and_second_physical_logarithmic_partial_derivatives_of_a_twice_continuously_differentiable_test_are_continuous_at_its_mark sm i j).2.tendsto.comp qz
  have first(i:Fin 2):Tendsto (fun t=>parabolicD i f (q t)) L (𝓝 (parabolicD i f z)):=(all_first_and_second_physical_logarithmic_partial_derivatives_of_a_twice_continuously_differentiable_test_are_continuous_at_its_mark sm i i).1.tendsto.comp qz
  have eq:(∑i:Fin 2,((∑j:Fin 2,A i j*parabolicD i (parabolicD j f) z)+0*parabolicD i f z))=(Δ f) z:=by
    rw [←real_logarithmic_coordinate_trace_is_the_euclidean_laplacian_of_any_twice_continuously_differentiable_test sm]
    norm_num [A,Fin.sum_univ_two]
  rw [←eq]
  apply tendsto_finsetSum
  intro i _
  apply Tendsto.add _ ((pb i).mul (first i))
  exact tendsto_finsetSum _ (fun j _=>(pa i j).mul (second i j))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_sequence_of_normalized_real_logarithmic_sheet_operators_with_principal_matrix_tending_to_identity_and_drift_tending_to_zero_converges_on_smooth_tests_at_moving_material_marks_to_the_true_euclidean_laplacian
