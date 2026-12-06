import TwoAxisHelicoid.UTSMinimalGraphGauss
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace ContDiff
theorem in_the_true_logarithmic_projection_coordinates_the_full_height_differential_of_a_cartesian_material_graph_is_its_true_cartesian_gradient_paired_with_the_actual_exponential_velocity
    (u:ℂ→ℝ)(z:ℂ)(du:DifferentiableAt ℝ u (Complex.exp z))(v:ℂ):
    fderiv ℝ (u ∘ Complex.exp) z v=inner ℝ (utsMgGrad u (Complex.exp z)) (v*Complex.exp z) ∧
    |fderiv ℝ (u ∘ Complex.exp) z v|≤(‖Complex.exp z‖*‖utsMgGrad u (Complex.exp z)‖)*‖v‖:=by
  have ex:=((Complex.hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ)
  have now:=(du.hasFDerivAt.comp z ex).fderiv
  have id:fderiv ℝ (u ∘ Complex.exp) z v=fderiv ℝ u (Complex.exp z) (v*Complex.exp z):=by rw [now];rfl
  have inn(a b:ℂ):inner ℝ a b=a.re*b.re+a.im*b.im:=by rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im];ring
  have riesz(w:ℂ):fderiv ℝ u (Complex.exp z) w=inner ℝ (utsMgGrad u (Complex.exp z)) w:=by
    have w0:w=w.re • (1:ℂ)+w.im • I:=by apply Complex.ext <;>simp
    conv_lhs=>rw [w0,map_add,map_smul,map_smul]
    rw [inn]
    change w.re*fderiv ℝ u (Complex.exp z) 1+w.im*fderiv ℝ u (Complex.exp z) I=_;dsimp only [utsMgGrad];ring
  rw [id,riesz]
  refine ⟨rfl,(abs_real_inner_le_norm _ _).trans_eq ?_⟩
  rw [norm_mul];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_the_true_logarithmic_projection_coordinates_the_full_height_differential_of_a_cartesian_material_graph_is_its_true_cartesian_gradient_paired_with_the_actual_exponential_velocity
