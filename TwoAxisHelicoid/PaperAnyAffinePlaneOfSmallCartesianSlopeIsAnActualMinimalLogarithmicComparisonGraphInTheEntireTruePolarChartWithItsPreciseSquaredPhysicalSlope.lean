import TwoAxisHelicoid.SublinearSeparationLogEquation
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff
theorem the_logarithmic_lift_of_every_affine_plane_solves_the_true_minimal_graph_equation_and_its_logarithmic_gradient_is_exactly_its_cartesian_slope_times_the_physical_radius (b:ℝ)(P:ℂ→L[ℝ]ℝ):
    let v:=fun z:ℂ=>b+P (Complex.exp z)
    ContDiff ℝ ∞ v ∧ ∀z:ℂ,SublinearSepLogMinimal v z ∧
      fderiv ℝ v z 1 ^ 2+fderiv ℝ v z I ^ 2=((P 1)^2+(P I)^2)*Real.exp (2*z.re):=by
  intro v
  have smooth:ContDiff ℝ ∞ v:=contDiff_const.add (P.contDiff.comp ((show ContDiff ℂ ∞ exp from Complex.contDiff_exp).restrict_scalars ℝ))
  refine ⟨smooth,?_⟩
  intro z
  let f:=fun w:ℂ=>b+P (w+Complex.exp z)
  have df(w:ℂ):HasFDerivAt f P w:=by
    simpa only [f,map_add] using (P.hasFDerivAt (x:=w)).add_const (P (Complex.exp z)) |>.const_add b
  have fs:ContDiff ℝ ∞ f:=contDiff_const.add (P.contDiff.comp (contDiff_id.add contDiff_const))
  have cs(k:ℂ):graphSlope f k=fun _=>P k:=by funext w;exact congrArg (fun D:ℂ→L[ℝ]ℝ=>D k) (df w).fderiv
  have fm:MinimalGraphEquation f 0:=by simp [MinimalGraphEquation,cs]
  have minimal:SublinearSepLogMinimal v z:=by
    apply sublinear_sep_log_minimal_of_cartesian (v:=f) (V:=univ) univ_mem ?_ (fun y _=>(df _).differentiableAt) (fs.contDiffAt.of_le (by simp)) fm
    intro y hy
    exact Eventually.of_forall fun x=>by dsimp only [f,v];rw [sub_add_cancel]
  have dv:HasFDerivAt v (P.comp (sublinearSepExpDeriv z)) z:=(P.hasFDerivAt.comp z (sublinear_sep_exp_hasFDerivAt z)).const_add b
  obtain ⟨dx,dy⟩:=sublinear_sep_rotate_apply P z
  have total:=complex_exp_norm_sq z
  refine ⟨minimal,?_⟩
  rw [dv.fderiv];simp only [ContinuousLinearMap.comp_apply,sublinear_sep_expDeriv_apply,one_mul,dx,dy]
  linear_combination ((P 1)^2+(P I)^2)*total
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.the_logarithmic_lift_of_every_affine_plane_solves_the_true_minimal_graph_equation_and_its_logarithmic_gradient_is_exactly_its_cartesian_slope_times_the_physical_radius
