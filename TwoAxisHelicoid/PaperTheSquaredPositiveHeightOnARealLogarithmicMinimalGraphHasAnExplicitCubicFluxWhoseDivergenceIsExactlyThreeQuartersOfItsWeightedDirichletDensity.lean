import TwoAxisHelicoid.PaperTheSquaredAndCubedPositiveTruncationsOfARealHeightAreContinuouslyDifferentiableWithExplicitDerivativesAtTheTrueCutLevel
import TwoAxisHelicoid.SublinearSeparationLogEnergy
import TwoAxisHelicoid.SublinearSeparationLogEquation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex
open scoped ContDiff
theorem on_one_actual_logarithmic_minimal_graph_the_squared_cut_height_has_exact_weighted_energy_divergence_and_radial_flux
    (h:ℂ→ℝ)(b:ℝ){z:ℂ}(sm:ContDiffAt ℝ 2 h z)(minimal:SublinearSepLogMinimal h z):
    let a:=fun w:ℂ=>max (h w-b) 0
    let v:=fun w:ℂ=>(a w)^2
    let fx:=fun w:ℂ=>(a w)^3*sublinearSepLogFluxX h w
    let fy:=fun w:ℂ=>(a w)^3*sublinearSepLogFluxY h w
    ContDiffAt ℝ 1 v z ∧ ContDiffAt ℝ 1 fx z ∧ ContDiffAt ℝ 1 fy z ∧
    (∀w:ℂ,fderiv ℝ v z w=2*a z*fderiv ℝ h z w) ∧
    2*fx z = v z*fderiv ℝ v z 1/sublinearSepLogWeight h z ∧
    2*fy z = v z*fderiv ℝ v z I/sublinearSepLogWeight h z ∧
    fderiv ℝ fx z 1+fderiv ℝ fy z I=(3/4)*sublinearSepGradSq v z/sublinearSepLogWeight h z:=by
  intro a v fx fy
  let k:=fun w:ℂ=>h w-b
  let u:=fun w:ℂ=>(a w)^3
  have ks:ContDiffAt ℝ 1 k z:=(sm.of_le (by norm_num)).sub contDiffAt_const
  have kd:HasFDerivAt k (fderiv ℝ h z) z:=(sm.differentiableAt (by norm_num)).hasFDerivAt.sub_const b
  obtain ⟨d2,c2⟩:=positive_part_to_any_integral_power_at_least_two_is_continuously_differentiable_with_its_exact_derivative_at_every_real_level 0
  obtain ⟨d3,c3⟩:=positive_part_to_any_integral_power_at_least_two_is_continuously_differentiable_with_its_exact_derivative_at_every_real_level 1
  have vs:ContDiffAt ℝ 1 v z:=c2.contDiffAt.comp z ks
  have us:ContDiffAt ℝ 1 u z:=c3.contDiffAt.comp z ks
  have vd:HasFDerivAt v ((2*a z) • fderiv ℝ h z) z:=by
    simpa only [v,a,k,comp_def,Nat.cast_zero,zero_add,pow_one] using! (d2 (k z)).comp_hasFDerivAt z kd
  have ud:HasFDerivAt u ((3*(a z)^2) • fderiv ℝ h z) z:=by
    simpa only [u,a,k,comp_def,Nat.cast_one,show (1:ℝ)+2=3 by norm_num] using! (d3 (k z)).comp_hasFDerivAt z kd
  obtain ⟨xs,ys⟩:=sublinear_sep_log_flux_contDiffAt sm
  have dv(w:ℂ):fderiv ℝ v z w=2*a z*fderiv ℝ h z w:=by rw [vd.fderiv];rfl
  refine ⟨vs,us.mul xs,us.mul ys,dv,?_,?_,?_⟩
  · dsimp only [fx,v,sublinearSepLogFluxX]
    rw [dv];ring
  · dsimp only [fy,v,sublinearSepLogFluxY]
    rw [dv];ring
  · have dx: fderiv ℝ fx z 1 = u z*fderiv ℝ (sublinearSepLogFluxX h) z 1+sublinearSepLogFluxX h z*(3*(a z)^2*fderiv ℝ h z 1):=by
      change fderiv ℝ (u*sublinearSepLogFluxX h) z 1=_
      rw [(ud.mul (xs.differentiableAt (by norm_num)).hasFDerivAt).fderiv];rfl
    have dy: fderiv ℝ fy z I = u z*fderiv ℝ (sublinearSepLogFluxY h) z I+sublinearSepLogFluxY h z*(3*(a z)^2*fderiv ℝ h z I):=by
      change fderiv ℝ (u*sublinearSepLogFluxY h) z I=_
      rw [(ud.mul (ys.differentiableAt (by norm_num)).hasFDerivAt).fderiv];rfl
    rw [dx,dy,sublinearSepGradSq,dv,dv]
    unfold SublinearSepLogMinimal at minimal
    rw [sublinearSepLogFluxX,sublinearSepLogFluxY]
    linear_combination (u z)*minimal
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_one_actual_logarithmic_minimal_graph_the_squared_cut_height_has_exact_weighted_energy_divergence_and_radial_flux
