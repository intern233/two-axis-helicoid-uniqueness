import TwoAxisHelicoid.PaperAllOriginalTangentPlanesBecomeUniformlyParallelToEachGenuineSecondarySingularPlaneInsideSufficientlyThinConesExteriorToItsPuncture
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
theorem if_all_unit_tangent_height_derivatives_are_less_than_one_half_the_true_unit_normal_has_axial_component_at_least_one_half
    {n ν:E3}(un:‖n‖=1)(uv:‖ν‖=1)
    (bound:∀u:normalReferencePlane ν,‖u‖=1→|inner ℝ n (u:E3)|<1/2):1/2≤|inner ℝ n ν|:=by
  by_contra! bad
  let h:=inner ℝ n ν
  let W:=n-h • ν
  have perp:inner ℝ W ν=0:=by simp only [W,h,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,uv,one_pow,mul_one,sub_self]
  have sum:W+h • ν=n:=sub_add_cancel _ _
  have triangle:=norm_add_le W (h • ν)
  rw [sum,un,norm_smul,Real.norm_eq_abs,uv,mul_one] at triangle
  have large:1/2<‖W‖:=by change |h|<1/2 at bad;linarith only [triangle,bad]
  have wp:0<‖W‖:=by linarith only [large]
  let u:normalReferencePlane ν:=⟨‖W‖⁻¹ • W,(normalReferencePlane_mem _ _).mpr (by rw [real_inner_smul_left,perp,mul_zero])⟩
  have norm:‖u‖=1:=by change ‖‖W‖⁻¹ • W‖=1;rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr wp).le,inv_mul_cancel₀ wp.ne']
  have agree:inner ℝ n W=‖W‖^2:=by
    calc
      inner ℝ n W=inner ℝ (W+h • ν) W:=by rw [sum]
      _ = ‖W‖^2:=by rw [inner_add_left,real_inner_smul_left,real_inner_comm W ν,perp,mul_zero,add_zero,real_inner_self_eq_norm_sq]
  have value:inner ℝ n (u:E3)=‖W‖:=by
    change inner ℝ n (‖W‖⁻¹ • W)=‖W‖
    rw [real_inner_smul_right,agree]
    field_simp
  have small:=bound u norm
  rw [value,abs_of_pos wp] at small
  exact small.not_ge large.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.if_all_unit_tangent_height_derivatives_are_less_than_one_half_the_true_unit_normal_has_axial_component_at_least_one_half
