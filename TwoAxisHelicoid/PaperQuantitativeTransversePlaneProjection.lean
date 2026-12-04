import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
theorem uniform_transverse_tangent_projection_bound {n ν:E3} (un:‖n‖=1) (uv:‖ν‖=1)
    {δ:ℝ} (positive:0<δ) (transverse:δ≤|inner ℝ n ν|) (v:E3) (perp:inner ℝ v ν=0):
    ‖v‖≤(1+1/δ)*‖concentrationPlaneProjection un v‖:=by
  let h:=inner ℝ v n
  let w:=v-h • n
  have ew:inner ℝ w n=0:=by simp only [w,h,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,un,one_pow,mul_one,sub_self]
  have sub:w∈normalReferencePlane n:=(normalReferencePlane_mem n _).mpr ew
  let u:normalReferencePlane n:=⟨w,sub⟩
  let E:=normalReferencePlaneCoordinates un
  have proj:concentrationPlaneInclusion un (E.symm u)=w:=by change ((E (E.symm u):normalReferencePlane n):E3)=w;rw [E.apply_symm_apply]
  have split:v=w+h • n:=(sub_add_cancel v (h • n)).symm
  have coord:concentrationPlaneProjection un v=E.symm u:=by
    calc
      _ = concentrationPlaneProjection un (concentrationPlaneInclusion un (E.symm u)+h • n):=by rw [proj,←split]
      _ = E.symm u:=by rw [map_add,map_smul,(concentrationPlaneProjection_properties un).1,(concentrationPlaneProjection_properties un).2.1,smul_zero,add_zero]
  have wn:‖w‖=‖concentrationPlaneProjection un v‖:=by rw [coord,E.symm.norm_map];rfl
  have dot:inner ℝ w ν= -(h*inner ℝ n ν):=by rw [show w=v-h • n from rfl,inner_sub_left,perp,real_inner_smul_left,zero_sub]
  have wdot:|h| * |inner ℝ n ν|≤‖w‖:=by
    have k:=abs_real_inner_le_norm w ν
    rwa [dot,abs_neg,abs_mul,uv,mul_one] at k
  have hsmall:|h|≤‖w‖/δ:=(le_div_iff₀ positive).mpr ((mul_le_mul_of_nonneg_left transverse (abs_nonneg h)).trans wdot)
  have vb:‖v‖≤‖w‖+|h|:=by calc
    _ = ‖w+h • n‖:=congrArg norm split
    _ ≤ ‖w‖+‖h • n‖:=norm_add_le _ _
    _ = _:=by rw [norm_smul,Real.norm_eq_abs,un,mul_one]
  rw [←wn]
  calc
    _ ≤ ‖w‖+|h|:=vb
    _ ≤ ‖w‖+‖w‖/δ:=by linarith only [hsmall]
    _ = _:=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_transverse_tangent_projection_bound
