import TwoAxisHelicoid.MinimalCurvatureProjectionSection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A fixed fraction of a physical annulus remains in a fixed cone disjoint
from the axis. The estimates use the genuine orthogonal projection. -/
theorem comparable_equatorial_cylinders_allow_uniform_balls_off_the_axis
    {m x y:SurfaceEuclideanSpace}(unit:‖m‖=1){r:ℝ}(rp:0<r)
    (lower:r/2≤‖fixedNormalProjection m x‖)(upper:‖fixedNormalProjection m x‖≤2*r)
    (height:|inner ℝ x m|≤r)(near:dist y x<r/8):
    r/4<‖y‖ ∧ (1/16:ℝ)<‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖:=by
  let P:=fixedNormalProjection m
  have contr(u:SurfaceEuclideanSpace):‖P u‖≤‖u‖:=by
    rw [show P u=projectedTangentVelocity u m from fixedNormalProjection_apply _ _]
    exact projectedTangentVelocity_norm_le _ unit
  have err:‖P x-P y‖<r/8:=by
    rw [←map_sub]
    exact (contr _).trans_lt (by simpa only [←dist_eq_norm,dist_comm x y] using near)
  have tri:=norm_le_norm_sub_add (P x) (P y)
  have yl:r/4<‖P y‖:=by linarith only [lower,tri,err,rp]
  have ybig:=yl.trans_le (contr y)
  refine ⟨ybig,?_⟩
  have eqx:x=P x+inner ℝ x m • m:=by
    rw [show P x=projectedTangentVelocity x m from fixedNormalProjection_apply _ _,projectedTangentVelocity,sub_add_cancel]
  have xb:‖x‖≤3*r:=by
    calc ‖x‖=‖P x+inner ℝ x m • m‖:=congrArg norm eqx
         _≤‖P x‖+|inner ℝ x m|:=by simpa only [norm_smul,Real.norm_eq_abs,unit,mul_one] using norm_add_le (P x) (inner ℝ x m • m)
         _≤3*r:=by linarith only [upper,height]
  have yb:‖y‖<4*r:=by
    have h:=norm_le_norm_sub_add y x
    rw [←dist_eq_norm] at h
    linarith only [h,xb,near,rp]
  have yp:0<‖y‖:=lt_trans (by linarith : 0<r/4) ybig
  change (1/16:ℝ)<‖projectedTangentVelocity (‖y‖⁻¹ • y) m‖
  rw [←fixedNormalProjection_apply,map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr yp.le),←div_eq_inv_mul]
  apply (lt_div_iff₀ yp).mpr
  change (1/16:ℝ)*‖y‖<‖P y‖
  linarith only [yb,yl]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.comparable_equatorial_cylinders_allow_uniform_balls_off_the_axis
