import TwoAxisHelicoid.PaperSpinBasedPolarInverses
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff Manifold
local notation "R2" => ℝ × ℝ

def spinCylinderPuncturedPlane:SpinPhysicalCylinder≃ₜ{z:ℂ // z≠0} where
  toFun:=fun p=>⟨Real.exp p.2 • orientationRay p.1,smul_ne_zero (Real.exp_pos _).ne' (orientationRay_ne_zero _)⟩
  invFun:=fun z=>(planeOrientationDirection z.val,Real.log ‖z.val‖)
  left_inv p:=by
    apply Prod.ext
    · exact planeOrientationDirection_scaled_ray (Real.exp_pos p.2) p.1
    · change Real.log ‖Real.exp p.2 • orientationRay p.1‖=p.2
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,orientationRay_norm,mul_one,Real.log_exp]
  right_inv z:=by
    apply Subtype.ext
    change Real.exp (Real.log ‖z.val‖) • orientationRay (planeOrientationDirection z.val)=z.val
    rw [Real.exp_log (norm_pos_iff.mpr z.property)]
    exact planeOrientationDirection_reconstruct z.property
  continuous_toFun:=((Real.continuous_exp.comp continuous_snd).smul (orientationRay_continuous.comp continuous_fst)).subtype_mk _
  continuous_invFun:=by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ((planeOrientationDirection_continuousAt z.property).comp continuous_subtype_val.continuousAt).prodMk
      ((Real.continuousAt_log (norm_ne_zero_iff.mpr z.property)).comp (f:=fun z:{u:ℂ // u≠0}=>‖z.val‖) (continuous_norm.comp continuous_subtype_val).continuousAt)

theorem spinCylinderPuncturedPlane_projection (p:R2):
    (spinCylinderPuncturedPlane (spinCylinderProjection p)).val=spinLogPolarExp p:=by
  change Real.exp p.2 • orientationRay (p.1:OrientationCircle)=_
  rw [←spinLogPolar_ray]
  change Real.exp p.2 • Complex.exp (spinLogPolarVector (p.1,0))=Complex.exp ((p.2:ℂ)+((2*Real.pi*p.1:ℝ):ℂ)*Complex.I)
  rw [Complex.exp_add]
  have eq:spinLogPolarVector (p.1,0)=((2*Real.pi*p.1:ℝ):ℂ)*Complex.I:=by dsimp [spinLogPolarVector];simp
  rw [eq,Complex.real_smul,Complex.ofReal_exp]

theorem spinCylinderPuncturedPlane_inverse_local (p:R2) {z:ℂ} (nz:z≠0):
    spinCylinderPuncturedPlane.symm ⟨z,nz⟩=spinCylinderProjection (spinLogPolarAt p z):=by
  apply spinCylinderPuncturedPlane.injective
  apply Subtype.ext
  rw [spinCylinderPuncturedPlane.apply_symm_apply,spinCylinderPuncturedPlane_projection,spinLogPolarAt_right p nz]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCylinderPuncturedPlane
#print axioms TwoAxisHelicoid.Paper.spinCylinderPuncturedPlane_inverse_local
