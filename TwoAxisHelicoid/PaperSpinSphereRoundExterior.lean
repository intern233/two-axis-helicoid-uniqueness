import TwoAxisHelicoid.PaperSpinSphericalCutAssembly

noncomputable section
namespace TwoAxisHelicoid.Paper.SpinRiemannSphere
open Set Function Topology Metric Manifold Complex
open scoped Manifold ContDiff

theorem exterior_zero_disk_image (a:ℝ) (ap:0<a) {r:ℝ} (rp:0<r) :
    ((exteriorDisk 0 a ap).chart.symm '' ball (0:ℂ) r) = (finite '' closedBall (0:ℂ) r⁻¹)ᶜ := by
  ext p
  cases p using OnePoint.rec with
  | infty=>
    constructor
    · rintro _ ⟨z,_,eq⟩
      exact OnePoint.coe_ne_infty z eq
    · intro _
      exact ⟨0,mem_ball_self rp,exterior_parameter_inverse_zero 0⟩
  | coe z=>
    have out:finite z∈(finite '' closedBall (0:ℂ) r⁻¹)ᶜ ↔ r⁻¹<‖z‖:=by
      constructor
      · intro n;by_contra! h
        exact n ⟨z,by simpa only [mem_closedBall,dist_zero_right] using h,rfl⟩
      · rintro h ⟨u,hu,eq⟩
        have uz:u=z:=OnePoint.coe_injective eq
        subst u
        exact (not_le_of_gt h) (by simpa only [mem_closedBall,dist_zero_right] using hu)
    change finite z∈_ ↔ finite z∈(finite '' closedBall (0:ℂ) r⁻¹)ᶜ
    rw [out]
    constructor
    · rintro ⟨w,hw,hit⟩
      change (exteriorParameter 0).symm w=finite z at hit
      have nz:w≠0:=by intro eq;rw [eq,exterior_parameter_inverse_zero] at hit;exact OnePoint.infty_ne_coe z hit
      rw [exterior_parameter_inverse 0 nz,add_zero] at hit
      have zw:w⁻¹=z:=OnePoint.coe_injective hit
      rw [←zw,norm_inv]
      exact (inv_lt_inv₀ rp (norm_pos_iff.mpr nz)).mpr (by simpa only [mem_ball,dist_zero_right] using hw)
    · intro h
      have zpos:0<‖z‖:=(inv_pos.mpr rp).trans h
      have nz:z≠0:=norm_pos_iff.mp zpos
      refine ⟨z⁻¹,?_,?_⟩
      · rw [mem_ball,dist_zero_right,norm_inv,←inv_inv r,inv_lt_inv₀ zpos (inv_pos.mpr rp)];exact h
      · change (exteriorParameter 0).symm z⁻¹=finite z
        rw [exterior_parameter_inverse 0 (inv_ne_zero nz),inv_inv,add_zero]

end TwoAxisHelicoid.Paper.SpinRiemannSphere

#print axioms TwoAxisHelicoid.Paper.SpinRiemannSphere.exterior_zero_disk_image
