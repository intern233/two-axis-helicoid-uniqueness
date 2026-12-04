import TwoAxisHelicoid.PaperSpinJoukowskiCapMembership
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinRiemannSphere
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold

theorem affineDisk_closed (c:ℂ) {R:ℝ} (h:0<R) (r:ℝ): (affineDisk c R h).disk r=finite '' closedBall c r:=by
  ext p;constructor
  · rintro ⟨z,hz,rfl⟩
    have shift:z+c∈closedBall c r:=by simpa only [mem_closedBall,dist_eq_norm,sub_zero,add_sub_cancel_right] using hz
    exact ⟨z+c,shift,(affine_parameter_inverse c z).symm⟩
  · rintro ⟨x,hx,rfl⟩
    have tx:x-c∈closedBall 0 r:=by simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hx
    exact ⟨x-c,tx,(affine_parameter_inverse c (x-c)).trans (congrArg finite (sub_add_cancel ..))⟩

theorem affineDisk_open (c:ℂ) {R:ℝ} (h:0<R) (r:ℝ):spinDiskInterior (affineDisk c R h) r=finite '' ball c r:=by
  ext p;constructor
  · rintro ⟨z,hz,rfl⟩
    have shift:z+c∈ball c r:=by simpa only [mem_ball,dist_eq_norm,sub_zero,add_sub_cancel_right] using hz
    exact ⟨z+c,shift,(affine_parameter_inverse c z).symm⟩
  · rintro ⟨x,hx,rfl⟩
    have tx:x-c∈ball 0 r:=by simpa only [mem_ball,dist_eq_norm,sub_zero] using hx
    exact ⟨x-c,tx,(affine_parameter_inverse c (x-c)).trans (congrArg finite (sub_add_cancel ..))⟩

theorem exteriorDisk_closed_finite (c x:ℂ) {R:ℝ} (h:0<R) {r:ℝ} (rp:0<r):
    finite x∈(exteriorDisk c R h).disk r⁻¹ ↔ r≤dist x c:=by
  constructor
  · rintro ⟨z,hz,e⟩
    by_cases nz:z=0
    · subst z
      exact False.elim (OnePoint.infty_ne_coe x ((exterior_parameter_inverse_zero c).symm.trans e))
    · have eq:z⁻¹+c=x:=OnePoint.coe_injective ((exterior_parameter_inverse c nz).symm.trans e)
      rw [←eq,dist_eq_norm,add_sub_cancel_right,norm_inv]
      have nh:‖z‖≤r⁻¹:=by simpa only [mem_closedBall,dist_zero_right] using hz
      exact (le_inv_comm₀ rp (norm_pos_iff.mpr nz)).mpr nh
  · intro far
    have nx:x-c≠0:=norm_pos_iff.mp (rp.trans_le (dist_eq_norm x c ▸ far))
    have bc:(x-c)⁻¹∈closedBall (0:ℂ) r⁻¹:=by
      rw [mem_closedBall,dist_zero_right,norm_inv]
      exact inv_anti₀ rp (dist_eq_norm x c ▸ far)
    exact ⟨(x-c)⁻¹,bc,(exterior_parameter_inverse c (inv_ne_zero nx)).trans (by rw [inv_inv,sub_add_cancel])⟩

theorem exteriorDisk_open_finite (c x:ℂ) {R:ℝ} (h:0<R) {r:ℝ} (rp:0<r):
    finite x∈spinDiskInterior (exteriorDisk c R h) r⁻¹ ↔ r<dist x c:=by
  constructor
  · rintro ⟨z,hz,e⟩
    by_cases nz:z=0
    · subst z
      exact False.elim (OnePoint.infty_ne_coe x ((exterior_parameter_inverse_zero c).symm.trans e))
    · have eq:z⁻¹+c=x:=OnePoint.coe_injective ((exterior_parameter_inverse c nz).symm.trans e)
      rw [←eq,dist_eq_norm,add_sub_cancel_right,norm_inv]
      have nh:‖z‖<r⁻¹:=by simpa only [mem_ball,dist_zero_right] using hz
      exact (lt_inv_comm₀ rp (norm_pos_iff.mpr nz)).mpr nh
  · intro far
    have nx:x-c≠0:=norm_pos_iff.mp (rp.trans (dist_eq_norm x c ▸ far))
    have bc:(x-c)⁻¹∈ball (0:ℂ) r⁻¹:=by
      rw [mem_ball,dist_zero_right,norm_inv]
      exact inv_strictAnti₀ rp (dist_eq_norm x c ▸ far)
    exact ⟨(x-c)⁻¹,bc,(exterior_parameter_inverse c (inv_ne_zero nx)).trans (by rw [inv_inv,sub_add_cancel])⟩

theorem exteriorDisk_contains_infinity (c:ℂ) {R:ℝ} (h:0<R) {r:ℝ} (rp:0<r):
    infinity∈spinDiskInterior (exteriorDisk c R h) r:=⟨0,mem_ball_self rp,exterior_parameter_inverse_zero c⟩

end TwoAxisHelicoid.Paper.SpinRiemannSphere
#print axioms TwoAxisHelicoid.Paper.SpinRiemannSphere.exteriorDisk_open_finite
#print axioms TwoAxisHelicoid.Paper.SpinRiemannSphere.exteriorDisk_closed_finite
