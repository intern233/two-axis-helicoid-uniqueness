import TwoAxisHelicoid.PaperSpinSphereDiskNormalization
import TwoAxisHelicoid.PaperSpinCoreBoundaryDescription
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Complex
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)

theorem spin_disk_closed_parts {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] (D:SpinParamDisk Y) (r:ℝ):
    D.disk r=spinDiskInterior D r∪spinDiskBoundary D r:=by
  change D.chart.symm '' closedBall (0:ℂ) r=D.chart.symm '' ball 0 r∪D.chart.symm '' sphere 0 r
  rw [←image_union,ball_union_sphere]

def spinSphereInner:Set SpinRiemannSphere:=SpinRiemannSphere.finite '' ball (0:ℂ) 1
def spinSphereOuter:Set SpinRiemannSphere:=(SpinRiemannSphere.finite '' closedBall (0:ℂ) 1)ᶜ

theorem spinSphereOuter_inv:spinSphereOuter=SpinRiemannSphere.inversion '' spinSphereInner:=by
  ext p
  cases p using OnePoint.rec with
  | infty=>
    have y:SpinRiemannSphere.infinity∈spinSphereOuter:=by change OnePoint.infty ∉ OnePoint.some '' _;simp
    exact iff_of_true y ⟨_,⟨0,mem_ball_self zero_lt_one,rfl⟩,SpinRiemannSphere.inversion_zero⟩
  | coe z=>
    have out:SpinRiemannSphere.finite z∈spinSphereOuter ↔ 1<‖z‖:=by
      change OnePoint.some z∉OnePoint.some '' closedBall (0:ℂ) 1 ↔ _
      rw [OnePoint.coe_injective.mem_set_image,mem_closedBall,dist_zero_right,not_le]
    change SpinRiemannSphere.finite z∈spinSphereOuter ↔ SpinRiemannSphere.finite z∈SpinRiemannSphere.inversion '' spinSphereInner
    rw [out]
    constructor
    · intro h
      have nz:z≠0:=norm_pos_iff.mp (zero_lt_one.trans h)
      have small:z⁻¹∈ball (0:ℂ) 1:=by rw [mem_ball,dist_zero_right,norm_inv];exact (inv_lt_one₀ (norm_pos_iff.mpr nz)).mpr h
      exact ⟨_,⟨z⁻¹,small,rfl⟩,(SpinRiemannSphere.finite_inversion (inv_ne_zero nz)).trans (congrArg SpinRiemannSphere.finite (inv_inv z))⟩
    · rintro ⟨_,⟨v,hv,rfl⟩,e⟩
      by_cases nz:v=0
      · subst v;rw [SpinRiemannSphere.inversion_zero] at e;exact False.elim (OnePoint.infty_ne_coe z e)
      · rw [SpinRiemannSphere.finite_inversion nz] at e
        have zv:v⁻¹=z:=OnePoint.coe_injective e
        rw [←zv,norm_inv]
        have small:‖v‖<1:=by simpa only [mem_ball,dist_zero_right] using hv
        exact (one_lt_inv₀ (norm_pos_iff.mpr nz)).mpr small

theorem spinSphereInner_connected:IsPreconnected spinSphereInner:=
  (convex_ball (0:ℂ) (1:ℝ)).isPreconnected.image SpinRiemannSphere.finite OnePoint.continuous_coe.continuousOn

theorem spinSphereOuter_connected:IsPreconnected spinSphereOuter:=by
  rw [spinSphereOuter_inv];exact spinSphereInner_connected.image _ SpinRiemannSphere.inversion.continuous.continuousOn

theorem SpinParamDisk.normalize_open_disk {C:SpinParamDisk SpinRiemannSphere} {r b:ℝ} (rp:0<r) (room:r≤b)
    (N:SpinRiemannSphere≃ₘ^∞⟮Rp,Rp⟯SpinRiemannSphere)
    (act:∀z:ℂ,‖z‖≤b→N (C.chart.symm z)=SpinRiemannSphere.finite (z/(r:ℂ))):
    N '' spinDiskInterior C r=spinSphereInner:=by
  ext p;constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    have n:‖z‖<r:=by simpa only [mem_ball,dist_zero_right] using hz
    have new:z/(r:ℂ)∈ball 0 1:=by
      rw [mem_ball,dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le];exact (div_lt_one rp).mpr n
    exact ⟨_,new,(act z (n.le.trans room)).symm⟩
  · rintro ⟨z,hz,rfl⟩
    have n:‖z‖<1:=by simpa only [mem_ball,dist_zero_right] using hz
    have nR:‖z*(r:ℂ)‖<r:=by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg rp.le];linarith [mul_lt_mul_of_pos_right n rp]
    refine ⟨_,⟨z*(r:ℂ),by simpa only [mem_ball,dist_zero_right] using nR,rfl⟩,?_⟩
    exact (act _ (nR.le.trans room)).trans (congrArg SpinRiemannSphere.finite (mul_div_cancel_right₀ z (Complex.ofReal_ne_zero.mpr rp.ne')))

theorem SpinParamDisk.both_sides_connected (C:SpinParamDisk SpinRiemannSphere) {r:ℝ} (rp:0<r) (room:r<C.radius):
    IsPreconnected (spinDiskInterior C r) ∧ IsPreconnected (C.disk r)ᶜ:=by
  obtain ⟨N,b,rb,_,_,act⟩:=C.normalize_on_sphere rp room
  have inner:=C.normalize_open_disk rp rb.le N act
  have circ:=C.normalize_boundary rp rb.le N act
  have outer:N '' (C.disk r)ᶜ=spinSphereOuter:=by
    have cm:N '' (C.disk r)ᶜ=(N '' C.disk r)ᶜ:=N.toEquiv.image_compl _
    have cb:N '' spinDiskBoundary C r=SpinRiemannSphere.finite '' sphere (0:ℂ) 1:=circ
    rw [cm,spin_disk_closed_parts,image_union,inner,cb]
    change (SpinRiemannSphere.finite '' ball (0:ℂ) 1 ∪ SpinRiemannSphere.finite '' sphere (0:ℂ) 1)ᶜ=_
    rw [←image_union,ball_union_sphere];rfl
  refine ⟨?_,?_⟩
  · have conn:IsPreconnected (N '' spinDiskInterior C r):=inner ▸ spinSphereInner_connected
    exact (N.toHomeomorph.isInducing.isPreconnected_image.mp conn)
  · have conn:IsPreconnected (N '' (C.disk r)ᶜ):=outer ▸ spinSphereOuter_connected
    exact (N.toHomeomorph.isInducing.isPreconnected_image.mp conn)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSphereOuter_connected
#print axioms TwoAxisHelicoid.Paper.SpinParamDisk.both_sides_connected
