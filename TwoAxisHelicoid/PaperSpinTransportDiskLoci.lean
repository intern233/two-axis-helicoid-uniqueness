import TwoAxisHelicoid.PaperSpinTransportSphereDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Complex
open scoped ContDiff Manifold ComplexConjugate

def spinMovedDisk (F:SpinSphereDiffeomorphism) (C:SpinParamDisk SpinRiemannSphere):SpinParamDisk SpinRiemannSphere:=
  (spin_sphere_disk_transport F C).choose

theorem spinMovedDisk_radius (F:SpinSphereDiffeomorphism) (C:SpinParamDisk SpinRiemannSphere):(spinMovedDisk F C).radius=C.radius:=
  (spin_sphere_disk_transport F C).choose_spec.1

theorem spinMovedDisk_radial (F:SpinSphereDiffeomorphism) (C:SpinParamDisk SpinRiemannSphere) (S:Set ℂ)
    (flip:∀z,z∈S→conj z∈S):
    (spinMovedDisk F C).chart.symm '' S=F '' (C.chart.symm '' S):=by
  let D:=spinMovedDisk F C
  rcases (spin_sphere_disk_transport F C).choose_spec.2 with pos|neg
  · rw [image_image];exact Set.EqOn.image_eq (fun x _=>pos x)
  · ext p;constructor
    · rintro ⟨x,h,rfl⟩
      exact ⟨_,⟨conj x,flip _ h,rfl⟩,(neg x).symm⟩
    · rintro ⟨_,⟨x,h,rfl⟩,rfl⟩
      exact ⟨conj x,flip _ h,(neg (conj x)).trans (congrArg (fun z=>F (C.chart.symm z)) (Complex.conj_conj x))⟩

theorem spinMovedDisk_closed (F:SpinSphereDiffeomorphism) (C:SpinParamDisk SpinRiemannSphere) (r:ℝ):
    (spinMovedDisk F C).disk r=F '' C.disk r:=
  spinMovedDisk_radial F C (closedBall 0 r) (fun z h=>by simpa only [mem_closedBall,dist_zero_right,Complex.norm_conj] using h)

theorem spinMovedDisk_open (F:SpinSphereDiffeomorphism) (C:SpinParamDisk SpinRiemannSphere) (r:ℝ):
    spinDiskInterior (spinMovedDisk F C) r=F '' spinDiskInterior C r:=
  spinMovedDisk_radial F C (ball 0 r) (fun z h=>by simpa only [mem_ball,dist_zero_right,Complex.norm_conj] using h)

theorem spinMovedDisk_circle (F:SpinSphereDiffeomorphism) (C:SpinParamDisk SpinRiemannSphere) (r:ℝ):
    spinDiskBoundary (spinMovedDisk F C) r=F '' spinDiskBoundary C r:=
  spinMovedDisk_radial F C (sphere 0 r) (fun z h=>by simpa only [mem_sphere,dist_zero_right,Complex.norm_conj] using h)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMovedDisk_closed
#print axioms TwoAxisHelicoid.Paper.spinMovedDisk_circle
