import TwoAxisHelicoid.PaperSpinPlanarHoledSphere

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold Complex
open scoped Manifold ContDiff
namespace SpinRiemannSphere

theorem exterior_zero_circle_image (a:ℝ) (ap:0<a) {r:ℝ} (rp:0<r):
    (exteriorDisk 0 a ap).chart.symm '' sphere (0:ℂ) r=finite '' sphere (0:ℂ) r⁻¹:=by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    have normz:‖z‖=r:=by simpa only [mem_sphere,dist_zero_right] using hz
    have nz:z≠0:=norm_pos_iff.mp (normz ▸ rp)
    refine ⟨z⁻¹,by simp only [mem_sphere,dist_zero_right,norm_inv,normz],?_⟩
    change finite z⁻¹=(exteriorParameter 0).symm z
    rw [exterior_parameter_inverse 0 nz,add_zero]
  · rintro ⟨z,hz,rfl⟩
    have normz:‖z‖=r⁻¹:=by simpa only [mem_sphere,dist_zero_right] using hz
    have nz:z≠0:=norm_pos_iff.mp (normz ▸ inv_pos.mpr rp)
    refine ⟨z⁻¹,by simp only [mem_sphere,dist_zero_right,norm_inv,normz,inv_inv],?_⟩
    change (exteriorParameter 0).symm z⁻¹=finite z
    rw [exterior_parameter_inverse 0 (inv_ne_zero nz),inv_inv,add_zero]

theorem affine_zero_image (a:ℝ) (ap:0<a) (U:Set ℂ):(affineDisk 0 a ap).chart.symm '' U=finite '' U:=by
  apply image_congr
  intro z _
  change (affineParameter 0).symm z=finite z
  rw [affine_parameter_inverse,add_zero]

end SpinRiemannSphere

theorem spinRound_disk_sphere_block {R:ℝ} (Rp:0<R):∃B:SpinHoledSphere PUnit,
    B.core=SpinRiemannSphere.finite '' closedBall (0:ℂ) R ∧
    B.circle PUnit.unit=SpinRiemannSphere.finite '' sphere (0:ℂ) R:=by
  let r:=R⁻¹
  have rp:0<r:=inv_pos.mpr Rp
  let a:=r+1
  have ap:0<a:=by dsimp [a];linarith
  let B:SpinHoledSphere PUnit:=⟨fun _=>SpinRiemannSphere.exteriorDisk 0 a ap,fun _=>r,fun _=>rp,fun _=>by change r<a;dsimp [a];linarith,fun i j ne=>False.elim (ne (Subsingleton.elim i j))⟩
  have o:B.openHole PUnit.unit=(SpinRiemannSphere.finite '' closedBall (0:ℂ) R)ᶜ:=by
    change (SpinRiemannSphere.exteriorDisk 0 a ap).chart.symm '' ball 0 R⁻¹=_
    simpa only [inv_inv] using SpinRiemannSphere.exterior_zero_disk_image a ap (r:=R⁻¹) (inv_pos.mpr Rp)
  refine ⟨B,?_,?_⟩
  · change (⋃i,B.openHole i)ᶜ=_
    have un:(⋃i,B.openHole i)=B.openHole PUnit.unit:=by
      ext y;constructor
      · intro h;obtain ⟨i,hi⟩:=mem_iUnion.mp h;cases i;exact hi
      · intro h;exact mem_iUnion.mpr ⟨PUnit.unit,h⟩
    rw [un,o,compl_compl]
  · change (SpinRiemannSphere.exteriorDisk 0 a ap).chart.symm '' sphere (0:ℂ) R⁻¹=_
    simpa only [inv_inv] using SpinRiemannSphere.exterior_zero_circle_image a ap (r:=R⁻¹) (inv_pos.mpr Rp)

theorem spinRound_annulus_sphere_block {u:ℝ} (up:0<u) (u1:u<1):∃B:SpinHoledSphere Bool,
    B.core=SpinRiemannSphere.finite '' {z : ℂ | u ≤ ‖z‖ ∧ ‖z‖ ≤ u⁻¹} ∧
    B.circle false=SpinRiemannSphere.finite '' sphere (0:ℂ) u ∧
    B.circle true=SpinRiemannSphere.finite '' sphere (0:ℂ) u⁻¹:=by
  let r:=(u+1)/2
  have ur:u<r:=by dsimp [r];linarith
  have rp:0<r:=up.trans ur
  have r1:r<1:=by dsimp [r];linarith
  let fin:=SpinRiemannSphere.affineDisk 0 r rp
  let ext:=SpinRiemannSphere.exteriorDisk 0 r rp
  have dis:Disjoint (ext.disk r) (fin.disk r):=by
    have hd:=SpinRiemannSphere.exterior_disk_disjoint_inner rp (inv_pos.mpr rp)
    rw [inv_inv] at hd
    apply hd.mono_right
    change (SpinRiemannSphere.affineDisk 0 r rp).chart.symm '' closedBall (0:ℂ) r⊆_
    rw [SpinRiemannSphere.affine_zero_image]
    exact image_mono (closedBall_subset_ball (r1.trans ((one_lt_inv₀ rp).mpr r1)))
  let D:Bool→SpinParamDisk SpinRiemannSphere:=fun b=>if b then ext else fin
  let B:SpinHoledSphere Bool:=⟨D,fun _=>u,fun _=>up,fun b=>by cases b <;> exact ur,fun i j e=>by
    cases i <;> cases j
    · exact False.elim (e rfl)
    · exact dis.symm
    · exact dis
    · exact False.elim (e rfl)⟩
  have body:B.openHole false=SpinRiemannSphere.finite '' ball (0:ℂ) u:=SpinRiemannSphere.affine_zero_image r rp _
  have outside:B.openHole true=(SpinRiemannSphere.finite '' closedBall (0:ℂ) u⁻¹)ᶜ:=SpinRiemannSphere.exterior_zero_disk_image r rp up
  refine ⟨B,?_,SpinRiemannSphere.affine_zero_image r rp _,SpinRiemannSphere.exterior_zero_circle_image r rp up⟩
  change (⋃b:Bool,B.openHole b)ᶜ=_
  have un:(⋃b:Bool,B.openHole b)=B.openHole false ∪ B.openHole true:=by
    ext y;constructor
    · intro h;obtain ⟨i,hi⟩:=mem_iUnion.mp h;cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h|h)
      · exact mem_iUnion.mpr ⟨false,h⟩
      · exact mem_iUnion.mpr ⟨true,h⟩
  rw [un,body,outside]
  ext y
  constructor
  · intro h
    have a:y∈SpinRiemannSphere.finite '' closedBall (0:ℂ) u⁻¹:=by by_contra n;exact h (Or.inr n)
    obtain ⟨z,m,rfl⟩:=a
    refine ⟨z,⟨?_,by simpa only [mem_closedBall,dist_zero_right] using m⟩,rfl⟩
    by_contra! small
    exact h (Or.inl ⟨z,by simpa only [mem_ball,dist_zero_right] using small,rfl⟩)
  · rintro ⟨z,⟨low,hi⟩,rfl⟩ (left|right)
    · obtain ⟨w,m,eq⟩:=left
      have wz:w=z:=OnePoint.coe_injective eq
      subst w;exact (not_lt_of_ge low) (by simpa only [mem_ball,dist_zero_right] using m)
    · exact right ⟨z,by simpa only [mem_closedBall,dist_zero_right] using hi,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinRound_annulus_sphere_block
