import TwoAxisHelicoid.PaperSpinPairCircleCoordinates
import TwoAxisHelicoid.PaperSpinCoreBoundaryDescription
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Manifold ContDiff

theorem spin_finite_port_physical (g:ℕ) (j:Fin g) (s:Bool) {t:ℂ} (nz:t≠0)
    (hx:t⁻¹+spinBranchPairCenter j∈spinStandardCore g)
    (disk:t⁻¹+spinBranchPairCenter j∈spinStandardPairDisk j):
    (spinFinitePairChart g j j.isLt).sphereChart.symm ((spinFinitePairSphereDisk s).chart.symm t)=
      (spinCoreSheet g s).point (t⁻¹+spinBranchPairCenter j):=by
  let B:=SpinOddBranchModel.standardReal g
  let P:=spinFinitePairChart g j j.isLt
  let Q:=spinCoreSheet g s
  let a:=spinJoukowskiCapInverse t
  let x:=t⁻¹+spinBranchPairCenter j
  let v:=if s then a⁻¹ else a
  let u:=spinCoreUnit g ((Finset.range g).erase j)
  obtain ⟨sa,ba,na,pa⟩:=spinPairCapRoot_base j nz
  have an:a≠0:=(spinJoukowskiCap_on_punctured_disk nz).1
  have v0:v≠0:=by cases s <;> simp [v,an]
  have coord:(spinFinitePairSphereDisk s).chart.symm t=SpinRiemannSphere.finite v:=by
    cases s
    · rfl
    · exact SpinRiemannSphere.finite_inversion an
  have xv:spinJoukowskiBase j v=x:=by cases s <;> first | exact sa | exact ba
  have vy:u x*spinJoukowskiRoot v=spinChosenCoreRoot g s x:=by
    have fact:=spinCoreUnit_factor_at_pair g j x
    change spinCoreUnit g (Finset.range g) x=u x*spinBranchPairRoot j x at fact
    cases s
    · change u x*spinJoukowskiRoot a= -spinCoreUnit g (Finset.range g) x
      rw [show spinJoukowskiRoot a= -spinBranchPairRoot j x from na,fact,mul_neg]
    · change u x*spinJoukowskiRoot a⁻¹=spinCoreUnit g (Finset.range g) x
      rw [show spinJoukowskiRoot a⁻¹=spinBranchPairRoot j x from pa,fact]
  have lok:v∈P.base:=⟨v0,xv ▸ spinStandardPairDisk_local_chart j.isLt disk⟩
  have rok:x∈Q.base:=spinStandardCore_within_single_sheets hx
  rw [coord]
  change P.point v=Q.point x
  rw [P.point_inside lok,Q.point_inside rok]
  apply congrArg B.incl
  apply Subtype.ext
  change (spinJoukowskiBase j v,u (spinJoukowskiBase j v)*spinJoukowskiRoot v)=(x,spinChosenCoreRoot g s x)
  rw [xv,vy]

theorem spinModelFinitePort_eq (g:ℕ) (j:Fin g) (s:Bool):
    (spinFinitePairChart g j j.isLt).sphereChart.symm '' spinDiskBoundary (spinFinitePairSphereDisk s) (4/3)=spinSignedPhysicalPort g s (some j):=by
  let c:=spinBranchPairCenter j
  ext p
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    have n:‖t‖=4/3:=by simpa only [mem_sphere,dist_zero_right] using ht
    have nz:t≠0:=norm_pos_iff.mp (n.symm ▸ (by norm_num : (0:ℝ)<4/3))
    have bd:t⁻¹+c∈spinCoreBaseCircle g (some j):=by
      change dist (t⁻¹+c) c=3/4
      rw [dist_eq_norm,add_sub_cancel_right,norm_inv,n];norm_num
    exact ⟨_,bd,(spin_finite_port_physical g j s nz (spinCoreBaseCircle_inside g _ bd) (sphere_subset_closedBall bd)).symm⟩
  · rintro ⟨x,hx,rfl⟩
    have n:‖x-c‖=3/4:=by simpa only [mem_sphere,dist_eq_norm] using (show x∈sphere c (3/4) from hx)
    have nx:x-c≠0:=norm_pos_iff.mp (n.symm ▸ (by norm_num : (0:ℝ)<3/4))
    let t:=(x-c)⁻¹
    have nt:t≠0:=inv_ne_zero nx
    have tx:t⁻¹+c=x:=by dsimp [t];rw [inv_inv,sub_add_cancel]
    have r:t∈sphere (0:ℂ) (4/3):=by rw [mem_sphere,dist_zero_right];dsimp [t];rw [norm_inv,n];norm_num
    refine ⟨_,⟨t,r,rfl⟩,?_⟩
    have a:t⁻¹+c∈spinStandardCore g:=tx ▸ spinCoreBaseCircle_inside g _ hx
    have b:t⁻¹+c∈spinStandardPairDisk j:=tx ▸ sphere_subset_closedBall hx
    exact (spin_finite_port_physical g j s nt a b).trans (congrArg (spinCoreSheet g s).point tx)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_finite_port_physical
#print axioms TwoAxisHelicoid.Paper.spinModelFinitePort_eq
