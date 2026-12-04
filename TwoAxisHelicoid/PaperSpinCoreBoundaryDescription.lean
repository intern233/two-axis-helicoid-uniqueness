import TwoAxisHelicoid.PaperSpinRealModelPhysicalLoci
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Manifold ContDiff

def spinCoreBaseCircle (g:ℕ):Option (Fin g)→Set ℂ
  | none=>sphere (spinStandardOuterCenter g) (spinStandardOuterRadius g)
  | some j=>sphere (spinBranchPairCenter j) (3/4)

theorem spinCoreBaseCircle_inside (g:ℕ) (i:Option (Fin g)):spinCoreBaseCircle g i⊆spinStandardCore g:=by
  intro x hx
  cases i with
  | none=>
    have bd:dist x (spinStandardOuterCenter g)=spinStandardOuterRadius g:=hx
    refine ⟨sphere_subset_closedBall hx,?_⟩
    intro hole
    obtain ⟨j,a⟩:=mem_iUnion.mp hole
    obtain ⟨jj,b⟩:=mem_iUnion.mp a
    have small:=spinStandardPairInside (Finset.mem_range.mp jj) (ball_subset_closedBall b)
    exact bd.not_lt small
  | some i=>
    have disk:x∈spinStandardPairDisk i:=sphere_subset_closedBall hx
    refine ⟨ball_subset_closedBall (spinStandardPairInside i.isLt disk),?_⟩
    intro hole
    obtain ⟨j,a⟩:=mem_iUnion.mp hole
    obtain ⟨_,b⟩:=mem_iUnion.mp a
    by_cases same:i.val=j
    · subst j;exact (show dist x (spinBranchPairCenter i)=3/4 from hx).not_lt b
    · exact Set.disjoint_left.mp (spinStandardPairDisjoint same) disk (ball_subset_closedBall b)

def spinDiskBoundary {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] (D:SpinParamDisk Y) (r:ℝ):Set Y:=D.chart.symm '' sphere 0 r

theorem spinCoreSphereBoundary (g:ℕ) (i:Option (Fin g)):
    spinDiskBoundary (spinCoreHoleDisk g i) (spinCoreHoleRadius g i)=SpinRiemannSphere.finite '' spinCoreBaseCircle g i:=by
  ext p
  cases i with
  | some j=>
    constructor
    · rintro ⟨z,hz,rfl⟩
      have b:z+spinBranchPairCenter j∈spinCoreBaseCircle g (some j):=by
        change dist (z+spinBranchPairCenter j) (spinBranchPairCenter j)=3/4
        rw [dist_eq_norm,add_sub_cancel_right];exact (dist_zero_right z ▸ (show dist z 0=3/4 from hz))
      exact ⟨_,b,(SpinRiemannSphere.affine_parameter_inverse _ z).symm⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x-spinBranchPairCenter j,?_,(SpinRiemannSphere.affine_parameter_inverse _ _).trans (congrArg SpinRiemannSphere.finite (sub_add_cancel ..))⟩
      change dist (x-spinBranchPairCenter j) 0=3/4
      rw [dist_zero_right,←dist_eq_norm];exact hx
  | none=>
    let C:=spinStandardOuterCenter g
    let R:=spinStandardOuterRadius g
    have rp:0<R:=by dsimp [R,spinStandardOuterRadius];positivity
    have rn:R≠0:=rp.ne'
    constructor
    · rintro ⟨t,ht,rfl⟩
      have eq:‖t‖=R⁻¹:=by change t∈sphere (0:ℂ) R⁻¹ at ht;simpa only [mem_sphere,dist_zero_right] using ht
      have nz:t≠0:=norm_pos_iff.mp (eq.symm ▸ inv_pos.mpr rp)
      refine ⟨t⁻¹+C,?_,(SpinRiemannSphere.exterior_parameter_inverse C nz).symm⟩
      change dist (t⁻¹+C) C=R
      rw [dist_eq_norm,add_sub_cancel_right,norm_inv,eq,inv_inv]
    · rintro ⟨x,hx,rfl⟩
      have norm:‖x-C‖=R:=by simpa only [mem_sphere,dist_eq_norm] using (show x∈sphere C R from hx)
      have nz:x-C≠0:=norm_pos_iff.mp (norm.symm ▸ rp)
      refine ⟨(x-C)⁻¹,?_,(SpinRiemannSphere.exterior_parameter_inverse C (inv_ne_zero nz)).trans (by rw [inv_inv,sub_add_cancel])⟩
      change dist (x-C)⁻¹ 0=R⁻¹
      rw [dist_zero_right,norm_inv,norm]

def spinSignedPhysicalPort (g:ℕ) (s:Bool) (i:Option (Fin g)):Set (SpinOddBranchModel.standardReal g).Curve:=
  (spinCoreSheet g s).point '' spinCoreBaseCircle g i

theorem spinModelCorePort_eq (g:ℕ) (s:Bool) (i:Option (Fin g)):
    (spinCoreSheet g s).sphereChart.symm '' spinDiskBoundary (spinCoreHoleDisk g i) (spinCoreHoleRadius g i)=spinSignedPhysicalPort g s i:=by
  rw [spinCoreSphereBoundary,image_image]
  rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCoreBaseCircle_inside
#print axioms TwoAxisHelicoid.Paper.spinModelCorePort_eq
