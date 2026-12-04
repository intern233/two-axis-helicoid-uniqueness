import TwoAxisHelicoid.PaperSpinCoreBoundaryDescription
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Manifold ContDiff

theorem spin_terminal_port_physical (g:ℕ) (s:Bool) {t:ℂ} (hx:t+spinStandardOuterCenter g∈spinStandardCore g):
    (spinTerminalSphereChart g).symm ((spinTerminalSphereDisk g s).chart.symm t)=
        (spinCoreSheet g s).point (t+spinStandardOuterCenter g):=by
  let B:=SpinOddBranchModel.standardReal g
  let P:=spinTerminalChartFinite g
  let Q:=spinCoreSheet g s
  let x:=t+spinStandardOuterCenter g
  let v:=spinSignedTerminalRoot g s x
  let u:=spinPairedUnit (Finset.range g)
  have h:x∈spinCoreExterior g (Finset.range g):=spinStandardCore_within_single_sheets hx
  have xv:spinTerminalBase g v=x:=spinTerminalBase_of_root g s h.1
  have vy:u x*v=spinChosenCoreRoot g s x:=by
    cases s
    · change u x*(-spinTerminalRoot g x)= -(spinTerminalRoot g x*u x);ring
    · exact mul_comm _ _
  have inside:v∈P.base:=by change spinTerminalBase g v∈spinPairedExterior (Finset.range g);rw [xv];exact h.2
  rw [spinTerminalDisk_inverse]
  change P.point v=Q.point x
  rw [P.point_inside inside,Q.point_inside h]
  apply congrArg B.incl
  apply Subtype.ext
  change (spinTerminalBase g v,u (spinTerminalBase g v)*v)=(x,spinChosenCoreRoot g s x)
  rw [xv,vy]

theorem spinModelTerminalPort_eq (g:ℕ) (s:Bool):
    (spinTerminalSphereChart g).symm '' spinDiskBoundary (spinTerminalSphereDisk g s) (spinStandardOuterRadius g)=spinSignedPhysicalPort g s none:=by
  let C:=spinStandardOuterCenter g
  let R:=spinStandardOuterRadius g
  ext p
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    have bd:t+C∈spinCoreBaseCircle g none:=by
      change dist (t+C) C=R
      rw [dist_eq_norm,add_sub_cancel_right];exact (dist_zero_right t ▸ (show dist t 0=R from ht))
    exact ⟨_,bd,(spin_terminal_port_physical g s (spinCoreBaseCircle_inside g _ bd)).symm⟩
  · rintro ⟨x,hx,rfl⟩
    let t:=x-C
    have tx:t+C=x:=sub_add_cancel ..
    have ht:t∈sphere (0:ℂ) R:=by rw [mem_sphere,dist_zero_right];exact (dist_eq_norm x C ▸ (show dist x C=R from hx))
    refine ⟨_,⟨t,ht,rfl⟩,?_⟩
    have h:t+C∈spinStandardCore g:=tx ▸ spinCoreBaseCircle_inside g _ hx
    exact (spin_terminal_port_physical g s h).trans (congrArg (spinCoreSheet g s).point tx)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_terminal_port_physical
#print axioms TwoAxisHelicoid.Paper.spinModelTerminalPort_eq
