import TwoAxisHelicoid.PaperSpinTerminalSphereCaps
import TwoAxisHelicoid.PaperSpinJoukowskiCapMembership
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold

theorem spinTerminalDisk_inverse (g:ℕ) (s:Bool) (t:ℂ):(spinTerminalSphereDisk g s).chart.symm t=
    SpinRiemannSphere.finite (spinSignedTerminalRoot g s (t+spinStandardOuterCenter g)):=rfl

theorem spinTerminalBase_of_root (g:ℕ) (s:Bool) {x:ℂ} (hx:x.re<2*(g:ℝ)):
    spinTerminalBase g (spinSignedTerminalRoot g s x)=x:=by
  rw [spinTerminalBase,(spinSignedTerminalRoot_good g s hx).2.2,sub_add_cancel]

theorem spin_terminal_disks_disjoint (g:ℕ):Disjoint
    ((spinTerminalSphereDisk g false).disk (spinStandardOuterRadius g+1/8))
    ((spinTerminalSphereDisk g true).disk (spinStandardOuterRadius g+1/8)):=by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
  have lim {z:ℂ} (hz:z∈closedBall (0:ℂ) (spinStandardOuterRadius g+1/8)):(z+spinStandardOuterCenter g).re<2*(g:ℝ):=
    spinTerminalCap_margin (by simpa only [mem_closedBall,dist_zero_right] using hz)
  rw [spinTerminalDisk_inverse,spinTerminalDisk_inverse] at e
  have eq:spinSignedTerminalRoot g true (v+spinStandardOuterCenter g)=
      spinSignedTerminalRoot g false (u+spinStandardOuterCenter g):=OnePoint.coe_injective e
  have b:=congrArg (spinTerminalBase g) eq
  rw [spinTerminalBase_of_root g true (lim hv),spinTerminalBase_of_root g false (lim hu)] at b
  rw [b] at eq
  apply (spin_terminal_root_good (lim hu)).2.1
  change spinTerminalRoot g (u+spinStandardOuterCenter g)= -spinTerminalRoot g (u+spinStandardOuterCenter g) at eq
  linear_combination eq/2

def spinTerminalSphereHoles (g:ℕ):Set SpinRiemannSphere:=spinDiskInterior (spinTerminalSphereDisk g false) (spinStandardOuterRadius g) ∪
    spinDiskInterior (spinTerminalSphereDisk g true) (spinStandardOuterRadius g)

theorem spinTerminalSphereHoles_iff (g:ℕ) (p:SpinRiemannSphere):p∈spinTerminalSphereHoles g ↔
    ∃v:ℂ,p=SpinRiemannSphere.finite v ∧ spinTerminalBase g v∈ball (spinStandardOuterCenter g) (spinStandardOuterRadius g):=by
  let C:=spinStandardOuterCenter g
  let R:=spinStandardOuterRadius g
  have one (s:Bool) {p:SpinRiemannSphere} (hit:p∈spinDiskInterior (spinTerminalSphereDisk g s) R):
      ∃v:ℂ,p=SpinRiemannSphere.finite v ∧ spinTerminalBase g v∈ball C R:=by
    obtain ⟨t,ht,rfl⟩:=hit
    have n:‖t‖<R:=by simpa only [mem_ball,dist_zero_right] using ht
    have half:(t+C).re<2*(g:ℝ):=spinTerminalCap_margin (by change ‖t‖≤R+1/8;linarith)
    refine ⟨_,spinTerminalDisk_inverse g s t,?_⟩
    rw [spinTerminalBase_of_root g s half,mem_ball,dist_eq_norm,add_sub_cancel_right]
    exact n
  constructor
  · rintro (h|h)
    · exact one false h
    · exact one true h
  · rintro ⟨v,rfl,b⟩
    let x:=spinTerminalBase g v
    let t:=x-C
    have n:‖t‖<R:=by simpa only [mem_ball,dist_eq_norm] using b
    have openT:t∈ball (0:ℂ) R:=by simpa only [mem_ball,dist_zero_right] using n
    have half:(t+C).re<2*(g:ℝ):=spinTerminalCap_margin (by change ‖t‖≤R+1/8;linarith)
    have xt:t+C=x:=sub_add_cancel .. 
    rw [xt] at half
    have q:v^2=spinTerminalRoot g x^2:=by rw [(spin_terminal_root_good half).2.2];dsimp [x,spinTerminalBase];ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with a|a
    · exact Or.inr ⟨t,openT,(spinTerminalDisk_inverse g true t).trans (congrArg SpinRiemannSphere.finite (xt ▸ a.symm))⟩
    · exact Or.inl ⟨t,openT,(spinTerminalDisk_inverse g false t).trans (congrArg SpinRiemannSphere.finite (xt ▸ a.symm))⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_terminal_disks_disjoint
#print axioms TwoAxisHelicoid.Paper.spinTerminalSphereHoles_iff
