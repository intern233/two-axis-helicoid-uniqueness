import TwoAxisHelicoid.Vendor.Plateau.Analysis.Complex.RiemannMapping.Onto
import Mathlib.Analysis.Convex.Contractible
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Function Topology Filter
open scoped Topology
/-- Uniformize the actual image of the tested disk. Its inverse is univalent
and zero-free throughout the unit disk, and sends zero to the original sample. -/
theorem an_injective_puncture_avoiding_disk_has_a_centered_biholomorphic_target_coordinate
    (e:OpenPartialHomeomorph ℂ ℂ){R:ℝ}(rp:0<R)(dom:ball (0:ℂ) R⊆e.source)
    (nz:∀z∈ball (0:ℂ) R,e z≠0):
    ∃h:OpenPartialHomeomorph ℂ ℂ,h.source=e '' ball (0:ℂ) R ∧ h.target=ball 0 1 ∧ h (e 0)=0 ∧
    AnalyticOnNhd ℂ h h.source ∧ AnalyticOnNhd ℂ h.symm (ball 0 1) ∧ InjOn h.symm (ball 0 1) ∧
    (∀w∈ball (0:ℂ) 1,h.symm w≠0) ∧ h.symm 0=e 0:=by
  let u:=e.restrOpen (ball (0:ℂ) R) isOpen_ball
  have src:u.source=ball 0 R:=inter_eq_right.mpr dom
  have trg:u.target=e '' ball 0 R:=by rw [←u.image_source_eq_target,src];rfl
  have sc:IsSimplyConnected u.target:=by
    let _ : ContractibleSpace u.source:=by rw [src];exact (convex_ball (0:ℂ) R).contractibleSpace ⟨0,mem_ball_self rp⟩
    let _ : SimplyConnectedSpace u.source:=inferInstance
    exact u.toHomeomorphSourceTarget.toHomotopyEquiv.symm.simplyConnectedSpace
  have om:0∉u.target:=by rw [trg];rintro ⟨z,hz,eq⟩;exact nz z hz eq
  have proper:u.target≠univ:=fun eq=>om (eq ▸ mem_univ _)
  have inside:e 0∈u.target:=trg ▸ mem_image_of_mem e (mem_ball_self rp)
  obtain ⟨h,hs,ht,zero,hol,inv,_,_⟩:=Complex.riemann_mapping u.open_target sc proper inside
  have hits(w:ℂ)(hw:w∈ball (0:ℂ) 1):h.symm w∈u.target:=hs ▸ h.map_target (ht.symm ▸ hw)
  refine ⟨h,hs.trans trg,ht,zero,hs.symm ▸ hol.analyticOnNhd u.open_target,inv.analyticOnNhd isOpen_ball,ht ▸ h.symm.injOn,?_,?_⟩
  · intro w hw eq
    exact om (eq ▸ hits w hw)
  · exact (congrArg h.symm zero.symm).trans (h.left_inv (hs.symm ▸ inside))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_injective_puncture_avoiding_disk_has_a_centered_biholomorphic_target_coordinate
