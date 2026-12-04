import TwoAxisHelicoid.PaperSpinSphereRoundExterior

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold Complex
open scoped Manifold ContDiff
local notation "Sp" => SpinRiemannSphere

theorem SpinRiemannSphere.exterior_disk_disjoint_inner {a R:ℝ} (ap:0<a) (Rp:0<R):
    Disjoint ((exteriorDisk 0 a ap).disk R⁻¹) (finite '' ball (0:ℂ) R):=by
  apply disjoint_left.mpr
  rintro p ⟨w,hw,hit⟩ ⟨z,hz,rfl⟩
  change (exteriorParameter 0).symm w=finite z at hit
  have nz:w≠0:=by rintro rfl;rw [exterior_parameter_inverse_zero] at hit;exact OnePoint.infty_ne_coe z hit
  rw [exterior_parameter_inverse 0 nz,add_zero] at hit
  have wz:w⁻¹=z:=OnePoint.coe_injective hit
  have wh:‖w‖≤R⁻¹:=by simpa only [mem_closedBall,dist_zero_right] using hw
  have normz:‖z‖<R:=by simpa only [mem_ball,dist_zero_right] using hz
  rw [←wz,norm_inv] at normz
  have low:R≤‖w‖⁻¹:=by simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr Rp) (norm_pos_iff.mpr nz)).2 wh
  exact (not_lt_of_ge low) normz

namespace SpinHoledSphere
variable {J:Type} (D:J→SpinParamDisk Sp) (u:J→ℝ) (up:∀j,0<u j) (margin:∀j,u j<(D j).radius)
  (apart:∀i j,i≠j→Disjoint ((D i).disk (D i).radius) ((D j).disk (D j).radius))
  {R r:ℝ} (rp:0<r) (rR:r<R) (inside:∀i,(D i).disk (D i).radius⊆SpinRiemannSphere.finite '' ball (0:ℂ) r)

def planarBlock : SpinHoledSphere (Option J):=by
  let ext:=SpinRiemannSphere.exteriorDisk 0 r⁻¹ (inv_pos.mpr rp)
  let disk:Option J→SpinParamDisk Sp:=Option.elim' ext D
  let cut:Option J→ℝ:=Option.elim' R⁻¹ u
  refine ⟨disk,cut,?_,?_,?_⟩
  · rintro (_|j)
    · exact inv_pos.mpr (rp.trans rR)
    · exact up j
  · rintro (_|j)
    · exact (inv_lt_inv₀ (rp.trans rR) rp).mpr rR
    · exact margin j
  · rintro (_|i) (_|j) ne
    · exact (ne rfl).elim
    · exact (SpinRiemannSphere.exterior_disk_disjoint_inner (a:=r⁻¹) (inv_pos.mpr rp) rp).mono_right (inside j)
    · exact ((SpinRiemannSphere.exterior_disk_disjoint_inner (a:=r⁻¹) (inv_pos.mpr rp) rp).mono_right (inside i)).symm
    · exact apart i j (fun eq=>ne (congrArg some eq))

theorem planarBlock_core : (planarBlock D u up margin apart rp rR inside).core=
    (SpinRiemannSphere.finite '' closedBall (0:ℂ) R) \ (⋃i,(D i).chart.symm '' ball 0 (u i)):=by
  let B:=planarBlock D u up margin apart rp rR inside
  have out:B.openHole none=(SpinRiemannSphere.finite '' closedBall (0:ℂ) R)ᶜ:=by
    change (SpinRiemannSphere.exteriorDisk 0 r⁻¹ (inv_pos.mpr rp)).chart.symm '' ball 0 R⁻¹=_
    simpa only [inv_inv] using SpinRiemannSphere.exterior_zero_disk_image r⁻¹ (inv_pos.mpr rp) (inv_pos.mpr (rp.trans rR))
  have body (j:J):B.openHole (some j)=(D j).chart.symm '' ball 0 (u j):=rfl
  ext y
  change (¬y∈⋃i,B.openHole i) ↔ y∈_ ∧ ¬y∈⋃i,(D i).chart.symm '' ball 0 (u i)
  constructor
  · intro h
    refine ⟨by by_contra nh;exact h (mem_iUnion.mpr ⟨none,out ▸ nh⟩),?_⟩
    intro m
    obtain ⟨i,hi⟩:=mem_iUnion.mp m
    exact h (mem_iUnion.mpr ⟨some i,body i ▸ hi⟩)
  · rintro ⟨inR,avoid⟩ h
    obtain ⟨(_|i),m⟩:=mem_iUnion.mp h
    · exact (out ▸ m : y∈(SpinRiemannSphere.finite '' closedBall (0:ℂ) R)ᶜ) inR
    · exact avoid (mem_iUnion.mpr ⟨i,body i ▸ m⟩)
end SpinHoledSphere
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinHoledSphere.planarBlock_core
