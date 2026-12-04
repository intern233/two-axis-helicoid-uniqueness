import TwoAxisHelicoid.PaperSpinQuarticCutCircles
import TwoAxisHelicoid.PaperSpinQuarticHoledSphereBlock
import TwoAxisHelicoid.PaperSpinRoundSphereBlocks
import TwoAxisHelicoid.PaperSpinMorsePlaneBandTypes

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric Manifold Complex
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)

def spinModelPlaneBoundary (m:SpinMorsePlaneKind) (d:ℝ):Set ℂ:={z : ℂ | z ∈ m.region d ∧ |m.height 1 z| = d}

theorem spinPlane_spherical_block (m:SpinMorsePlaneKind) (non:m≠.regular) {d:ℝ} (dp:0<d) (small:m=.saddle→d<1/4):
    ∃(J:Type)(_ :Finite J)(B:SpinHoledSphere J)(D:ℂ≃ₘ^∞⟮Rp,Rp⟯ℂ),
      B.core=(fun z:ℂ=>SpinRiemannSphere.finite (D z)) '' m.region d ∧
      (⋃j:J,B.circle j)=(fun z:ℂ=>SpinRiemannSphere.finite (D z)) '' spinModelPlaneBoundary m d:=by
  cases m with
  | regular=>exact False.elim (non rfl)
  | extremum=>
    obtain ⟨B,core,circ⟩:=spinRound_disk_sphere_block (Real.sqrt_pos.mpr dp)
    refine ⟨PUnit,inferInstance,B,Diffeomorph.refl Rp ℂ ∞,core,?_⟩
    have un:(⋃j:PUnit,B.circle j)=B.circle PUnit.unit:=by ext y;constructor;intro h;obtain ⟨j,mem⟩:=mem_iUnion.mp h;cases j;exact mem;intro h;exact mem_iUnion.mpr ⟨PUnit.unit,h⟩
    have eq:spinModelPlaneBoundary .extremum d=sphere (0:ℂ) (Real.sqrt d):=by
      ext z
      change (z∈closedBall 0 (Real.sqrt d) ∧ |1*‖z‖^2|=d) ↔ z∈sphere 0 (Real.sqrt d)
      rw [mem_closedBall,mem_sphere,dist_zero_right,one_mul,abs_of_nonneg (sq_nonneg _)]
      constructor
      · rintro ⟨_,h⟩;exact (Real.sqrt_sq (norm_nonneg z)).symm.trans (congrArg Real.sqrt h)
      · intro h;exact ⟨h.le,by rw [h,Real.sq_sqrt dp.le]⟩
    rw [un,circ,eq];rfl
  | saddle=>
    obtain ⟨k,r,hk,B,rp,rr,kd,core,inner,⟨a,ap,D0,r0⟩⟩:=spinQuartic_holed_sphere_block dp (small rfl)
    let W (z:ℂ):=SpinRiemannSphere.finite ((spinPlanarOuterDif hk).symm z)
    have rs:r<1/2:=by nlinarith
    have Bnone:B.circle none=W '' {z : ℂ | spinPlanarMorseHeight z = d}:=by
      change (B.disk none).chart.symm '' sphere (0:ℂ) (B.cut none)=_
      rw [D0,r0,SpinRiemannSphere.exterior_zero_circle_image a ap (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))),inv_inv,←kd,←spinQuartic_outer_sphere_exact hk,←image_comp]
      exact image_congr (fun z _=>(congrArg SpinRiemannSphere.finite ((spinPlanarOuterDif hk).symm_apply_apply z)).symm)
    have Bsome (b:Bool):B.circle (some b)=W '' (spinPlanarInnerChart b '' sphere (0:ℂ) r):=by
      rw [inner,←image_comp,←image_comp];rfl
    have both:(⋃j:Option Bool,B.circle j)=B.circle none ∪ ⋃b:Bool,B.circle (some b):=by
      ext y;constructor
      · intro h;obtain ⟨(_|b),m⟩:=mem_iUnion.mp h
        · exact Or.inl m
        · exact Or.inr (mem_iUnion.mpr ⟨b,m⟩)
      · rintro (h|h)
        · exact mem_iUnion.mpr ⟨none,h⟩
        · obtain ⟨b,m⟩:=mem_iUnion.mp h;exact mem_iUnion.mpr ⟨some b,m⟩
    refine ⟨Option Bool,inferInstance,B,(spinPlanarOuterDif hk).symm,core,?_⟩
    rw [both,Bnone];simp_rw [Bsome]
    rw [←image_iUnion,spinQuartic_inner_spheres_exact rp rs,←image_union]
    apply congrArg (W '' ·)
    ext z
    change spinPlanarMorseHeight z=d ∨ spinPlanarMorseHeight z=r^2-1/4 ↔ |spinPlanarMorseHeight z-0|≤d ∧ |1*spinPlanarMorseHeight z|=d
    rw [one_mul,sub_zero]
    have rde:r^2-1/4= -d:=by linarith
    rw [rde]
    constructor
    · rintro (h|h) <;> rw [h] <;> simp [abs_of_pos dp]
    · rintro ⟨_,h⟩
      rcases le_or_gt 0 (spinPlanarMorseHeight z) with pos|neg
      · exact Or.inl ((abs_of_nonneg pos).symm.trans h)
      · right;rw [abs_of_neg neg] at h;linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPlane_spherical_block
