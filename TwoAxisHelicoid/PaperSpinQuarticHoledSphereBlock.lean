import TwoAxisHelicoid.PaperSpinPlanarHoledSphere
import TwoAxisHelicoid.PaperSpinPantsNormalizedHoleCharts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold Complex
open scoped Manifold ContDiff ComplexConjugate
local notation "Rp" => 𝓘(ℝ,ℂ)

theorem spinQuartic_holed_sphere_block {d:ℝ} (dp:0<d) (small:d<1/4):
    ∃(k r:ℝ)(hk:1<k)(B:SpinHoledSphere (Option Bool)),0<r ∧ r^2=1/4-d ∧ k*(k-1)=d ∧
      B.core=(fun z:ℂ=>SpinRiemannSphere.finite ((spinPlanarOuterDif hk).symm z)) '' spinPhysicalMorseBand spinPlanarMorseHeight 0 d ∧
      (∀b:Bool,B.circle (some b)=SpinRiemannSphere.finite '' (spinPantsHoleCenterMap hk b '' sphere (0:ℂ) r)) ∧
      (∃(a:ℝ)(ha:0<a), B.disk none=SpinRiemannSphere.exteriorDisk 0 a ha ∧ B.cut none=(Real.sqrt k)⁻¹) := by
  let k:=(1+Real.sqrt (1+4*d))/2
  let r:=Real.sqrt (1/4-d)
  have hr:=Real.sq_sqrt (show 0≤1+4*d by linarith)
  have hk:1<k:=by dsimp [k];nlinarith [Real.sqrt_nonneg (1+4*d)]
  have kd:k*(k-1)=d:=by dsimp [k];nlinarith
  have rp:0<r:=Real.sqrt_pos.mpr (by linarith)
  have rd:r^2=1/4-d:=Real.sq_sqrt (by linarith)
  have rs:r<1/2:=by nlinarith
  let r':=(r+1/2)/2
  have rr:r<r':=by dsimp [r'];linarith
  have rp':0<r':=rp.trans rr
  have rs':r'<1/2:=by dsimp [r'];linarith
  choose D radius images using (fun b:Bool=>spinPantsHole_disk hk b rp' rs')
  have cBall (b:Bool):∀z:ℂ,conj z∈closedBall 0 r'↔z∈closedBall 0 r':=fun z=>by simp only [mem_closedBall,dist_zero_right,norm_conj]
  have sets (b:Bool):(D b).disk (D b).radius=SpinRiemannSphere.finite '' (spinPantsHoleCenterMap hk b '' closedBall 0 r'):=by
    rw [radius];exact images b _ (cBall b)
  have sep:∀i j:Bool,i≠j→Disjoint ((D i).disk (D i).radius) ((D j).disk (D j).radius):=by
    intro i j ne
    rw [sets,sets]
    have hd:=spinPlanarInner_disks_disjoint rs'
    apply disjoint_left.mpr
    rintro _ ⟨_,⟨u,su,rfl⟩,rfl⟩ ⟨_,⟨v,sv,rfl⟩,eq⟩
    have ij:spinPlanarInnerChart j v=spinPlanarInnerChart i u:=(spinPlanarOuterDif hk).symm.injective (OnePoint.coe_injective eq)
    cases i <;> cases j
    · exact ne rfl
    · exact disjoint_left.mp hd ⟨u,su,rfl⟩ ⟨v,sv,ij⟩
    · exact disjoint_left.mp hd ⟨v,sv,rfl⟩ ⟨u,su,ij.symm⟩
    · exact ne rfl
  obtain ⟨a,ap,ar,inBall⟩:=spinPantsHole_strict_margin hk rp' rs'
  have inc (b:Bool):(D b).disk (D b).radius⊆SpinRiemannSphere.finite '' ball (0:ℂ) a:=by rw [sets];exact image_mono (inBall b)
  let margin (b:Bool):r<(D b).radius:=radius b ▸ rr
  let B:=SpinHoledSphere.planarBlock D (fun _=>r) (fun _=>rp) margin sep ap ar inc
  let W (z:ℂ):=SpinRiemannSphere.finite ((spinPlanarOuterDif hk).symm z)
  have wm:Injective W:=OnePoint.coe_injective.comp (spinPlanarOuterDif hk).symm.injective
  refine ⟨k,r,hk,B,rp,rd,kd,?_,?_,?_
  ⟩
  · rw [SpinHoledSphere.planarBlock_core]
    have hole (b:Bool):(D b).chart.symm '' ball (0:ℂ) r=W '' (spinPlanarInnerChart b '' ball 0 r):=by
      rw [images b _ (fun z=>by simp only [mem_ball,dist_zero_right,norm_conj]),←image_comp,←image_comp];rfl
    have outer:SpinRiemannSphere.finite '' closedBall (0:ℂ) (Real.sqrt k)=W '' {z |spinPlanarMorseHeight z≤d}:=by
      rw [←kd,←spinPlanarOuter_disk hk,←image_comp]
      exact image_congr (fun z _=>((congrArg SpinRiemannSphere.finite ((spinPlanarOuterDif hk).symm_apply_apply z))).symm)
    simp_rw [hole]
    rw [outer,←image_iUnion,←Set.image_sdiff wm,spinPlanarInner_open_disk rp rs]
    apply congrArg (W '' ·)
    ext z
    change (spinPlanarMorseHeight z≤d ∧ ¬spinPlanarMorseHeight z<r^2-1/4) ↔ |spinPlanarMorseHeight z-0|≤d
    rw [abs_le];constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith
  · intro b;exact images b _ (fun z=>by simp only [mem_sphere,dist_zero_right,norm_conj])
  · exact ⟨a⁻¹,inv_pos.mpr ap,rfl,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinQuartic_holed_sphere_block
