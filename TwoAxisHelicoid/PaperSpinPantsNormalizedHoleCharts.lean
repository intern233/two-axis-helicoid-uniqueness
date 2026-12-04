import TwoAxisHelicoid.PaperSpinDiskOrientationChoice
import TwoAxisHelicoid.PaperSpinPlanarThreeBoundaryDisks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold Complex
open scoped Manifold ContDiff ComplexConjugate
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "Sp" => SpinRiemannSphere

def spinPantsHoleCenterMap {k:ℝ} (hk:1<k) (b:Bool) (u:ℂ):ℂ:=(spinPlanarOuterDif hk).symm (spinPlanarInnerChart b u)

theorem spinPantsHole_inside_round {k r:ℝ} (hk:1<k) (rp:0<r) (rs:r<1/2) (b:Bool) {u:ℂ} (hu:u∈closedBall 0 r):
    ‖spinPantsHoleCenterMap hk b u‖<Real.sqrt k:=by
  let x:=spinPantsHoleCenterMap hk b u
  let w:=spinPlanarInnerChart b u
  have undo:spinPlanarInnerRead b w=u:=(spinPlanarInnerChart b).left_inv (spinPlanarInner_disk_inside b rs hu)
  have e:=spinPlanarInner_norm_height b w
  rw [undo] at e
  have ne:‖u‖≤r:=by simpa only [mem_closedBall,dist_zero_right] using hu
  have neg:spinPlanarMorseHeight w<0:=by nlinarith [(sq_lt_sq₀ (norm_nonneg u) (by norm_num:0≤(1/2:ℝ))).mpr (ne.trans_lt rs)]
  have out:spinPlanarOuterDif hk x=w:=(spinPlanarOuterDif hk).apply_symm_apply _
  have v:=spinPlanarOuter_height hk x
  rw [out] at v
  have nk:‖x‖^2<k:=by
    by_contra! h
    have l:0≤x.im^2+k-1:=by linarith [sq_nonneg x.im]
    nlinarith [mul_nonneg l (sub_nonneg.mpr h),mul_pos (show 0<k by linarith) (sub_pos.mpr hk)]
  apply (sq_lt_sq₀ (norm_nonneg x) (Real.sqrt_nonneg k)).mp
  rwa [Real.sq_sqrt (show 0≤k by linarith)]

theorem spinPantsHole_strict_margin {k r:ℝ} (hk:1<k) (rp:0<r) (rs:r<1/2):
    ∃a:ℝ,0<a ∧ a<Real.sqrt k ∧ ∀b:Bool,spinPantsHoleCenterMap hk b '' closedBall 0 r⊆ball 0 a:=by
  let K:=⋃b:Bool,spinPantsHoleCenterMap hk b '' closedBall 0 r
  have kc:IsCompact K:=isCompact_iUnion (fun b=>(isCompact_closedBall _ _).image_of_continuousOn
    ((spinPlanarOuterDif hk).symm.continuous.comp_continuousOn ((spinPlanarInnerChart b).toOpenPartialHomeomorph.continuousOn.mono (spinPlanarInner_disk_inside b rs))))
  have kn:K.Nonempty:=⟨_,mem_iUnion.mpr ⟨false,0,mem_closedBall_self rp.le,rfl⟩⟩
  obtain ⟨z,zm,max⟩:=kc.exists_isMaxOn kn continuous_norm.continuousOn
  have lt:‖z‖<Real.sqrt k:=by obtain ⟨b,u,hu,rfl⟩:=mem_iUnion.mp zm;exact spinPantsHole_inside_round hk rp rs b hu
  let a:=(‖z‖+Real.sqrt k)/2
  refine ⟨a,by dsimp [a];linarith [norm_nonneg z],by dsimp [a];linarith,?_⟩
  intro b v hv
  have m:v∈K:=mem_iUnion.mpr ⟨b,hv⟩
  rw [mem_ball,dist_zero_right]
  dsimp [a];linarith [show ‖v‖≤‖z‖ from max m]

def spinPantsHoleParameter {k:ℝ} (hk:1<k) (b:Bool):PartialDiffeomorph Rp Rp Sp ℂ ∞:=
  (SpinRiemannSphere.affineDisk 0 1 one_pos).chart.trans ((spinPlanarOuterDif hk).toPartialDiffeomorph.trans (spinPlanarInnerChart b).symm)

theorem spinPantsHoleParameter_write {k:ℝ} (hk:1<k) (b:Bool) (u:ℂ):
    (spinPantsHoleParameter hk b).symm u=SpinRiemannSphere.finite (spinPantsHoleCenterMap hk b u):=by
  change (SpinRiemannSphere.affineParameter 0).symm (spinPantsHoleCenterMap hk b u)=_
  rw [SpinRiemannSphere.affine_parameter_inverse,add_zero]

theorem spinPantsHole_disk {k r:ℝ} (hk:1<k) (b:Bool) (rp:0<r) (rs:r<1/2):
    ∃D:SpinParamDisk Sp,D.radius=r ∧ ∀U:Set ℂ,(∀z:ℂ,conj z∈U↔z∈U)→D.chart.symm '' U=SpinRiemannSphere.finite '' (spinPantsHoleCenterMap hk b '' U):=by
  let c:=spinPantsHoleParameter hk b
  have dom:closedBall (0:ℂ) r⊆c.target:=by
    intro z hz
    refine ⟨⟨spinPlanarInner_disk_inside b rs hz,trivial⟩,SpinRiemannSphere.affine_target 0 _⟩
  obtain ⟨D,dr,_,all⟩:=spinDisk_orientation_choice c rp dom
  refine ⟨D,dr,fun U inv=>?_⟩
  rw [all U inv,←image_comp]
  exact image_congr (fun z _=>spinPantsHoleParameter_write hk b z)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPantsHole_strict_margin
#print axioms TwoAxisHelicoid.Paper.spinPantsHole_disk
