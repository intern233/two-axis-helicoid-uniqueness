import TwoAxisHelicoid.PaperSpinLogPolarDescent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Manifold ContDiff
local notation "R2" => ℝ × ℝ
local notation "I2" => 𝓘(ℝ,R2)
local notation "Rp" => 𝓘(ℝ,ℂ)

def spinPolarPlaneDiffeomorphism (K:R2≃ₘ^∞⟮I2,I2⟯R2)
    (deck:∀k p,K (spinCylinderTranslate k p)=spinCylinderTranslate k (K p)) (R:ℝ)
    (fixed:∀p:R2,R≤|p.2|→K p=p):ℂ≃ₘ^∞⟮Rp,Rp⟯ℂ:=by
  have dinv:∀k p,K.symm (spinCylinderTranslate k p)=spinCylinderTranslate k (K.symm p):=
    spinCylinder_inverse_deck K.toHomeomorph deck
  have fi (p:R2) (hp:R≤|p.2|):K.symm p=p:=(congrArg K.symm (fixed p hp)).symm.trans (K.symm_apply_apply _)
  exact { toFun:=spinPolarDescend K
          invFun:=spinPolarDescend K.symm
          left_inv:=spinPolarDescend_inverse deck dinv K.symm_apply_apply
          right_inv:=spinPolarDescend_inverse dinv deck K.apply_symm_apply
          contMDiff_toFun:=(spinPolarDescend_smooth deck K.contMDiff.contDiff fixed).contMDiff
          contMDiff_invFun:=(spinPolarDescend_smooth dinv K.symm.contMDiff.contDiff fi).contMDiff }

def spinOnePointPlaneMap (F:ℂ≃ₘ^∞⟮Rp,Rp⟯ℂ) (p:SpinRiemannSphere):SpinRiemannSphere:=F.toHomeomorph.onePointCongr p

theorem spin_compact_sphere_map_smooth (F:ℂ≃ₘ^∞⟮Rp,Rp⟯ℂ) {R:ℝ} (fix:∀z:ℂ,R≤‖z‖→F z=z):
    ContMDiff Rp Rp ∞ (spinOnePointPlaneMap F):=by
  intro p
  cases p using OnePoint.rec with
  | coe z=>
    let d:=spinUnderlyingRealChart (spinMaximalAnalyticChart SpinRiemannSphere.plane SpinRiemannSphere.plane_maximal)
    have src:SpinRiemannSphere.finite z∈d.source:=⟨z,mem_univ _,rfl⟩
    have h1:=d.contMDiffOn_toFun.contMDiffAt (d.open_source.mem_nhds src)
    have h2:ContMDiffAt Rp Rp ∞ d.symm (F z):=d.symm.contMDiffOn_toFun.contMDiffAt (d.open_target.mem_nhds (mem_univ _))
    apply ((h2.comp z F.contMDiff.contMDiffAt).comp (SpinRiemannSphere.finite z) h1).congr_of_eventuallyEq
    filter_upwards [d.open_source.mem_nhds src] with x hx
    obtain ⟨w,_,rfl⟩:=hx;rfl
  | infty=>
    let U:Set SpinRiemannSphere:=(SpinRiemannSphere.finite '' closedBall (0:ℂ) R)ᶜ
    have op:IsOpen U:=OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_closedBall,isCompact_closedBall _ _⟩
    have inf:SpinRiemannSphere.infinity∈U:=by change OnePoint.infty ∉ OnePoint.some '' _;simp
    apply (contMDiffAt_id (I:=Rp) (n:=∞)).congr_of_eventuallyEq
    filter_upwards [op.mem_nhds inf] with x hx
    cases x using OnePoint.rec with
    | infty=>rfl
    | coe z=>
      have out:z∉closedBall (0:ℂ) R:=fun h=>hx ⟨z,h,rfl⟩
      have large:R≤‖z‖:=by rw [←dist_zero_right];exact le_of_lt (lt_of_not_ge out)
      exact congrArg SpinRiemannSphere.finite (fix z large)

def spinCompactifyPlaneDiffeomorphism (F:ℂ≃ₘ^∞⟮Rp,Rp⟯ℂ) {R:ℝ} (fix:∀z:ℂ,R≤‖z‖→F z=z):
    SpinRiemannSphere≃ₘ^∞⟮Rp,Rp⟯SpinRiemannSphere where
  toEquiv:=F.toHomeomorph.onePointCongr.toEquiv
  contMDiff_toFun:=spin_compact_sphere_map_smooth F fix
  contMDiff_invFun:=spin_compact_sphere_map_smooth (R:=R) F.symm (fun z h=>(congrArg F.symm (fix z h)).symm.trans (F.symm_apply_apply _))

def spinPolarSphereDiffeomorphism (K:R2≃ₘ^∞⟮I2,I2⟯R2)
    (deck:∀k p,K (spinCylinderTranslate k p)=spinCylinderTranslate k (K p)) (R:ℝ)
    (fixed:∀p:R2,R≤|p.2|→K p=p):SpinRiemannSphere≃ₘ^∞⟮Rp,Rp⟯SpinRiemannSphere:=
  spinCompactifyPlaneDiffeomorphism (spinPolarPlaneDiffeomorphism K deck R fixed) (fun _ h=>spinPolarDescend_large fixed h)

theorem spinPolarSphere_projection (K:R2≃ₘ^∞⟮I2,I2⟯R2)
    (deck:∀k p,K (spinCylinderTranslate k p)=spinCylinderTranslate k (K p)) (R:ℝ)
    (fixed:∀p:R2,R≤|p.2|→K p=p) (p:R2):
    spinPolarSphereDiffeomorphism K deck R fixed (SpinRiemannSphere.finite (spinLogPolarExp p))=SpinRiemannSphere.finite (spinLogPolarExp (K p)):=
  congrArg SpinRiemannSphere.finite (spinPolarDescend_spec deck p)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPolarSphereDiffeomorphism
#print axioms TwoAxisHelicoid.Paper.spinPolarSphere_projection
