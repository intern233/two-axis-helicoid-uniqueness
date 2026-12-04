import TwoAxisHelicoid.PaperSpinJoukowskiCapUniformizer
import TwoAxisHelicoid.PaperSpinCenteredSphereDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold
local notation "Cp" => 𝓘(ℂ,ℂ)

theorem spinJoukowskiCapRead_hol {v:ℂ} (inside:‖v‖<1):AnalyticAt ℂ spinJoukowskiCapRead v:=
  (analyticAt_const.mul analyticAt_id).div (analyticAt_const.add (analyticAt_id.pow 2)) (spinJoukowskiCapRead_denom inside)

def spinJoukowskiCapChart:PartialDiffeomorph Cp Cp ℂ ℂ ω where
  toFun:=spinJoukowskiCapRead
  invFun:=spinJoukowskiCapInverse
  source:={v | ‖v‖<1 ∧ ‖spinJoukowskiCapRead v‖<2}
  target:=ball 0 2
  map_source':=fun _ h=>by simpa only [mem_ball,dist_zero_right] using h.2
  map_target':=by
    intro t ht
    have n:‖t‖<2:=by simpa only [mem_ball,dist_zero_right] using ht
    obtain ⟨_,inside,inv⟩:=spinJoukowskiCapInverse_good n
    exact ⟨inside,by rw [inv];exact n⟩
  left_inv':=by
    rintro v ⟨inside,hit⟩
    obtain ⟨_,small,inv⟩:=spinJoukowskiCapInverse_good hit
    exact spinJoukowskiCapRead_injective small inside inv
  right_inv':=fun _ h=>(spinJoukowskiCapInverse_good (by simpa only [mem_ball,dist_zero_right] using h)).2.2
  open_source:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro v ⟨a,b⟩
    exact (continuous_norm.continuousAt.eventually_lt_const a).and
      ((spinJoukowskiCapRead_hol a).continuousAt.norm.eventually_lt_const b)
  open_target:=isOpen_ball
  contMDiffOn_toFun:=fun _ h=>(spinJoukowskiCapRead_hol h.1).contDiffAt.contMDiffAt.contMDiffWithinAt
  contMDiffOn_invFun:=fun _ h=>(spinJoukowskiCapInverse_good (by simpa only [mem_ball,dist_zero_right] using h)).1.contDiffAt.contMDiffAt.contMDiffWithinAt

def spinJoukowskiSphereCap (side:Bool):PartialDiffeomorph Cp Cp SpinRiemannSphere ℂ ω:=
  (if side then spinMaximalAnalyticChart SpinRiemannSphere.pole SpinRiemannSphere.pole_maximal
   else spinMaximalAnalyticChart SpinRiemannSphere.plane SpinRiemannSphere.plane_maximal).trans spinJoukowskiCapChart

theorem spinJoukowskiSphereCap_target (side:Bool) {t:ℂ} (ht:‖t‖<2):t∈(spinJoukowskiSphereCap side).target:=by
  have mem:t∈spinJoukowskiCapChart.target:=by change t∈ball (0:ℂ) 2;simpa only [mem_ball,dist_zero_right] using ht
  cases side
  · exact ⟨mem,mem_univ _⟩
  · exact ⟨mem,⟨mem_univ _,mem_univ _⟩⟩

def spinFinitePairSphereDisk (side:Bool):SpinParamDisk SpinRiemannSphere:=
  .ofHolomorphic (spinJoukowskiSphereCap side) (r:=3/2) (by norm_num) (by
    intro t ht
    apply spinJoukowskiSphereCap_target side
    have n:‖t‖≤3/2:=by simpa only [mem_closedBall,dist_zero_right] using ht
    linarith)

theorem spin_finite_pair_disks_disjoint:Disjoint ((spinFinitePairSphereDisk false).disk (3/2))
    ((spinFinitePairSphereDisk true).disk (3/2)):=by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  have lim {t:ℂ} (mem:t∈closedBall (0:ℂ) (3/2)):‖spinJoukowskiCapInverse t‖<1:=by
    have n:‖t‖≤3/2:=by simpa only [mem_closedBall,dist_zero_right] using mem
    exact (spinJoukowskiCapInverse_good (by linarith : ‖t‖<2)).2.1
  let a:=spinJoukowskiCapInverse u
  let b:=spinJoukowskiCapInverse v
  change SpinRiemannSphere.inversion (SpinRiemannSphere.finite b)=SpinRiemannSphere.finite a at eq
  by_cases empty:b=0
  · rw [empty,SpinRiemannSphere.inversion_zero] at eq
    exact OnePoint.infty_ne_coe _ eq
  · rw [SpinRiemannSphere.finite_inversion empty] at eq
    have ab:b⁻¹=a:=OnePoint.coe_injective eq
    have prod:a*b=1:=by rw [←ab,inv_mul_cancel₀ empty]
    have small:‖a*b‖<1:=by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (lim hv).le (norm_nonneg a)).trans_lt (by simpa only [mul_one] using lim hu)
    simp [prod] at small

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinFinitePairSphereDisk
#print axioms TwoAxisHelicoid.Paper.spin_finite_pair_disks_disjoint
