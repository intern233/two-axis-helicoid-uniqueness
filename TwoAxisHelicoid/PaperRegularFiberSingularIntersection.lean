import TwoAxisHelicoid.PaperCircleDegreeSingularCharacter
import TwoAxisHelicoid.PaperSpinCrossingDegreeParity
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! A locally regular level of a circle map counts its actual singular H1
character, without assuming a finite fiber or choosing a distinguished lift. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology CategoryTheory
open scoped Topology

def spinCircleZeroRegular (u : C(OrientationCircle,OrientationCircle)) : Prop :=
  ∀ a : ℝ, u (a:OrientationCircle)=0 → ∃ (f : ℝ→ℝ) (v : ℝ), v≠0 ∧ HasDerivAt f v a ∧
    ∀ᶠ t in 𝓝 a,(f t:OrientationCircle)=u (t:OrientationCircle)

theorem equal_circle_lift_germs_differ_by_constant {F G : ℝ→ℝ} {a : ℝ}
    (cf : ContinuousAt F a) (cg : ContinuousAt G a) (eq : ∀ᶠ t in 𝓝 a,(F t:OrientationCircle)=(G t:OrientationCircle)) :
    ∀ᶠ t in 𝓝 a,F t=G t+(F a-G a) := by
  let h := fun t=>F t-G t
  have cont : ContinuousAt h a := cf.sub cg
  have integer {t : ℝ} (e : (F t:OrientationCircle)=(G t:OrientationCircle)) : ∃ k : ℤ,(k:ℝ)=h t := by
    have z : (h t:OrientationCircle)=0 := by
      change ((F t-G t:ℝ):OrientationCircle)=0
      rw [AddCircle.coe_sub,e,sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp z
    exact ⟨k,by simpa using hk⟩
  obtain ⟨m,hm⟩ := integer eq.self_of_nhds
  filter_upwards [eq,cont (Metric.ball_mem_nhds (h a) one_pos)] with t same near
  obtain ⟨k,hk⟩ := integer same
  change dist (h t) (h a)<1 at near
  rw [Real.dist_eq,←hk,←hm,abs_lt] at near
  have low : m-1<k := by exact_mod_cast (show (m:ℝ)-1<(k:ℝ) by linarith [near.1])
  have high : k<m+1 := by exact_mod_cast (show (k:ℝ)<(m:ℝ)+1 by linarith [near.2])
  have e : k=m := by omega
  have := hk.symm.trans ((congrArg (fun z : ℤ=>(z:ℝ)) e).trans hm)
  dsimp [h] at this
  linarith

theorem spinCircleZeroRegular.lift_hasDerivAt {u : C(OrientationCircle,OrientationCircle)} (reg : spinCircleZeroRegular u)
    (F : ℝ→ℝ) (cf : Continuous F) (proj : ∀ t,(F t:OrientationCircle)=u (t:OrientationCircle)) :
    ∀ a : ℝ,u (a:OrientationCircle)=0 → ∃ v : ℝ,v≠0 ∧ HasDerivAt F v a := by
  intro a zero
  obtain ⟨f,v,nv,hf,loc⟩ := reg a zero
  have agreement := equal_circle_lift_germs_differ_by_constant cf.continuousAt hf.continuousAt
    (loc.mono (fun t ht=>(proj t).trans ht.symm))
  exact ⟨v,nv,(hf.add_const (F a-f a)).congr_of_eventuallyEq agreement⟩

theorem spinCircleZeroRegular.finite {u : C(OrientationCircle,OrientationCircle)} (reg : spinCircleZeroRegular u) :
    (u ⁻¹' {0}).Finite := by
  obtain ⟨_,F,cf,proj,_⟩ := orientationCircle_degree_exists u.continuous
  have closed : IsClosed (u ⁻¹' {0}) := isClosed_singleton.preimage u.continuous
  apply closed.isCompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro q hq
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨v,nv,dx⟩ := reg.lift_hasDerivAt F cf proj x hq
  obtain ⟨w,nw,dw⟩ := spin_lift_sine_regular dx nv (by rw [proj];exact hq)
  have near := eventually_nhdsWithin_iff.mp (dw.eventually_ne (c:=0) nw)
  obtain ⟨U,sub,op,xu⟩ := mem_nhds_iff.mp near
  let π := fun t : ℝ=>(t:OrientationCircle)
  refine ⟨π '' U,(QuotientAddGroup.isOpenMap_coe : IsOpenMap π) U op,?_⟩
  ext y
  constructor
  · rintro ⟨⟨t,tm,rfl⟩,yt⟩
    have z : Real.sin (F t*Real.pi)=0 := (spin_sin_lift_zero_iff _).mpr (by rw [proj];exact yt)
    have e : t=x := by by_contra ne;exact sub tm ne z
    exact congrArg π e
  · rintro rfl
    exact ⟨⟨x,xu,rfl⟩,hq⟩

theorem regular_fiber_count_is_singular_character (u : C(OrientationCircle,OrientationCircle)) (reg : spinCircleZeroRegular u) :
    ((u ⁻¹' {0}).ncard:ZMod 2)=spinOrientationDegreeCharacter (geometricCircleHomologyClass u) := by
  obtain ⟨n,F,cf,proj,per⟩ := orientationCircle_degree_exists u.continuous
  rw [spinOrientationDegreeCharacter_apply u (show HasOrientationCircleDegree u n from ⟨F,cf,proj,per⟩)]
  exact transverse_circle_fiber_ncard_eq_lift_degree u F cf proj n per reg.finite (reg.lift_hasDerivAt F cf proj)

theorem regular_pullback_fiber_count_is_singular_character {X : Type} [TopologicalSpace X]
    (cut : C(X,OrientationCircle)) (u : C(OrientationCircle,X)) (reg : spinCircleZeroRegular (cut.comp u)) :
    (((cut.comp u) ⁻¹' {0}).ncard:ZMod 2)=
      spinOrientationDegreeCharacter (geometricSingularH1Map cut (geometricCircleHomologyClass u)) := by
  rw [geometricCircleHomologyClass_map]
  exact regular_fiber_count_is_singular_character _ reg

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regular_pullback_fiber_count_is_singular_character
