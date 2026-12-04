import TwoAxisHelicoid.OrientationCircleInvolution
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology ContDiff

/-- Usual real angular charts for a regular smooth circle map. A local read
may use a different integer translate at every input chart. -/
def SpinCircleRegularRead (h:OrientationCircle→OrientationCircle):Prop :=
  ∀ t:ℝ,∃ g:ℝ→ℝ,ContDiffAt ℝ ∞ g t ∧ deriv g t≠0 ∧
    ∀ᶠ v in 𝓝 t,(g v:OrientationCircle)=h (v:OrientationCircle)

/-- A degree-one regular smooth circle parametrization has a smooth,
strictly positive global real lift. -/
theorem spin_circle_regular_positive_lift (h:OrientationCircle ≃ₜ OrientationCircle)
    (degree:HasOrientationCircleDegree h 1) (regular:SpinCircleRegularRead h) :
    ∃ F:ℝ→ℝ,ContDiff ℝ ∞ F ∧ (∀ t,0<deriv F t) ∧
      (∀ t,(F t:OrientationCircle)=h (t:OrientationCircle)) ∧ ∀t,F (t+1)=F t+1 := by
  obtain ⟨F,cf,hF,hperiod⟩:=degree
  have per:∀t,F (t+1)=F t+1:=by simpa using hperiod
  have mono:StrictMono F:=orientationCircle_degree_one_lift_strictMono h.injective cf hF per
  have loc (t:ℝ):ContDiffAt ℝ ∞ F t ∧ deriv F t≠0:=by
    obtain ⟨g,sg,nz,read⟩:=regular t
    let c:=F t-g t
    let G:=fun v=>g v+c
    have at_t:G t=F t:=by dsimp [G,c];ring
    have cg:ContinuousAt G t:=sg.continuousAt.add continuousAt_const
    have eqc:(c:OrientationCircle)=0:=by
      rw [show c=F t-g t from rfl,AddCircle.coe_sub,hF,read.self_of_nhds,sub_self]
    obtain ⟨d,hd,eq⟩:=(AddCircle.isCoveringMap_coe (1:ℝ)).isLocalHomeomorph (F t)
    have hg:G t∈d.source:=at_t ▸ hd
    have equal:F=ᶠ[𝓝 t] G:=by
      filter_upwards [cf.continuousAt (d.open_source.mem_nhds hd),cg (d.open_source.mem_nhds hg),read] with v fv gv rv
      apply d.injOn fv gv
      rw [←eq]
      change (F v:OrientationCircle)=((g v+c:ℝ):OrientationCircle)
      rw [AddCircle.coe_add,eqc,add_zero,rv,hF]
    have sg':ContDiffAt ℝ ∞ G t:=sg.add contDiffAt_const
    refine ⟨sg'.congr_of_eventuallyEq equal,?_⟩
    rw [equal.deriv_eq]
    exact (show deriv G t=deriv g t by exact (sg.differentiableAt (by simp)).hasDerivAt.add_const c |>.deriv) ▸ nz
  refine ⟨F,contDiff_iff_contDiffAt.mpr (fun t=>(loc t).1),fun t=>?_,hF,per⟩
  exact lt_of_le_of_ne (mono.monotone.deriv_nonneg (x:=t)) (loc t).2.symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_circle_regular_positive_lift
