import TwoAxisHelicoid.TorusActualLifts
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Group.CocompactMap
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! A genuine essential embedded circle has a genuine periodic plane lift.
The lift is a proper embedded line and its period vector is nonzero.
No smoothness at the added end, affine circle classification, or primitive
lattice marking is supplied as input. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function Filter Real

theorem essential_torus_circle_has_nonzero_periodic_lift
    (L : PeriodPair) (u : C(Circle,PeriodTorus L))
    (noLift : ¬∃ G : C(Circle,ℂ), periodTorusProjection L ∘ G=u) :
    ∃ F : ℝ → ℂ, Continuous F ∧
      (∀ t, periodTorusProjection L (F t)=u (Circle.exp t)) ∧
      ∃ ω : ℂ, ω∈L.lattice ∧ ω≠0 ∧
        (∀ t, F (t+2*π)=F t+ω) ∧
        ∃ B : ℝ, ∀ t, ‖F t-(t/(2*π)) • ω‖≤B := by
  let : Fact (0 < 2*π) := ⟨by positivity⟩
  let g : C(ℝ,PeriodTorus L) := ⟨u ∘ Circle.exp,u.continuous.comp Circle.exp.continuous⟩
  obtain ⟨z,hz⟩ := (Quotient.mk_surjective : Surjective (periodTorusProjection L)) (g 0)
  obtain ⟨F,⟨_,lift⟩,_⟩ :=
    (periodTorusProjection_isCoveringMap L).existsUnique_continuousMap_lifts g 0 z hz
  have projection (t : ℝ) : periodTorusProjection L (F t)=u (Circle.exp t) := congrFun lift t
  let ω : ℂ := F (2*π)-F 0
  have lattice : ω∈L.lattice := (periodTorusProjection_eq_iff L _ _).mp (by
    rw [projection,projection,Circle.exp_two_pi,Circle.exp_zero])
  have period (t : ℝ) : F (t+2*π)=F t+ω := by
    have equal := (periodTorusProjection_isCoveringMap L).eq_of_comp_eq
      (F.continuous.comp (continuous_id.add continuous_const))
      (F.continuous.add continuous_const) (by
        funext r
        change periodTorusProjection L (F (r+2*π))=periodTorusProjection L (F r+ω)
        rw [periodTorusProjection_add_lattice L _ _ lattice,projection,projection,Circle.exp_add_two_pi]) 0 (by dsimp [ω]; simp)
    exact congrFun equal t
  have nonzero : ω≠0 := by
    intro zero
    have periodic : Periodic F (2*π) := fun t => by simpa only [zero,add_zero] using period t
    have continuous : Continuous periodic.lift := continuous_coinduced_dom.mpr F.continuous
    let G : C(Circle,ℂ) := ⟨periodic.lift ∘ AddCircle.homeomorphCircle'.symm,
      continuous.comp AddCircle.homeomorphCircle'.symm.continuous⟩
    apply noLift
    refine ⟨G,?_⟩
    funext q
    obtain ⟨t,rfl⟩ := Circle.exp_surjective q
    change periodTorusProjection L (periodic.lift
      (AddCircle.homeomorphCircle'.symm (AddCircle.homeomorphCircle' (t : AddCircle (2*π)))))=_
    rw [AddCircle.homeomorphCircle'.symm_apply_apply,periodic.lift_coe,projection]
  let remainder : ℝ → ℂ := fun t => F t-(t/(2*π)) • ω
  have continuousR : Continuous remainder := F.continuous.sub
    ((continuous_id.div_const _).smul continuous_const)
  have periodicR : Periodic remainder (2*π) := by
    intro t
    dsimp [remainder]
    rw [period,add_div,div_self (by positivity : 2*π≠0)]
    push_cast
    ring
  have continuousLift : Continuous periodicR.lift := continuous_coinduced_dom.mpr continuousR
  have compact : IsCompact (range (periodicR.lift : AddCircle (2*π) → ℂ)) :=
    isCompact_range continuousLift
  obtain ⟨B,bound⟩ := compact.isBounded.exists_norm_le
  exact ⟨F,F.continuous,projection,ω,lattice,nonzero,period,B,
    fun t => bound _ (mem_range_self (t : AddCircle (2*π)))⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.essential_torus_circle_has_nonzero_periodic_lift
