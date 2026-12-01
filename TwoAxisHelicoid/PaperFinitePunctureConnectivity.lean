import TwoAxisHelicoid.PaperAxisEssential
import TwoAxisHelicoid.TorusActualLifts
import Mathlib.Analysis.Normed.Module.Connected

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Topology Function

theorem torus_two_point_complement_connected (L : PeriodPair) (a b : PeriodTorus L) :
    IsConnected ({a,b} : Set (PeriodTorus L))ᶜ := by
  let π := periodTorusProjection L
  have countableFiber (q : PeriodTorus L) : (π ⁻¹' {q}).Countable := by
    let : DiscreteTopology (π ⁻¹' {q}) := ((periodTorusProjection_isCoveringMap L) q).discreteTopology_fiber
    exact countable_of_Lindelof_of_discrete
  have countable : (π ⁻¹' {a,b}).Countable := by
    rw [show ({a,b} : Set (PeriodTorus L))={a}∪{b} from rfl,preimage_union]
    exact (countableFiber a).union (countableFiber b)
  have connected := countable.isConnected_compl_of_one_lt_rank (by simp)
  have image : π '' (π ⁻¹' {a,b})ᶜ=({a,b} : Set (PeriodTorus L))ᶜ := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact hz
    · intro q hq
      obtain ⟨z,rfl⟩ := (Quotient.mk_surjective : Surjective π) q
      exact ⟨z,hq,rfl⟩
  rw [← image]
  exact connected.image π QuotientAddGroup.continuous_mk.continuousOn

namespace Paper

theorem PaperSurface.complement_point_connected (s : PaperSurface) (p : s.carrier) :
    IsConnected ({p} : Set s.carrier)ᶜ := by
  let : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  let T := s.topologicalCompactification
  let j : s.carrier → PeriodTorus s.modelTorus := T ∘ OnePoint.some
  have image : j '' ({p} : Set s.carrier)ᶜ=
      ({T (p : OnePoint s.carrier),T OnePoint.infty} : Set (PeriodTorus s.modelTorus))ᶜ := by
    ext q
    constructor
    · rintro ⟨x,hx,rfl⟩
      rintro (eq|eq)
      · exact hx (OnePoint.coe_eq_coe.mp (T.injective eq))
      · exact OnePoint.coe_ne_infty _ (T.injective eq)
    · intro hq
      have ne : T.symm q≠OnePoint.infty := by
        intro h
        apply hq
        exact Or.inr (by simpa only [mem_singleton_iff,T.apply_symm_apply] using congrArg T h)
      obtain ⟨x,hx⟩ := OnePoint.ne_infty_iff_exists.mp ne
      have value : j x=q := by
        change T (x : OnePoint s.carrier)=q
        simpa only [T.apply_symm_apply] using congrArg T hx
      refine ⟨x,?_,value⟩
      intro xp
      subst x
      exact hq (Or.inl value.symm)
  have connected := torus_two_point_complement_connected s.modelTorus
    (T (p : OnePoint s.carrier)) (T OnePoint.infty)
  rw [← image] at connected
  have embedding : IsEmbedding j := T.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  refine ⟨?_,embedding.isInducing.isPreconnected_image.mp connected.isPreconnected⟩
  obtain ⟨q,x,hx,_⟩ := connected.nonempty
  exact ⟨x,hx⟩

end Paper
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.torus_two_point_complement_connected
#print axioms TwoAxisHelicoid.Paper.PaperSurface.complement_point_connected
