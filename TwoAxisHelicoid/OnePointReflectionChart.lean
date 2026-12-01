import TwoAxisHelicoid.ComplexEndOnePointCharts
import Mathlib.Topology.Compactification.OnePoint.Basic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function Complex
open scoped ComplexConjugate

/-- A reflection chart at an ordinary point transports through the actual
one-point compactification and any topological model of that compactification.
There is no chart or analytic claim at the added point. -/
theorem onePoint_conjugated_reflection_chart
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (T : OnePoint M ≃ₜ N) (f : M ≃ₜ M)
    (p : M) (e : OpenPartialHomeomorph M ℂ) (source : p∈e.source) (center : e p=0)
    (reflection : ∀ q∈e.source, f q∈e.source → e (f q)=conj (e q)) :
    ∃ d : OpenPartialHomeomorph N ℂ, T (p : OnePoint M)∈d.source ∧
      d (T (p : OnePoint M))=0 ∧
      ∀ q∈d.source, (T.symm.trans (f.onePointCongr.trans T)) q∈d.source →
        d ((T.symm.trans (f.onePointCongr.trans T)) q)=conj (d q) := by
  let a := finiteOnePointChart e
  let d := T.symm.toOpenPartialHomeomorph.trans a
  have formula (q : N) : d q=a (T.symm q) := rfl
  have inSource (q : N) : q∈d.source ↔ T.symm q∈a.source := by
    change q∈Set.univ ∧ T.symm q∈a.source ↔ _
    simp only [mem_univ,true_and]
  have sourceA : (p : OnePoint M)∈a.source := (finiteOnePointChart_coe_source e p).mpr source
  refine ⟨d,(inSource _).mpr (by simpa using sourceA),?_,?_⟩
  · rw [formula,T.symm_apply_apply]
    exact center
  · intro q hq hF
    have h := (inSource q).mp hq
    obtain ⟨x,hx,eqx⟩ := h
    have qx : q=T (x : OnePoint M) := by
      simpa using congrArg T eqx.symm
    subst q
    have fxSource : f x∈e.source := by
      have hfx := (inSource _).mp hF
      change T.symm (T (f.onePointCongr (T.symm (T (x : OnePoint M)))))∈a.source at hfx
      simp only [T.symm_apply_apply] at hfx
      exact (finiteOnePointChart_coe_source e (f x)).mp hfx
    change a (T.symm (T (f.onePointCongr (T.symm (T (x : OnePoint M))))))=
      conj (a (T.symm (T (x : OnePoint M))))
    simp only [T.symm_apply_apply]
    exact reflection x hx fxSource

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.onePoint_conjugated_reflection_chart
