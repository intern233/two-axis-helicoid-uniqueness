import TwoAxisHelicoid.ReflectionChartSides
import Mathlib.Topology.Covering.Basic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function Complex
open scoped ComplexConjugate

theorem covering_reflection_chart
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) (cover : IsCoveringMap p) (f : X → X) (G : E → E)
    (equivariance : ∀ z, p (G z)=f (p z))
    (z : E) (e : OpenPartialHomeomorph X ℂ) (source : p z∈e.source) (center : e (p z)=0)
    (reflection : ∀ q∈e.source, f q∈e.source → e (f q)=conj (e q)) :
    ∃ d : OpenPartialHomeomorph E ℂ, z∈d.source ∧ d z=0 ∧
      ∀ w∈d.source, G w∈d.source → d (G w)=conj (d w) := by
  obtain ⟨a,present,projection⟩ := cover.isLocalHomeomorph z
  let d := a.trans e
  have formula (w : E) : d w=e (p w) := by
    change e (a w)=e (p w)
    rw [projection]
  have inSource {w : E} (hw : w∈d.source) : p w∈e.source := by
    rw [projection]
    exact hw.2
  refine ⟨d,⟨present,?_⟩,(formula z).trans center,?_⟩
  · change a z∈e.source
    rwa [← projection]
  · intro w hw hG
    rw [formula,formula,equivariance]
    exact reflection _ (inSource hw) (equivariance w ▸ inSource hG)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.covering_reflection_chart
