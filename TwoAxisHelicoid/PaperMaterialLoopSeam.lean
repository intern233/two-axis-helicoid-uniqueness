import TwoAxisHelicoid.PaperPhysicalOrderedPathLifts
import Mathlib.Topology.Path

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped unitInterval

/-- Traverse two rooted routes to the same seam point. The return loop
uses the reverse of the second route. Both half-parameters meet at its
midpoint, including the endpoints of the original parameter interval. -/
theorem material_return_loop_halves {X : Type*} [TopologicalSpace X] {o z : X}
    (α β : Path o z) :
    ∃ u v : C(unitInterval,unitInterval), u 0 = 0 ∧ v 0 = 1 ∧ u 1 = v 1 ∧
      (∀ t, (α.trans β.symm) (u t) = α t) ∧
      (∀ t, (α.trans β.symm) (v t) = β t) := by
  let u : C(unitInterval,unitInterval) := ⟨fun t => ⟨(t:ℝ)/2,
    by constructor <;> linarith [t.property.1,t.property.2]⟩,
    by fun_prop⟩
  let v : C(unitInterval,unitInterval) := ⟨fun t => ⟨1-(t:ℝ)/2,
    by constructor <;> linarith [t.property.1,t.property.2]⟩,
    by fun_prop⟩
  refine ⟨u,v,Subtype.ext (by norm_num [u]),Subtype.ext (by norm_num [v]),
    Subtype.ext (by norm_num [u,v]),?_,?_⟩
  · intro t
    rw [← Path.extend_extends',Path.extend_trans_of_le_half α β.symm (show ((u t:unitInterval):ℝ)≤1/2 by
      change (t:ℝ)/2≤1/2;linarith [t.property.2])]
    change α.extend (2*((t:ℝ)/2)) = α t
    rw [show 2*((t:ℝ)/2)=(t:ℝ) by ring,Path.extend_extends']
  · intro t
    rw [← Path.extend_extends',Path.extend_trans_of_half_le α β.symm (show 1/2≤((v t:unitInterval):ℝ) by
      change 1/2≤1-(t:ℝ)/2;linarith [t.property.2]),Path.extend_symm_apply]
    change β.extend (1-(2*(1-(t:ℝ)/2)-1)) = β t
    rw [show 1-(2*(1-(t:ℝ)/2)-1)=(t:ℝ) by ring,Path.extend_extends']

/-- A material return changes the root label, but gives exactly the same
physical height at the seam. Only small-track uniqueness on the two
individual paths is used. -/
theorem material_return_identifies_seam {X : Type*} [TopologicalSpace X] {o z : X}
    (α β : Path o z) (H : X → Set ℝ) (δ : ℝ)
    (unique : ∀ γ : Path o z, γ=α ∨ γ=β → ∀ a b : C(unitInterval,ℝ),
      (∀ t, |a t|<δ ∧ |b t|<δ) → (∀ t,a t∈H (γ t)) → (∀ t,b t∈H (γ t)) →
      a 0=b 0 → a=b)
    (h f g : C(unitInterval,ℝ)) (small : ∀ t, |h t|<δ ∧ |f t|<δ ∧ |g t|<δ)
    (loop : ∀ t,h t∈H ((α.trans β.symm) t))
    (forward : ∀ t, f t∈H (α t)) (backward : ∀ t, g t∈H (β t))
    (start : f 0=h 0) (finish : g 0=h 1) : f 1=g 1 := by
  obtain ⟨u,v,u0,v0,meet,left,right⟩:=material_return_loop_halves α β
  have first : f = h.comp u := unique α (Or.inl rfl) f (h.comp u)
    (fun t=>⟨(small t).2.1,(small (u t)).1⟩) forward
    (fun t=>left t ▸ loop (u t)) (by simpa only [ContinuousMap.comp_apply,u0] using start)
  have last : g = h.comp v := unique β (Or.inr rfl) g (h.comp v)
    (fun t=>⟨(small t).2.2,(small (v t)).1⟩) backward
    (fun t=>right t ▸ loop (v t)) (by simpa only [ContinuousMap.comp_apply,v0] using finish)
  rw [first,last,ContinuousMap.comp_apply,ContinuousMap.comp_apply,meet]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_return_loop_halves
#print axioms TwoAxisHelicoid.Paper.material_return_identifies_seam
