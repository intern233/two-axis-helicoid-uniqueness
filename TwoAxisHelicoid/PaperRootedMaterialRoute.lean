import TwoAxisHelicoid.PaperMaterialLoopSeam
import Mathlib.Topology.Path

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped unitInterval

/-- Gluing two actual heights preserves every original material incidence
and the same uniform height tolerance, including at the join. -/
theorem material_join_tracks {X : Type*} [TopologicalSpace X] {a b c : X}
    (α : Path a b) (β : Path b c) (H : X→Set ℝ) (δ : ℝ)
    (f g : C(unitInterval,ℝ)) (seam : f 1=g 0)
    (hf : ∀ t, f t∈H (α t) ∧ |f t|<δ) (hg : ∀ t,g t∈H (β t) ∧ |g t|<δ) :
    ∃ h : C(unitInterval,ℝ), h 0=f 0 ∧ h 1=g 1 ∧ ∀ t,h t∈H ((α.trans β) t) ∧ |h t|<δ := by
  let p : Path (f 0) (f 1) := ⟨f,rfl,rfl⟩
  let q : Path (f 1) (g 1) := ⟨g,seam.symm,rfl⟩
  refine ⟨(p.trans q).toContinuousMap,(p.trans q).source,(p.trans q).target,?_⟩
  intro t
  change (p.trans q) t∈H ((α.trans β) t) ∧ |(p.trans q) t|<δ
  simp only [Path.trans_apply]
  split
  · exact hf _
  · exact hg _

/-- Append the chart graph to an incoming rooted path. This produces the
same value at the overlap point as a single continuous physical path. -/
theorem material_route_to_chart_point {o b z : ℂ} (α : Path o b) (β : Path b z)
    (H : ℂ→Set ℝ) (δ : ℝ) (f : C(unitInterval,ℝ)) (W : Set ℂ)
    (u : ℂ→ℝ) (cu : ContinuousOn u W) (within : ∀ t, β t∈W) (seam : f 1=u b)
    (hf : ∀ t,f t∈H (α t) ∧ |f t|<δ) (hu : ∀ y∈W,u y∈H y ∧ |u y|<δ) :
    ∃ g : C(unitInterval,ℝ), g 0=f 0 ∧ g 1=u z ∧
      ∀ t,g t∈H ((α.trans β) t) ∧ |g t|<δ := by
  let v : C(unitInterval,ℝ) := ⟨u ∘ β,cu.comp_continuous β.continuous within⟩
  have vs : v 0=u b := by change u (β 0)=u b;rw [β.source]
  have ve : v 1=u z := by change u (β 1)=u z;rw [β.target]
  obtain ⟨g,lo,hi,real⟩:=material_join_tracks α β H δ f v (seam.trans vs.symm) hf
    (fun t=>hu (β t) (within t))
  exact ⟨g,lo,hi.trans ve,real⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_join_tracks
#print axioms TwoAxisHelicoid.Paper.material_route_to_chart_point
