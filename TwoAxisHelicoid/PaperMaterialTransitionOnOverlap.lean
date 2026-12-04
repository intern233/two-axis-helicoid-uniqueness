import TwoAxisHelicoid.PaperMaterialChartOverlap
import TwoAxisHelicoid.PaperRootedMaterialRoute

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped unitInterval

/-- Compute the transition on an entire physical chart overlap by tracking
one based loop. Its initial and terminal heights may differ. The material
heights of the two extended charts agree on the whole overlap. -/
theorem physical_chart_return_identifies_overlap {o a b z : ℂ}
    {K U V : Set ℂ} (uK : U⊆K) (vK : V⊆K) (uv : IsPathConnected (U∩V)) (zi : z∈U∩V)
    (H : ℂ→Set ℝ) (δ : ℝ)
    (order : ∀ γ : C(unitInterval,ℂ), (∀ t, γ t∈K) → ∀ f g : unitInterval→ℝ,
      Continuous f → Continuous g → (∀ t, |f t|<δ ∧ |g t|<δ) →
      (∀ t,f t∈H (γ t)) → (∀ t,g t∈H (γ t)) →
      (f 0=g 0 → f=g) ∧ (f 0<g 0 → ∀ t,f t<g t))
    (α : Path o a) (β : Path a z) (α' : Path o b) (β' : Path b z)
    (root1 : ∀ t,α t∈K) (root2 : ∀ t,α' t∈K)
    (local1 : ∀ t,β t∈U) (local2 : ∀ t,β' t∈V)
    (f g h : C(unitInterval,ℝ)) (first : ∀ t,f t∈H (α t) ∧ |f t|<δ)
    (second : ∀ t,g t∈H (α' t) ∧ |g t|<δ)
    (returned : ∀ t,h t∈H (((α.trans β).trans (α'.trans β').symm) t) ∧ |h t|<δ)
    (beginRoot : f 0=h 0) (endRoot : g 0=h 1)
    (u v : ℂ→ℝ) (cu : ContinuousOn u U) (cv : ContinuousOn v V)
    (chart1 : ∀ y∈U,u y∈H y ∧ |u y|<δ) (chart2 : ∀ y∈V,v y∈H y ∧ |v y|<δ)
    (at1 : f 1=u a) (at2 : g 1=v b) : EqOn u v (U∩V) := by
  obtain ⟨A,A0,A1,dataA⟩:=material_route_to_chart_point α β H δ f U u cu local1 at1 first chart1
  obtain ⟨B,B0,B1,dataB⟩:=material_route_to_chart_point α' β' H δ g V v cv local2 at2 second chart2
  have inside {x y : ℂ} (p : Path o x) (q : Path x y)
      (ip : ∀ t,p t∈K) (iq : ∀ t,q t∈K) (t : unitInterval) : (p.trans q) t∈K := by
    rw [Path.trans_apply]; split <;> first | exact ip _ | exact iq _
  have join := material_return_identifies_seam (α.trans β) (α'.trans β') H δ (by
    intro γ same p q small hp hq atZero
    have all : ∀ t,γ t∈K := by
      rcases same with rfl|rfl
      · exact inside _ _ root1 (fun t=>uK (local1 t))
      · exact inside _ _ root2 (fun t=>vK (local2 t))
    exact ContinuousMap.ext (fun t=>congrFun ((order γ.toContinuousMap all p q
      p.continuous q.continuous small hp hq).1 atZero) t))
    h A B (fun t=>⟨(returned t).2,(dataA t).2,(dataB t).2⟩)
    (fun t=>(returned t).1) (fun t=>(dataA t).1) (fun t=>(dataB t).1)
    (A0.trans beginRoot) (B0.trans endRoot)
  exact (material_chart_overlap_order H δ order uv (fun _ h=>uK h.1) u v
    (cu.mono inter_subset_left) (cv.mono inter_subset_right)
    (fun y hy=>⟨(chart1 y hy.1).2,(chart2 y hy.2).2⟩)
    (fun y hy=>⟨(chart1 y hy.1).1,(chart2 y hy.2).1⟩) zi).1
      (A1.symm.trans (join.trans B1))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_chart_return_identifies_overlap
