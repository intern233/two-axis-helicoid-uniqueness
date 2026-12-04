import TwoAxisHelicoid.PaperRawSingularFiniteLength
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology Function Filter
open scoped NNReal

/-- A global graph over one linear coordinate admits an ambient
bi-Lipschitz straightening preserving that coordinate at every point. -/
theorem lipschitz_graph_ambient_straightening (f:E3→L[ℝ]ℝ) (γ:ℝ→E3)
    {K:ℝ≥0} (lip:LipschitzWith K γ) (left:LeftInverse f γ) :
    ∃ (H:E3≃ₜE3) (v:E3) (K₁ K₂:ℝ≥0), f v=1 ∧ LipschitzWith K₁ H ∧ LipschitzWith K₂ H.symm ∧
      (∀ x,f (H x)=f x) ∧ ∀ t:ℝ,H (γ t)=t • v := by
  let v:=γ 1
  have one : f v=1 := left 1
  let V:ℝ→L[ℝ]E3:=(ContinuousLinearMap.id ℝ ℝ).smulRight v
  let δ (t:ℝ):=γ t-V t
  have ld := lip.sub V.lipschitzWith
  have ld' := ld.comp f.lipschitzWith
  let F (x:E3):=x-δ (f x)
  let G (x:E3):=x+δ (f x)
  have lf:=LipschitzWith.id.sub ld'
  have lg:=LipschitzWith.id.add ld'
  have hom (t:ℝ) : f (δ t)=0 := by
    change f (γ t-t • v)=0
    simp [left t,one]
  have hF (x) : f (F x)=f x := by simp [F,hom]
  have hG (x) : f (G x)=f x := by simp [G,hom]
  have gf : LeftInverse G F := by intro x; dsimp only [G]; rw [hF]; exact sub_add_cancel _ _
  have fg : RightInverse G F := by intro x; dsimp only [F]; rw [hG]; exact add_sub_cancel_right _ _
  let H:E3≃ₜE3 := ⟨⟨F,G,gf,fg⟩,lf.continuous,lg.continuous⟩
  refine ⟨H,v,_,_,one,lf,lg,hF,?_⟩
  intro t
  change γ t-δ (f (γ t))=t • v
  rw [left t]
  exact sub_sub_cancel _ _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.lipschitz_graph_ambient_straightening
