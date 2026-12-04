import TwoAxisHelicoid.PaperSpinPhysicalCylinderCriterion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {A:Set Y} {C:Set Z} {I:Type} {d:ℝ}

theorem spinPhysicalRightPatch_of_parameter (H:A ≃ₜ SpinSaddleCylinders I d ⊕ C) (z:C) (F:Y→Z) (G:Z→Y)
    (realize:∀u:C,(H.symm (Sum.inr u)).1=G u.1) (read:∀u:C,F (G u.1)=u.1)
    (sf:ContMDiffAt Rp Rp ∞ F (G z.1)) (sg:ContMDiffAt Rp Rp ∞ G z.1) :
    SpinPhysicalRightPatch A C d I H (H.symm (Sum.inr z)) := by
  let x:=H.symm (Sum.inr z)
  refine ⟨z,F,G,H.apply_symm_apply _,realize z ▸ sf,sg,?_⟩
  let P (b:SpinSaddleCylinders I d ⊕ C):=∃u:C,b=Sum.inr u ∧ F (H.symm b).1=u.1 ∧ G u.1=(H.symm b).1
  have near:∀ᶠ b in 𝓝 (Sum.inr z:SpinSaddleCylinders I d ⊕ C),P b:=by
    rw [nhds_inr,eventually_map]
    filter_upwards with u
    exact ⟨u,rfl,(congrArg F (realize u)).trans (read u),(realize u).symm⟩
  have gx:∀ᶠ y in 𝓝 x,P (H y):=H.continuous.continuousAt.eventually (show ∀ᶠ b in 𝓝 (H x),P b from (H.apply_symm_apply _ : H x=_) ▸ near)
  filter_upwards [gx] with y hy
  obtain ⟨u,h1,h2,h3⟩:=hy
  exact ⟨u,h1,by simpa only [H.symm_apply_apply] using h2,by simpa only [H.symm_apply_apply] using h3⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPhysicalRightPatch_of_parameter
