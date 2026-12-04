import TwoAxisHelicoid.PaperGeneralSurfaceSpinTorsor
import TwoAxisHelicoid.PaperDoubleCoverSectionCriterion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Filter
open scoped Topology Manifold ContDiff
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]
variable (E F:Y→Type*)
    [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
    [∀ b,Module ℝ (F b)] [TopologicalSpace (Bundle.TotalSpace ℂ F)]
    [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (ν:Bundle.TotalSpace ℂ F→SurfaceCotangentTotal (Y:=Y))
    (sq:IsSurfaceSpinSquare E μ) (tq:IsSurfaceSpinSquare F ν)

theorem spinZeroDifference_root_section (zero:surfaceSpinDifferenceH1 E F μ ν sq tq=0) :
    ∃ v: Y→ℂ, Continuous (fun y=>(⟨y,v y⟩:Bundle.TotalSpace ℂ (spinHomVectorBundleCore E F).Fiber)) ∧
      ∀ y,spinHomQuadratic E F μ ν ⟨y,v y⟩=1 := by
  let _ : LocallyPathConnectedSpace Y:=ChartedSpace.locallyPathConnectedSpace ℂ Y
  let _ : PathConnectedSpace Y:=PathConnectedSpace.of_locallyPathConnectedSpace
  unfold surfaceSpinDifferenceH1 at zero
  obtain ⟨s,sec⟩:=(doubleCover_section_iff_zero _ _ _ _ _).mpr zero
  let v:=fun y=>(show ℂ from (s y).val.2)
  have eq (y:Y) : (⟨y,v y⟩:Bundle.TotalSpace ℂ (spinHomVectorBundleCore E F).Fiber)=(s y).val := by
    have h: (s y).val.1=y:=congrFun sec y
    rcases hs:s y with ⟨⟨b,a⟩,sq'⟩
    rw [hs] at h
    change b=y at h
    subst b
    dsimp [v]
    rw [hs]
  refine ⟨v,?_,fun y=>(congrArg (spinHomQuadratic E F μ ν) (eq y)).trans (s y).property⟩
  simp only [eq]
  exact continuous_subtype_val.comp s.continuous

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinZeroDifference_root_section
