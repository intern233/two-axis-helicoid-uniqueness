import TwoAxisHelicoid.PaperSpinRegularLevelSmoothCircles
import TwoAxisHelicoid.PaperSpinMorseSquareNeighborhood

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Metric Function
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]

structure SpinMorseLevelCircles (S:Set Y) (I:Type) where
  circles : I→SpinEmbeddedCircle Y
  param : (Σ _:I,OrientationCircle) ≃ₜ S
  value : ∀i q,(param ⟨i,q⟩).1=(circles i).curve.map q

def spinMorseLevelCircles_of_cover {S:Set Y} {I:Type} [Finite I] (u:I→SpinEmbeddedCircle Y)
    (apart:spinEmbeddedFamilyApart u) (all:(⋃i,range (u i).curve.map)=S) : SpinMorseLevelCircles S I := by
  let F (x:Σ _:I,OrientationCircle):=(u x.1).curve.map x.2
  have fc:Continuous F:=continuous_sigma_iff.mpr (fun i=>(u i).curve.map.continuous)
  have fi:Injective F:=by
    rintro ⟨i,p⟩ ⟨j,q⟩ eq
    by_cases ij:i=j
    · subst j
      exact congrArg (Sigma.mk i) ((u i).injective eq)
    · exact False.elim (disjoint_left.mp (apart ij) (mem_range_self p) ⟨q,eq.symm⟩)
  have rg:range F=S:=by
    rw [←all]
    ext y
    constructor
    · rintro ⟨⟨i,q⟩,rfl⟩
      exact mem_iUnion.mpr ⟨i,mem_range_self q⟩
    · intro hy
      obtain ⟨i,q,rfl⟩:=mem_iUnion.mp hy
      exact ⟨⟨i,q⟩,rfl⟩
  exact ⟨u,(fc.isClosedEmbedding fi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr rg),fun _ _=>rfl⟩

variable [CompactSpace Y] [ConnectedSpace Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E:Y→Type*) [∀b,TopologicalSpace (E b)] [∀b,AddCommGroup (E b)] [∀b,Module ℂ (E b)] [∀b,Module ℝ (E b)]
  [∀b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp] (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y))
  (sq:IsSurfaceSpinSquare E μ)

include E μ sq in
theorem spinActualRegularMorseCircles {f:Y→ℝ} (sf:ContMDiff Rp 𝓘(ℝ) ∞ f) {h:ℝ} (reg:∀y,f y=h → spinSurfaceRegularAt f y) :
    ∃ (I:Type) (_:Finite I),Nonempty (SpinMorseLevelCircles (f ⁻¹' {h}) I) := by
  obtain ⟨I,i,u,apart,cover⟩:=spinCompactRegularLevel_smoothCircles E μ sq sf reg
  exact ⟨I,inferInstance,⟨spinMorseLevelCircles_of_cover u apart cover⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinActualRegularMorseCircles
