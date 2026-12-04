import TwoAxisHelicoid.PaperSpinHomSquarePreservation
import TwoAxisHelicoid.PaperActualCompactGeometricArf
import TwoAxisHelicoid.PaperActualCompactSpinSectionDimension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Module
open scoped Topology ContDiff Manifold

variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]
variable (E F:Y→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
    [∀ b,Module ℝ (F b)] [∀ b,IsScalarTower ℝ ℂ (F b)] [TopologicalSpace (Bundle.TotalSpace ℂ F)]
    [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (ν:Bundle.TotalSpace ℂ F→SurfaceCotangentTotal (Y:=Y))
    (sq:IsSurfaceSpinSquare E μ) (tq:IsSurfaceSpinSquare F ν)

omit [T2Space Y] [∀ b,IsScalarTower ℝ ℂ (E b)] [∀ b,IsScalarTower ℝ ℂ (F b)] in
theorem spinZeroDifference_original_H0_injective (zero:surfaceSpinDifferenceH1 E F μ ν sq tq=0) :
    ∃ L:surfaceOriginalSpinH0 E μ sq→ₗ[ℂ]surfaceOriginalSpinH0 F ν tq,Injective L := by
  obtain ⟨a,ca,root⟩:=spinZeroDifference_root_section E F μ ν sq tq zero
  let v:=spinHomApply E F a
  have good (s:surfaceOriginalSpinH0 E μ sq) : (fun y=>v y (s.val y))∈surfaceOriginalSpinH0 F ν tq := by
    rw [surfaceOriginalSpinH0_mem]
    obtain ⟨con,hol⟩:=(surfaceOriginalSpinH0_mem E μ sq s.val).mp s.property
    exact ⟨spinHomApply_section_continuous E F a ca s.val con,by
      have eq : (fun y=>ν ⟨y,v y (s.val y)⟩)=(fun y=>μ ⟨y,s.val y⟩):=funext fun y=>(spinHomApply_square E F μ ν sq tq root y _).2
      rw [eq];exact hol⟩
  let L:surfaceOriginalSpinH0 E μ sq→ₗ[ℂ]surfaceOriginalSpinH0 F ν tq:=
    {toFun:=fun s=>⟨fun y=>v y (s.val y),good s⟩
     map_add':=fun s t=>Subtype.ext (funext fun y=>(v y).map_add (s.val y) (t.val y))
     map_smul':=fun z s=>Subtype.ext (funext fun y=>(v y).map_smul z (s.val y))}
  refine ⟨L,fun {s t} eq=>Subtype.ext (funext fun y=>?_ )⟩
  have near:=congrArg (fun u:surfaceOriginalSpinH0 F ν tq=>u.val y) eq
  exact spinHomApply_injective E F a y (spinHomApply_square E F μ ν sq tq root y 0).1 near

theorem spinZeroDifference_original_H0_and_quadratic [CompactSpace Y] (zero:surfaceSpinDifferenceH1 E F μ ν sq tq=0) :
    finrank ℂ (surfaceOriginalSpinH0 E μ sq)=finrank ℂ (surfaceOriginalSpinH0 F ν tq) ∧
      surfaceSpinHomologyQuadratic E μ sq=surfaceSpinHomologyQuadratic F ν tq := by
  have same : surfaceSpinHomologyQuadratic E μ sq=surfaceSpinHomologyQuadratic F ν tq := by
    funext x
    rw [surfaceSpinHomologyQuadratic_difference E μ sq F ν tq,zero]
    simp
  have rev : surfaceSpinDifferenceH1 F E ν μ tq sq=0 := by
    ext x
    have h:=surfaceSpinHomologyQuadratic_difference F ν tq E μ sq x
    rw [same] at h
    exact add_left_cancel (show surfaceSpinHomologyQuadratic F ν tq x+surfaceSpinDifferenceH1 F E ν μ tq sq x=
        surfaceSpinHomologyQuadratic F ν tq x+0 by simpa only [add_zero] using h.symm)
  have _:=surfaceOriginalSpinH0_finite E μ sq
  have _:=surfaceOriginalSpinH0_finite F ν tq
  obtain ⟨L,hl⟩:=spinZeroDifference_original_H0_injective E F μ ν sq tq zero
  obtain ⟨T,ht⟩:=spinZeroDifference_original_H0_injective F E ν μ tq sq rev
  exact ⟨le_antisymm (LinearMap.finrank_le_finrank_of_injective hl) (LinearMap.finrank_le_finrank_of_injective ht),same⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinZeroDifference_original_H0_and_quadratic
