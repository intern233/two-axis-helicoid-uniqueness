import TwoAxisHelicoid.PaperSpinMarkedPullbackSmooth
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Filter Complex Manifold
open scoped Topology Manifold ContDiff Bundle
open scoped SmoothPlanarSpin
variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
variable (f:ContMDiffMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Y Z ∞)
variable (E:Z→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]

namespace SpinMarked
scoped instance pullbackAddGroup : ∀ y,AddCommGroup ((f *ᵖ E) y):=fun y=>inferInstanceAs (AddCommGroup (E (f y)))
end SpinMarked
open scoped SpinMarked

omit [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] in
theorem spinMarkedPullback_is_square
    (oriented : ∀ y,0<LinearMap.det (spinMarkDerivative f y).toLinearMap)
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Z)) (sq:IsSurfaceSpinSquare E μ) :
    IsSurfaceSpinSquare (f *ᵖ E) (spinMarkedPullbackSquare f E μ) := by
  let _ : ∀ b,IsScalarTower ℝ ℂ (E b):=complexLineBundle_scalar_compatible E
  let u:=fun (z:Z) (v:E z)=>(show ℂ→L[ℂ]ℂ from (μ ⟨z,v⟩).2)
  have hom (z:Z) (c:ℂ) (v:E z) : u z (c • v)=c^2 • u z v:=sq.2.1 z c v
  have surj (z:Z) : Surjective (u z) := by
    intro ξ
    obtain ⟨⟨b,v⟩,eq⟩:=sq.2.2.1 ⟨z,ξ⟩
    have hb:b=z:=(sq.1 _).symm.trans (congrArg Bundle.TotalSpace.proj eq)
    subst b
    exact ⟨v,congrArg (fun w:SurfaceCotangentTotal (Y:=Z)=>(show ℂ→L[ℂ]ℂ from w.2)) eq⟩
  refine ⟨fun _=>rfl,?_,?_,spinMarkedPullbackSquare_smooth f E μ sq⟩
  · intro y a v
    change (u (f y) (a • (v:E (f y)))).comp _=a^2 • ((u (f y) v).comp _)
    erw [hom,ContinuousLinearMap.smul_comp]
  · rintro ⟨y,η⟩
    let a:=spinMarkDz (spinMarkDerivative f y)
    have nz : a≠0:=(spinMark_positive_unit ((spinMark_positive_det_iff _).mp (oriented y)) (v:=(1:ℂ)) one_ne_zero).1
    let h : ℂ→L[ℂ]ℂ:=η
    obtain ⟨v,hv⟩:=surj (f y) (a⁻¹ • h)
    refine ⟨⟨y,v⟩,?_⟩
    apply congrArg (fun ξ=>(⟨y,ξ⟩:SurfaceCotangentTotal (Y:=Y)))
    change (u (f y) v).comp (spinMarkPart (spinMarkDerivative f y))=η
    rw [hv]
    apply ContinuousLinearMap.ext
    intro z
    change a⁻¹*h (a*(show ℂ from z))=h z
    rw [spinMark_line_scalar h,spinMark_line_scalar h (show ℂ from z)]
    field_simp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMarkedPullback_is_square
