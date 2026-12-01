import TwoAxisHelicoid.PaperSmoothSpinSquarePullback
import TwoAxisHelicoid.ComplexLineBundleScalarCompatibility

/-! Definition8.1(2): an arbitrary smooth spin structure pulls back to
an actual smooth spin structure along any genuine biholomorphism. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle
open scoped Topology ContDiff Manifold Bundle
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]
  (φ : Y ≃ₘ^ω⟮𝓘(ℂ),𝓘(ℂ)⟯ Z)
variable (E : Z → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [∀ b,Module ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]

 def surfaceSpinPullbackTotal (μ:Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Z))
    (v:Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E)) :
    SurfaceCotangentTotal (Y:=Y) :=
  ⟨v.1,(μ ⟨φ v.1,v.2⟩).2.comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ v.1)⟩

 theorem paper_definition_8_1_part_2
    (μ:Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Z))
    (hμ:IsSurfaceSpinSquare E μ) :
    IsSurfaceSpinSquare (BiholomorphicSpinPullbackFiber φ E) (surfaceSpinPullbackTotal φ E μ) := by
  let :∀ b,IsScalarTower ℝ ℂ (E b):=complexLineBundle_scalar_compatible E
  let μf:∀ z,E z → SurfaceCanonicalFiber z:=fun z v=>(μ ⟨z,v⟩).2
  have normalized:(fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μf v.1 v.2⟩:SurfaceCotangentTotal (Y:=Z)))=μ:=by
    funext v
    change (⟨v.1,(μ v).2⟩:SurfaceCotangentTotal (Y:=Z))=μ v
    cases h:μ v with
    | mk b η =>
      have hb:b=v.1:=by simpa only [h] using hμ.1 v
      subst b
      rfl
  have hs:ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞
      (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μf v.1 v.2⟩:SurfaceCotangentTotal (Y:=Z))):=by
    rw [normalized]
    exact hμ.2.2.2
  have hom:∀ z (a:ℂ) (v:E z),μf z (a • v)=a^2 • μf z v:=hμ.2.1
  have surj:∀ z,Function.Surjective (μf z):=by
    intro z η
    obtain ⟨q,hq⟩:=hμ.2.2.1 ⟨z,η⟩
    have base:q.1=z:=(hμ.1 q).symm.trans (congrArg Bundle.TotalSpace.proj hq)
    cases q with
    | mk b v =>
      dsimp only at base
      subst b
      refine ⟨v,?_⟩
      exact congrArg (fun w:SurfaceCotangentTotal (Y:=Z)=>(show ℂ →L[ℂ] ℂ from w.2)) hq
  refine ⟨fun _=>rfl,?_,?_,?_⟩
  · intro y a v
    change (μf (φ y) (a • (v:E (φ y)))).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y)=
      a^2 • ((μf (φ y) v).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y))
    erw [hom,ContinuousLinearMap.smul_comp]
  · rintro ⟨y,η⟩
    obtain ⟨v,hv⟩:=surj (φ y) (η.comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ y)))
    refine ⟨⟨y,v⟩,?_⟩
    apply congrArg (fun ξ=>(⟨y,ξ⟩:SurfaceCotangentTotal (Y:=Y)))
    change (μf (φ y) v).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y)=η
    rw [hv]
    change ((η:ℂ →L[ℂ] ℂ).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ y))).comp
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y)=η
    have hi:=biholomorphic_mfderiv_left_inverse φ y
    change (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ y):ℂ →L[ℂ] ℂ).comp
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y)=ContinuousLinearMap.id ℂ ℂ at hi
    erw [ContinuousLinearMap.comp_assoc,hi]
    exact ContinuousLinearMap.comp_id η
  · exact biholomorphicSpinPullbackSquare_smooth φ E μf hs

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_definition_8_1_part_2
