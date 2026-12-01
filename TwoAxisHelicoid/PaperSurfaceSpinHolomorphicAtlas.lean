import TwoAxisHelicoid.PaperConstructedSpinHolomorphicBundle
import TwoAxisHelicoid.PaperQuadraticHolomorphicAtlasUniqueness
import TwoAxisHelicoid.PaperQuadraticSmoothAtlasCompatibility
import TwoAxisHelicoid.PaperSurfaceSpinDefinitions
import TwoAxisHelicoid.ComplexVectorBundleRealGeneral
import TwoAxisHelicoid.ComplexLineBundleScalarCompatibility

/-! Definition8.1(3): existence, uniqueness and original smooth-atlas
compatibility for ANY actual smooth spin line on ANY Riemann surface.
No holomorphic structure on the given spin line is supplied as input. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 3600000
variable {Y:Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E:Y → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
  [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [fbE:FiberBundle ℂ E]
  [vbE:VectorBundle ℂ ℂ E] [vrE:VectorBundle ℝ ℂ E]
  [hsE:ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]

theorem paper_surface_spin_holomorphic_atlas
    (μ:Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
    (hμ:IsSurfaceSpinSquare E μ) :
    ∃ fb:FiberBundle ℂ E,
      ∃ vb:(letI:=fb;VectorBundle ℂ ℂ E),
      ∃ _ha:(letI:=fb;letI:=vb;ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)),
        (letI:=fb;ContMDiff (𝓘(ℂ).prod 𝓘(ℂ))
          (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω μ) ∧
        ContMDiffBetweenBundleAtlases E E 𝓘(ℝ,ℂ) fbE fb ∞ id ∧
        ContMDiffBetweenBundleAtlases E E 𝓘(ℝ,ℂ) fb fbE ∞ id ∧
        (letI:=fb;∀ (S:∀ y,E y) (q:Y),
          (∀ᶠ y in 𝓝 q,ContinuousAt (fun b=>(⟨b,S b⟩:Bundle.TotalSpace ℂ E)) y) →
          (ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
            (fun b=>(⟨b,S b⟩:Bundle.TotalSpace ℂ E)) q ↔
          ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
            (fun b=>μ ⟨b,S b⟩) q)) ∧
        ∀ (fb':FiberBundle ℂ E) (vb':letI:=fb';VectorBundle ℂ ℂ E)
          (_ha':letI:=fb';letI:=vb';ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)),
          (letI:=fb';ContMDiff (𝓘(ℂ).prod 𝓘(ℂ))
            (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω μ) →
          ContMDiffBetweenBundleAtlases E E 𝓘(ℂ) fb fb' ω id ∧
            ContMDiffBetweenBundleAtlases E E 𝓘(ℂ) fb' fb ω id := by
  let :∀ b,IsScalarTower ℝ ℂ (E b):=complexLineBundle_scalar_compatible E
  let K:=fun b:Y=>TangentSpace 𝓘(ℂ) b →L[ℂ] Bundle.Trivial Y ℂ b
  let μf:∀ b,E b → K b:=fun b v=>(μ ⟨b,v⟩).2
  have normalized:(fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μf v.1 v.2⟩:SurfaceCotangentTotal (Y:=Y)))=μ:=by
    funext v
    cases h:μ v with
    | mk b η =>
      have hb:b=v.1:=by simpa only [h] using hμ.1 v
      subst b
      change (⟨v.1,(μ v).2⟩:SurfaceCotangentTotal (Y:=Y))=⟨v.1,η⟩
      rw [h]
  have smooth:ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
      (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞
      (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μf v.1 v.2⟩:SurfaceCotangentTotal (Y:=Y))):=by
    rw [normalized]
    exact hμ.2.2.2
  have hom:∀ b (a:ℂ) (v:E b),μf b (a • v)=a^2 • μf b v:=hμ.2.1
  have surj:∀ b,Function.Surjective (μf b):=by
    intro b η
    obtain ⟨q,hq⟩:=hμ.2.2.1 ⟨b,η⟩
    have base:q.1=b:=(hμ.1 q).symm.trans (congrArg Bundle.TotalSpace.proj hq)
    cases q with
    | mk c v =>
      dsimp only at base
      subst c
      refine ⟨v,?_⟩
      exact congrArg (fun w:SurfaceCotangentTotal (Y:=Y)=>(show ℂ →L[ℂ] ℂ from w.2)) hq
  obtain ⟨fb,vb,ha,hol⟩:=quadratic_line_holomorphic_structure_exists
    complexCovectorCoefficientEquiv E K μf smooth.continuous hom surj
  have originalSmooth:=smooth
  let _:=fb
  let _:=vb
  let _:=ha
  let vr:VectorBundle ℝ ℂ E:=inferInstance
  let sr:ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ):=inferInstance
  have newSmooth:ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
      (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞
      (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μf v.1 v.2⟩:SurfaceCotangentTotal (Y:=Y))):=
    (complex_contMDiff_bundle_real hol).of_le le_top
  have compatible:=quadratic_smooth_atlas_compatible complexCovectorCoefficientEquiv
    E K μf hom surj fbE fb vbE vb vrE vr hsE sr originalSmooth newSmooth
  refine ⟨fb,vb,ha,?_,compatible.1,compatible.2,?_,?_⟩
  · rw [← normalized]
    exact hol
  · intro S q hc
    have eq:(fun b=>(⟨b,μf b (S b)⟩:SurfaceCotangentTotal (Y:=Y)))=fun b=>μ ⟨b,S b⟩:=
      funext (fun b=>congrFun normalized ⟨b,S b⟩)
    rw [← eq]
    exact quadraticModel_section_holomorphic_iff complexCovectorCoefficientEquiv
      E K μf hol hom surj S q hc
  · intro fb' vb' ha' hol'
    have normalizedHol:letI:=fb';ContMDiff (𝓘(ℂ).prod 𝓘(ℂ))
        (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
        (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μf v.1 v.2⟩:SurfaceCotangentTotal (Y:=Y))):=by
      rw [normalized]
      exact hol'
    exact quadratic_holomorphic_atlas_unique complexCovectorCoefficientEquiv
      E K μf hom surj fb fb' vb vb' ha ha' hol normalizedHol

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_surface_spin_holomorphic_atlas
