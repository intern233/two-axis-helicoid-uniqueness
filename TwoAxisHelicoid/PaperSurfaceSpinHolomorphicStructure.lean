import TwoAxisHelicoid.PaperSurfaceSpinHolomorphicAtlas
import TwoAxisHelicoid.PaperQuadraticSectionCriterion
import TwoAxisHelicoid.PaperMeromorphicLocalFrames

/-! Definition 8.1(3) with uniqueness stated using precisely the paper's
local-section square criterion. Holomorphy of the total square map for
another proposed atlas is proved, not supplied as an additional input.
Meromorphic local-frame representation is provided by the last import. -/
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

theorem paper_definition_8_1_part_3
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
          (letI:=fb';∀ (S:∀ y,E y) (q:Y),
            (∀ᶠ y in 𝓝 q,ContinuousAt (fun b=>(⟨b,S b⟩:Bundle.TotalSpace ℂ E)) y) →
            (ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
              (fun b=>(⟨b,S b⟩:Bundle.TotalSpace ℂ E)) q ↔
            ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
              (fun b=>μ ⟨b,S b⟩) q)) →
          ContMDiffBetweenBundleAtlases E E 𝓘(ℂ) fb fb' ω id ∧
            ContMDiffBetweenBundleAtlases E E 𝓘(ℂ) fb' fb ω id := by
  obtain ⟨fb,vb,ha,hol,sm1,sm2,criterion,unique⟩:=paper_surface_spin_holomorphic_atlas E μ hμ
  refine ⟨fb,vb,ha,hol,sm1,sm2,criterion,?_⟩
  intro fb' vb' ha' sectionCriterion
  let _:=fb'
  let _:=vb'
  let _:=ha'
  let K:=fun b:Y=>TangentSpace 𝓘(ℂ) b →L[ℂ] Bundle.Trivial Y ℂ b
  let μf:∀ b,E b → K b:=fun b v=>(μ ⟨b,v⟩).2
  have normalized:(fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μf v.1 v.2⟩:SurfaceCotangentTotal (Y:=Y)))=μ:=by
    funext v
    change (⟨v.1,(μ v).2⟩:SurfaceCotangentTotal (Y:=Y))=μ v
    cases h:μ v with
    | mk b η =>
      have hb:b=v.1:=by simpa only [h] using hμ.1 v
      subst b
      rfl
  have holo:ContMDiff (𝓘(ℂ).prod 𝓘(ℂ))
      (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω μ:=by
    rw [← normalized]
    apply quadratic_map_holomorphic_of_section_criterion complexCovectorCoefficientEquiv E K μf
      (show ∀ b (a:ℂ) (v:E b),μf b (a • v)=a^2 • μf b v from hμ.2.1)
    intro S q hc hs
    have eq:(fun b=>(⟨b,μf b (S b)⟩:SurfaceCotangentTotal (Y:=Y)))=fun b=>μ ⟨b,S b⟩:=
      funext (fun b=>congrFun normalized ⟨b,S b⟩)
    rw [eq]
    exact (sectionCriterion S q hc).mp hs
  exact unique fb' vb' ha' holo

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_definition_8_1_part_3
