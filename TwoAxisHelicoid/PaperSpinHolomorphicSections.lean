import TwoAxisHelicoid.PaperSpinAnalyticTransport
import TwoAxisHelicoid.PaperAllMultiplierSections

/-! Actual global holomorphic sections of an arbitrary torus spin line,
for its constructed analytic atlas. The subspace is proved equal to the
usual pointwise sections whose total-space map is holomorphic. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold Classical

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)
variable (E : PeriodTorus L → Type*)
  [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (G : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ E)
variable (hG : ∀ b,∃ g : (analyticMultiplierBundleCore L χ).Fiber b ≃ₗ[ℂ] E b,
  ∀ v : (analyticMultiplierBundleCore L χ).Fiber b,G ⟨b,v⟩=⟨b,g v⟩)

def spinTransportSectionLinearMap : MultiplierAnalyticSection L χ →ₗ[ℂ] (∀ b,E b) where
  toFun S b := spinModelFiberEquiv L χ E G hG b (S b)
  map_add' S T := by funext b; exact map_add (spinModelFiberEquiv L χ E G hG b) _ _
  map_smul' c S := by funext b; exact map_smul (spinModelFiberEquiv L χ E G hG b) _ _

theorem spinTransportSectionLinearMap_injective :
    Function.Injective (spinTransportSectionLinearMap L χ E G hG) := by
  intro S T h
  apply ContMDiffSection.ext
  intro b
  exact (spinModelFiberEquiv L χ E G hG b).injective (congrFun h b)

def spinTransportH0 : Submodule ℂ (∀ b,E b) :=
  LinearMap.range (spinTransportSectionLinearMap L χ E G hG)

/-- This range construction is exactly the genuine analytic-section
predicate in the constructed atlas, so no holomorphy condition is replaced
by a model label. -/
theorem spinTransportH0_mem_iff (S : ∀ b,E b) :
    let _ := (G.chartedSpace : ChartedSpace (ModelProd ℂ ℂ) (Bundle.TotalSpace ℂ E))
    S∈spinTransportH0 L χ E G hG ↔
      ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun b => (⟨b,S b⟩ : Bundle.TotalSpace ℂ E)) := by
  let _ := (G.chartedSpace : ChartedSpace (ModelProd ℂ ℂ) (Bundle.TotalSpace ℂ E))
  dsimp only []
  constructor
  · rintro ⟨s,rfl⟩
    have h := (spinModelHomeomorph_holomorphic L χ E G).comp s.contMDiff
    simpa only [Function.comp_def,spinModelFiberEquiv_total L χ E G hG,
      spinTransportSectionLinearMap,LinearMap.coe_mk,AddHom.coe_mk] using h
  · intro h
    let s : MultiplierAnalyticSection L χ :=
      ⟨spinModelPullbackSection L χ E G hG S,fun q =>
        (spinModel_section_holomorphic_iff L χ E G hG S q).mp (h q)⟩
    refine ⟨s,?_⟩
    funext b
    exact (spinModelFiberEquiv L χ E G hG b).apply_symm_apply (S b)

def spinTransportSectionEquiv :
    MultiplierAnalyticSection L χ ≃ₗ[ℂ] spinTransportH0 L χ E G hG :=
  LinearEquiv.ofInjective (spinTransportSectionLinearMap L χ E G hG)
    (spinTransportSectionLinearMap_injective L χ E G hG)

theorem spinTransportH0_finrank :
    Module.finrank ℂ (spinTransportH0 L χ E G hG)=if χ=0 then 1 else 0 := by
  rw [← (spinTransportSectionEquiv L χ E G hG).finrank_eq,analyticMultiplierSections_finrank]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTransportH0_mem_iff
#print axioms TwoAxisHelicoid.Paper.spinTransportSectionEquiv
#print axioms TwoAxisHelicoid.Paper.spinTransportH0_finrank
