import TwoAxisHelicoid.PaperTransportedHolomorphicAtlas
import TwoAxisHelicoid.PaperTorusSpinLineClassification
import TwoAxisHelicoid.PaperMultiplierHolomorphicSquare

/-! A genuine complex analytic atlas on every actual quadratic spin line
over a marked torus. It is transported from the proved multiplier model;
μ is holomorphic and every continuous local section satisfies the literal
square criterion, including at zeros. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)
variable (E : PeriodTorus L → Type*)
  [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (G : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ E)
variable (hG : ∀ b,∃ g : (analyticMultiplierBundleCore L χ).Fiber b ≃ₗ[ℂ] E b,
  ∀ v : (analyticMultiplierBundleCore L χ).Fiber b,G ⟨b,v⟩=⟨b,g v⟩)

def spinModelFiberEquiv (b : PeriodTorus L) :
    (analyticMultiplierBundleCore L χ).Fiber b ≃ₗ[ℂ] E b := (hG b).choose

theorem spinModelFiberEquiv_total (b : PeriodTorus L)
    (v : (analyticMultiplierBundleCore L χ).Fiber b) :
    G ⟨b,v⟩=⟨b,spinModelFiberEquiv L χ E G hG b v⟩ := (hG b).choose_spec v

def spinModelPullbackSection (S : ∀ b,E b) (b : PeriodTorus L) :
    (analyticMultiplierBundleCore L χ).Fiber b :=
  (spinModelFiberEquiv L χ E G hG b).symm (S b)

theorem spinModelPullbackSection_total (S : ∀ b,E b) (b : PeriodTorus L) :
    G.symm ⟨b,S b⟩=⟨b,spinModelPullbackSection L χ E G hG S b⟩ := by
  apply G.injective
  rw [G.apply_symm_apply,spinModelFiberEquiv_total L χ E G hG]
  simp only [spinModelPullbackSection,LinearEquiv.apply_symm_apply]

omit [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] in
theorem spinModelHomeomorph_holomorphic :
    let _ := (G.chartedSpace : ChartedSpace (ModelProd ℂ ℂ) (Bundle.TotalSpace ℂ E))
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω G :=
  DifferentialGeometry.Manifold.contMDiff_homeomorphChartedSpace _ G

omit [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] in
theorem spinModelHomeomorph_symm_holomorphic :
    let _ := (G.chartedSpace : ChartedSpace (ModelProd ℂ ℂ) (Bundle.TotalSpace ℂ E))
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω G.symm :=
  transportedAtlas_symm_holomorphic (𝓘(ℂ).prod 𝓘(ℂ)) G

theorem spinModel_section_holomorphic_iff (S : ∀ b,E b) (q : PeriodTorus L) :
    let _ := (G.chartedSpace : ChartedSpace (ModelProd ℂ ℂ) (Bundle.TotalSpace ℂ E))
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun b => (⟨b,S b⟩ : Bundle.TotalSpace ℂ E)) q ↔
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
        (fun b => (⟨b,spinModelPullbackSection L χ E G hG S b⟩ :
          (analyticMultiplierBundleCore L χ).TotalSpace)) q := by
  let _ := (G.chartedSpace : ChartedSpace (ModelProd ℂ ℂ) (Bundle.TotalSpace ℂ E))
  dsimp only []
  constructor
  · intro h
    have hc := (spinModelHomeomorph_symm_holomorphic L χ E G).contMDiffAt.comp q h
    simpa only [Function.comp_def,spinModelPullbackSection_total L χ E G hG] using hc
  · intro h
    have hc := (spinModelHomeomorph_holomorphic L χ E G).contMDiffAt.comp q h
    simpa only [Function.comp_def,spinModelFiberEquiv_total L χ E G hG,spinModelPullbackSection,
      LinearEquiv.apply_symm_apply] using hc

variable (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
variable (hμG : ∀ v,μ (G v)=multiplierSpinCotangentMap L χ v)

omit [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] in
include hμG in
theorem spinModel_mu_holomorphic :
    let _ := (G.chartedSpace : ChartedSpace (ModelProd ℂ ℂ) (Bundle.TotalSpace ℂ E))
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω μ := by
  let _ := (G.chartedSpace : ChartedSpace (ModelProd ℂ ℂ) (Bundle.TotalSpace ℂ E))
  dsimp only []
  have he : μ=multiplierSpinCotangentMap L χ ∘ G.symm := by
    funext v
    rw [Function.comp_apply,← hμG,G.apply_symm_apply]
  rw [he]
  exact (multiplierSpinCotangentMap_analytic L χ).comp
    (spinModelHomeomorph_symm_holomorphic L χ E G)

include hG hμG in
theorem spinModel_section_holomorphic_iff_square
    (S : ∀ b,E b) (q : PeriodTorus L)
    (hc : ∀ᶠ b in 𝓝 q,ContinuousAt (fun x => (⟨x,S x⟩ : Bundle.TotalSpace ℂ E)) b) :
    let _ := (G.chartedSpace : ChartedSpace (ModelProd ℂ ℂ) (Bundle.TotalSpace ℂ E))
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun b => (⟨b,S b⟩ : Bundle.TotalSpace ℂ E)) q ↔
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω (fun b => μ ⟨b,S b⟩) q := by
  let _ := (G.chartedSpace : ChartedSpace (ModelProd ℂ ℂ) (Bundle.TotalSpace ℂ E))
  dsimp only []
  have heq := spinModel_section_holomorphic_iff L χ E G hG S q
  dsimp only [] at heq
  rw [heq]
  have hp : ∀ᶠ b in 𝓝 q,ContinuousAt
      (fun x => (⟨x,spinModelPullbackSection L χ E G hG S x⟩ :
        (analyticMultiplierBundleCore L χ).TotalSpace)) b := by
    filter_upwards [hc] with b hb
    have hh := G.symm.continuous.continuousAt.comp hb
    simpa only [Function.comp_def,spinModelPullbackSection_total L χ E G hG] using hh
  rw [multiplier_section_holomorphic_iff_square L χ _ q hp]
  have he : (fun b => multiplierSpinCotangentMap L χ
      ⟨b,spinModelPullbackSection L χ E G hG S b⟩)=(fun b => μ ⟨b,S b⟩) := by
    funext b
    rw [← spinModelPullbackSection_total L χ E G hG,← hμG,G.apply_symm_apply]
  rw [he]


variable [∀ b,TopologicalSpace (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

/-- Existence on the actual given line bundle, under precisely the
continuous consequences of the paper's smooth quadratic spin-map hypotheses.
The resulting atlas is genuine; the full general-surface uniqueness and
compatibility with a preassigned smooth atlas are separate claims. -/
theorem torus_spin_analytic_atlas_exists
    (hμ : Continuous μ) (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
    (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
      (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=
        a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
    (hsurj : Function.Surjective μ) :
    ∃ χ : L.lattice →+ ZMod 2,
      ∃ G : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ E,
        (∀ b,∃ g : (analyticMultiplierBundleCore L χ).Fiber b ≃ₗ[ℂ] E b,
          ∀ v : (analyticMultiplierBundleCore L χ).Fiber b,G ⟨b,v⟩=⟨b,g v⟩) ∧
        (∀ v,μ (G v)=multiplierSpinCotangentMap L χ v) ∧
        let _ := (G.chartedSpace : ChartedSpace (ModelProd ℂ ℂ) (Bundle.TotalSpace ℂ E))
        IsManifold (𝓘(ℂ).prod 𝓘(ℂ)) ω (Bundle.TotalSpace ℂ E) ∧
        ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω μ ∧
        ∀ (S : ∀ b,E b) (q : PeriodTorus L),
          (∀ᶠ b in 𝓝 q,ContinuousAt (fun x => (⟨x,S x⟩ : Bundle.TotalSpace ℂ E)) b) →
          (ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
            (fun b => (⟨b,S b⟩ : Bundle.TotalSpace ℂ E)) q ↔
          ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω (fun b => μ ⟨b,S b⟩) q) := by
  obtain ⟨χ,G,hG,hμG⟩ := torus_spin_line_model_exists L E μ hμ hbase hhom hsurj
  refine ⟨χ,G,hG,hμG,?_,spinModel_mu_holomorphic L χ E G μ hμG,?_⟩
  · exact DifferentialGeometry.Manifold.isManifold_homeomorphChartedSpace G
  · exact fun S q hc => spinModel_section_holomorphic_iff_square L χ E G hG μ hμG S q hc

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinModelHomeomorph_holomorphic
#print axioms TwoAxisHelicoid.Paper.spinModelHomeomorph_symm_holomorphic
#print axioms TwoAxisHelicoid.Paper.spinModel_mu_holomorphic
#print axioms TwoAxisHelicoid.Paper.spinModel_section_holomorphic_iff_square

#print axioms TwoAxisHelicoid.Paper.torus_spin_analytic_atlas_exists
