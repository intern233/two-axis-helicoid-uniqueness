import TwoAxisHelicoid.PaperNormalizedSpinTransitions

/-! Construction of a holomorphic vector-bundle atlas on the original
total space from a continuous nondegenerate quadratic map into a
holomorphic line bundle. This is the existence step of8.1(3). -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 3000000
variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (eW : W ≃L[ℂ] ℂ)
variable (E K : B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [fbE:FiberBundle ℂ E] [vbE:VectorBundle ℂ ℂ E]
  [∀ b,TopologicalSpace (K b)] [∀ b,AddCommGroup (K b)] [∀ b,Module ℂ (K b)]
  [TopologicalSpace (Bundle.TotalSpace W K)] [FiberBundle W K] [VectorBundle ℂ W K]
  [ContMDiffVectorBundle ω W K 𝓘(ℂ)]
variable (μ : ∀ b,E b → K b)
  (hμ : Continuous (fun v : Bundle.TotalSpace ℂ E =>
    (⟨v.1,μ v.1 v.2⟩ : Bundle.TotalSpace W K)))
  (hhom : ∀ b (a : ℂ) (v : E b),μ b (a • v)=a^2 • μ b v)
  (hsurj : ∀ b,Function.Surjective (μ b))

@[instance_reducible]
def quadraticNormalizedFiberBundle : FiberBundle ℂ E where
  totalSpaceMk_isInducing':=FiberBundle.totalSpaceMk_isInducing ℂ E
  trivializationAtlas':=range (normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj)
  trivializationAt':=normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj
  mem_baseSet_trivializationAt':=normalizedQuadraticTrivialization_mem eW E K μ hμ hhom hsurj
  trivialization_mem_atlas' b:=⟨b,rfl⟩

theorem quadraticNormalizedVectorBundle :
    letI:=quadraticNormalizedFiberBundle (fbE:=fbE) (vbE:=vbE) eW E K μ hμ hhom hsurj
    VectorBundle ℂ ℂ E := by
  have lin:=normalizedQuadraticTrivialization_linear eW E K μ hμ hhom hsurj
  have hol:=normalizedQuadratic_coordChange_holomorphic eW E K μ hμ hhom hsurj
  let _:=quadraticNormalizedFiberBundle (fbE:=fbE) (vbE:=vbE) eW E K μ hμ hhom hsurj
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨i,rfl⟩:=he.out
    exact lin i
  · intro e e' he he'
    obtain ⟨i,rfl⟩:=he.out
    obtain ⟨j,rfl⟩:=he'.out
    exact (hol i j).continuousOn

theorem quadraticNormalizedHolomorphicBundle :
    let fb:=quadraticNormalizedFiberBundle (fbE:=fbE) (vbE:=vbE) eW E K μ hμ hhom hsurj
    let vb:=quadraticNormalizedVectorBundle (fbE:=fbE) (vbE:=vbE) eW E K μ hμ hhom hsurj
    letI:=fb
    letI:=vb
    ContMDiffVectorBundle ω ℂ E 𝓘(ℂ) := by
  have hol:=normalizedQuadratic_coordChange_holomorphic eW E K μ hμ hhom hsurj
  let fb:=quadraticNormalizedFiberBundle (fbE:=fbE) (vbE:=vbE) eW E K μ hμ hhom hsurj
  have vb:=quadraticNormalizedVectorBundle (fbE:=fbE) (vbE:=vbE) eW E K μ hμ hhom hsurj
  let _:=fb
  let _:=vb
  constructor
  intro e e' he he'
  obtain ⟨i,rfl⟩:=he.out
  obtain ⟨j,rfl⟩:=he'.out
  exact hol i j

theorem quadraticNormalizedMap_holomorphic :
    letI:=quadraticNormalizedFiberBundle (fbE:=fbE) (vbE:=vbE) eW E K μ hμ hhom hsurj
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,W)) ω
      (fun v : Bundle.TotalSpace ℂ E => (⟨v.1,μ v.1 v.2⟩ : Bundle.TotalSpace W K)) := by
  let T:=normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj
  have member:=normalizedQuadraticTrivialization_mem eW E K μ hμ hhom hsurj
  have square:=normalizedQuadraticTrivialization_square eW E K μ hμ hhom hsurj
  let fb:=quadraticNormalizedFiberBundle (fbE:=fbE) (vbE:=vbE) eW E K μ hμ hhom hsurj
  have vb:=quadraticNormalizedVectorBundle (fbE:=fbE) (vbE:=vbE) eW E K μ hμ hhom hsurj
  have hol:=quadraticNormalizedHolomorphicBundle (fbE:=fbE) (vbE:=vbE) eW E K μ hμ hhom hsurj
  let _:=fb
  let _:=vb
  let _:=hol
  intro v
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨(Bundle.contMDiff_proj E).contMDiffAt,?_⟩
  have hv:v.1∈(T v.1).baseSet:=member v.1
  have ht:ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω (T v.1) v:=
    ((trivializationAt ℂ E v.1).contMDiffOn (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
      ((T v.1).open_source.mem_nhds ((T v.1).mem_source.mpr hv))
  have h:=eW.symm.contDiff.contMDiff.contMDiffAt.comp v (ht.snd.pow 2)
  apply h.congr_of_eventuallyEq
  filter_upwards [(FiberBundle.continuous_proj ℂ E).continuousAt.eventually
    ((T v.1).open_baseSet.mem_nhds hv)] with w hw
  apply eW.injective
  dsimp only [Function.comp_apply]
  rw [eW.apply_symm_apply]
  exact square v.1 w.1 hw w.2

include eW hμ hhom hsurj in
/-- The topology, actual fibers, complex scalar actions and square map are
all retained. Only the local bundle atlas is newly constructed. -/
theorem quadratic_line_holomorphic_structure_exists :
    ∃ fb : FiberBundle ℂ E,letI:=fb
      ∃ vb : VectorBundle ℂ ℂ E,letI:=vb
        ContMDiffVectorBundle ω ℂ E 𝓘(ℂ) ∧
        ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,W)) ω
          (fun v : Bundle.TotalSpace ℂ E => (⟨v.1,μ v.1 v.2⟩ : Bundle.TotalSpace W K)) :=
  ⟨quadraticNormalizedFiberBundle (fbE:=fbE) (vbE:=vbE) eW E K μ hμ hhom hsurj,
    quadraticNormalizedVectorBundle (fbE:=fbE) (vbE:=vbE) eW E K μ hμ hhom hsurj,
    quadraticNormalizedHolomorphicBundle (fbE:=fbE) (vbE:=vbE) eW E K μ hμ hhom hsurj,
    quadraticNormalizedMap_holomorphic (fbE:=fbE) (vbE:=vbE) eW E K μ hμ hhom hsurj⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_line_holomorphic_structure_exists
