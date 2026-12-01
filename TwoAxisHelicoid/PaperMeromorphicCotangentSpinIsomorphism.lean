import TwoAxisHelicoid.PaperMeromorphicBundleIsomorphism
import TwoAxisHelicoid.PaperSurfaceSpinDefinitions

/-! Lemma8.3(4), first sentence, on ANY connected Riemann surface.
Actual meromorphic sections are encoded by their normalized germs (zero
value at a pole), in all genuine holomorphic coordinate/frame charts.
The output is a smooth actual line-bundle isomorphism preserving μ;
indeed it is holomorphic in both ORIGINAL holomorphic bundle atlases. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] [PreconnectedSpace Y] [T2Space Y]
variable (E F : Y → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
  [ContMDiffVectorBundle ω ℂ F 𝓘(ℂ)]
variable (μ : ∀ b,E b → SurfaceCanonicalFiber b) (ν : ∀ b,F b → SurfaceCanonicalFiber b)
  (hμ : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
    (fun v : Bundle.TotalSpace ℂ E => (⟨v.1,μ v.1 v.2⟩ : SurfaceCotangentTotal (Y:=Y))))
  (hν : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
    (fun v : Bundle.TotalSpace ℂ F => (⟨v.1,ν v.1 v.2⟩ : SurfaceCotangentTotal (Y:=Y))))
  (hμhom : ∀ b (a : ℂ) (v : E b),μ b (a • v)=a^2 • μ b v)
  (hνhom : ∀ b (a : ℂ) (v : F b),ν b (a • v)=a^2 • ν b v)
  (hμsurj : ∀ b,Function.Surjective (μ b))
  (hνsurj : ∀ b,Function.Surjective (ν b))

include hμ hν hμhom hνhom hμsurj hνsurj in
theorem meromorphic_cotangent_spin_isomorphism
    (S : ∀ b,E b) (T : ∀ b,F b)
    (hS : MeromorphicNFBundleSection E S) (hT : MeromorphicNFBundleSection F T)
    (hne : S≠0) (hsquare : ∀ b,μ b (S b)=ν b (T b)) :
    ∃ G : Bundle.TotalSpace ℂ E ≃ₜ Bundle.TotalSpace ℂ F,
      (∀ b,∃ g : E b ≃ₗ[ℂ] F b,∀ v,G ⟨b,v⟩=⟨b,g v⟩) ∧
      (∀ v : Bundle.TotalSpace ℂ E,
        (⟨(G v).1,ν (G v).1 (G v).2⟩ : SurfaceCotangentTotal (Y:=Y))=⟨v.1,μ v.1 v.2⟩) ∧
      ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω G ∧
      ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω G.symm ∧
      ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ G ∧
      ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ G.symm := by
  obtain ⟨G,hG,hμG,hg,hi⟩ := meromorphicBundle_same_square_holomorphic_isomorphism
    complexCovectorCoefficientEquiv E (fun b : Y => TangentSpace 𝓘(ℂ) b →L[ℂ] Bundle.Trivial Y ℂ b)
    μ hμ hμhom hμsurj F ν hν hνhom hνsurj S T hS hT hne hsquare
  refine ⟨G,hG,hμG,hg,hi,?_,?_⟩
  · intro q
    obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp (hg q)
    exact contMDiffAt_iff.mpr ⟨hc,(hd.restrict_scalars ℝ).of_le le_top⟩
  · intro q
    obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp (hi q)
    exact contMDiffAt_iff.mpr ⟨hc,(hd.restrict_scalars ℝ).of_le le_top⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.meromorphic_cotangent_spin_isomorphism
