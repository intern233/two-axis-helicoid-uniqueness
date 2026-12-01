import TwoAxisHelicoid.PaperBiholomorphicSpinPullbackRegularity
import TwoAxisHelicoid.ComplexVectorBundleRealGeneral

/-! The cotangent pullback along ANY holomorphic map is a genuine
holomorphic total-space map. Invertibility of the base map is unnecessary;
this includes the actual inclusion of an open subsurface. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle
open scoped Topology ContDiff Manifold Bundle
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]
  (φ : ContMDiffMap 𝓘(ℂ) 𝓘(ℂ) Y Z ω)

 theorem holomorphicMap_pullback_total_projection (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : Z → Type*) [∀ z,TopologicalSpace (E z)] [∀ z,AddCommGroup (E z)]
    [∀ z,Module ℂ (E z)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E] [ContMDiffVectorBundle ω F E 𝓘(ℂ)] :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ,F)) (𝓘(ℂ).prod 𝓘(ℂ,F)) ω
      (fun v : Bundle.TotalSpace F (φ *ᵖ E) =>
        (⟨φ v.1,v.2⟩ : Bundle.TotalSpace F E)) := by
  intro v
  have hc := (Bundle.contMDiffAt_totalSpace.mp
    (contMDiffAt_id : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ,F)) (𝓘(ℂ).prod 𝓘(ℂ,F)) ω
      (id : Bundle.TotalSpace F (φ *ᵖ E) → _) v)).2
  refine Bundle.contMDiffAt_totalSpace.mpr ⟨?_,?_⟩
  · exact φ.contMDiff.contMDiffAt.comp v (Bundle.contMDiffAt_proj _)
  · exact hc

abbrev HolomorphicMapPulledBackCotangent := Bundle.TotalSpace (ℂ →L[ℂ] ℂ)
  (φ *ᵖ (fun z:Z=>SurfaceCanonicalFiber z))

def holomorphicMapCotangentPullback (v:HolomorphicMapPulledBackCotangent φ) :
    SurfaceCotangentTotal (Y:=Y) :=
  ⟨v.1,v.2.comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ v.1)⟩

theorem holomorphicMapCotangentPullback_holomorphic :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ))
      (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω (holomorphicMapCotangentPullback φ) := by
  intro v
  let P:=HolomorphicMapPulledBackCotangent φ
  let e:=trivializationAt ℂ (TangentSpace 𝓘(ℂ)) v.1
  have hπ:ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) 𝓘(ℂ) ω
      (fun p:P=>p.1) v:=Bundle.contMDiffAt_proj _
  have hV:=(tangent_trivialization_unit_section_holomorphic (Y:=Y) v.1).comp v hπ
  have hD:=(φ.contMDiff.contMDiff_tangentMap (by simp : ω+1≤ω)).contMDiffAt.comp v hV
  have hM:=(holomorphicMap_pullback_total_projection φ (ℂ →L[ℂ] ℂ)
    (fun z:Z=>SurfaceCanonicalFiber z)).contMDiffAt (x:=v)
  have hD':ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun p:P=>(⟨φ p.1,mfderiv 𝓘(ℂ) 𝓘(ℂ) φ p.1 (e.symmL ℂ p.1 1)⟩:
        TangentBundle 𝓘(ℂ) Z)) v:=hD
  have hM':ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ))
      (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun p:P=>(⟨φ p.1,p.2⟩:SurfaceCotangentTotal (Y:=Z))) v:=hM
  have hv:=ContMDiffAt.clm_bundle_apply (F₁:=ℂ) (F₂:=ℂ)
    (E₁:=TangentSpace (M:=Z) 𝓘(ℂ)) (E₂:=Bundle.Trivial Z ℂ)
    (b:=fun p:P=>φ p.1) hM' hD'
  have scalar:=(Bundle.contMDiffAt_totalSpace.mp hv).2
  change ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) 𝓘(ℂ) ω
    (fun p:P=>(show ℂ →L[ℂ] ℂ from p.2) (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ p.1 (e.symmL ℂ p.1 1))) v at scalar
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨hπ,?_⟩
  have hC:=complexCovectorCoefficientEquiv.symm.contDiff.contMDiff.contMDiffAt.comp v scalar
  apply hC.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro p
  apply complexCovectorCoefficientEquiv.injective
  simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  change (ContinuousLinearMap.inCoordinates ℂ (TangentSpace (M:=Y) 𝓘(ℂ))
    ℂ (Bundle.Trivial Y ℂ) v.1 p.1 v.1 p.1
    (p.2.comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ p.1))) 1=_
  simp only [ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply]
  change (Bundle.Trivial.trivialization Y ℂ).continuousLinearMapAt ℂ p.1
    ((show ℂ →L[ℂ] ℂ from p.2) (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ p.1 (e.symmL ℂ p.1 1)))=_
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.holomorphicMap_pullback_total_projection
#print axioms TwoAxisHelicoid.Paper.holomorphicMapCotangentPullback_holomorphic
