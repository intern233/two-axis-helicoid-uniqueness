import TwoAxisHelicoid.PaperBiholomorphicSpinPullback
import TwoAxisHelicoid.PaperSurfaceSpinHolomorphicSquare
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Regularity of the literal pullback of a cotangent-valued spin square. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle
open scoped Topology ContDiff Manifold Bundle
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]
  (φ : Y ≃ₘ^ω⟮𝓘(ℂ),𝓘(ℂ)⟯ Z)
variable (E : Z → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]

theorem biholomorphicSpinPullback_total_holomorphic :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun v : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E) =>
        (⟨φ v.1,v.2⟩ : Bundle.TotalSpace ℂ E)) := by
  intro v
  have hc := (Bundle.contMDiffAt_totalSpace.mp
    (contMDiffAt_id : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (id : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E) → _) v)).2
  refine Bundle.contMDiffAt_totalSpace.mpr ⟨?_,?_⟩
  · exact φ.contMDiff.contMDiffAt.comp v (Bundle.contMDiffAt_proj _)
  · exact hc

theorem tangent_trivialization_unit_section_holomorphic (y : Y) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun x : Y => (⟨x,(trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y).symmL ℂ x 1⟩ :
        TangentBundle 𝓘(ℂ) Y)) y := by
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y
  have hy : y ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  apply (e.contMDiffAt_section_iff hy).mpr
  have hconst : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun _ : Y => (1:ℂ)) y := contMDiffAt_const
  apply hconst.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hy] with x hx
  change (e ⟨x,e.symmL ℂ x 1⟩).2=(1:ℂ)
  rw [e.symmL_apply hx]
  exact congrArg Prod.snd (e.apply_mk_symm hx 1)

variable (μ : ∀ z,E z → SurfaceCanonicalFiber z)
  (hμ : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
    (fun v : Bundle.TotalSpace ℂ E => (⟨v.1,μ v.1 v.2⟩ : SurfaceCotangentTotal (Y:=Z))))

include hμ in
theorem biholomorphicSpinPullbackSquare_holomorphic :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun v : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E) =>
        (⟨v.1,biholomorphicSpinPullbackSquare φ E μ v.1 v.2⟩ : SurfaceCotangentTotal (Y:=Y))) := by
  intro v
  let P := Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E)
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) v.1
  have hπ : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω (fun p : P => p.1) v :=
    Bundle.contMDiffAt_proj _
  have hV := (tangent_trivialization_unit_section_holomorphic (Y:=Y) v.1).comp v hπ
  have hD := (φ.contMDiff.contMDiff_tangentMap (by simp : ω+1≤ω)).contMDiffAt.comp v hV
  have hM := (hμ.comp (biholomorphicSpinPullback_total_holomorphic φ E)).contMDiffAt (x:=v)
  have hD' : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun p : P => (⟨φ p.1,mfderiv 𝓘(ℂ) 𝓘(ℂ) φ p.1 (e.symmL ℂ p.1 1)⟩ :
        TangentBundle 𝓘(ℂ) Z)) v := hD
  have hM' : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun p : P => (⟨φ p.1,μ (φ p.1) p.2⟩ : SurfaceCotangentTotal (Y:=Z))) v := hM
  have hvalue := ContMDiffAt.clm_bundle_apply (F₁:=ℂ) (F₂:=ℂ)
    (E₁:=TangentSpace (M:=Z) 𝓘(ℂ)) (E₂:=Bundle.Trivial Z ℂ)
    (b:=fun p : P => φ p.1) hM' hD'
  have hscalar := (Bundle.contMDiffAt_totalSpace.mp hvalue).2
  change ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω
    (fun p : P => μ (φ p.1) p.2 (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ p.1 (e.symmL ℂ p.1 1))) v at hscalar
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨hπ,?_⟩
  have hC := complexCovectorCoefficientEquiv.symm.contDiff.contMDiff.contMDiffAt.comp v hscalar
  apply hC.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro p
  apply complexCovectorCoefficientEquiv.injective
  simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  change (ContinuousLinearMap.inCoordinates ℂ (TangentSpace (M:=Y) 𝓘(ℂ))
    ℂ (Bundle.Trivial Y ℂ) v.1 p.1 v.1 p.1
    (biholomorphicSpinPullbackSquare φ E μ p.1 p.2)) 1 = _
  simp only [ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply]
  change (Bundle.Trivial.trivialization Y ℂ).continuousLinearMapAt ℂ p.1
    (μ (φ p.1) p.2 (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ p.1 (e.symmL ℂ p.1 1))) = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.biholomorphicSpinPullback_total_holomorphic
#print axioms TwoAxisHelicoid.Paper.biholomorphicSpinPullbackSquare_holomorphic
