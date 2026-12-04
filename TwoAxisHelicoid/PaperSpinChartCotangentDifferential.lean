import TwoAxisHelicoid.PaperSpinDivisorNeighborhoods
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

set_option linter.unusedSectionVars false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The intrinsic one-form h df, valued in the original holomorphic
cotangent bundle. -/
def spinWeightedDifferential (h f : Y→ℂ) (x : Y) : SurfaceCanonicalFiber x :=
  h x • mfderiv 𝓘(ℂ) 𝓘(ℂ) f x

theorem spinDifferential_holomorphic {f : Y→ℂ} {x : Y} (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun y=>(⟨y,mfderiv 𝓘(ℂ) 𝓘(ℂ) f y⟩ : SurfaceCotangentTotal (Y:=Y))) x := by
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id,?_⟩
  have d := hf.mfderiv_const (m:=ω) (by simp)
  apply d.congr_of_eventuallyEq
  filter_upwards with y
  apply complex_covector_eq_of_unit
  simp only [inTangentCoordinates,ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply,
    TangentBundle.continuousLinearMapAt_model_space]
  change (Bundle.Trivial.trivialization Y ℂ).continuousLinearMapAt ℂ y _ = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  rfl

theorem spinWeightedDifferential_holomorphic {h f : Y→ℂ} {x : Y}
    (hh : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω h x) (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun y=>(⟨y,spinWeightedDifferential h f y⟩ : SurfaceCotangentTotal (Y:=Y))) x :=
  hh.smul_section (spinDifferential_holomorphic hf)

theorem spinCoordinateDifferential_unit {c : OpenPartialHomeomorph Y ℂ}
    (hat : c∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y) {x : Y} (hx : x∈c.source)
    {h : Y→ℂ} (nz : h x≠0) :
    (show ℂ →L[ℂ] ℂ from spinWeightedDifferential h c x) 1≠0 := by
  have hc : c.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨fun z hz=>(contMDiffAt_of_mem_maximalAtlas hat hz).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt,
     fun z hz=>(contMDiffAt_symm_of_mem_maximalAtlas hat hz).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt⟩
  have inj := (hc.mfderiv_bijective hx).injective
  change h x*(show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) c x) 1≠0
  apply mul_ne_zero nz
  intro zero
  have den : (1:ℂ)=(0:ℂ) := @inj (show TangentSpace 𝓘(ℂ) x from (1:ℂ)) 0 (zero.trans (map_zero _).symm)
  exact one_ne_zero den

/-- Change of coordinates for the actual manifold differential of f. -/
theorem spinWeightedDifferential_read {c : OpenPartialHomeomorph Y ℂ}
    (hat : c∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y) {x : Y} (hx : x∈c.source)
    (h f : Y→ℂ) {F : ℂ→ℂ} (hF : DifferentiableAt ℂ F (c x)) (agree : f=ᶠ[𝓝 x] F ∘ c) :
    spinWeightedDifferential h f x=(h x*deriv F (c x)) • (mfderiv 𝓘(ℂ) 𝓘(ℂ) c x) := by
  have dc := (contMDiffAt_of_mem_maximalAtlas hat hx).mdifferentiableAt (by simp)
  rw [spinWeightedDifferential,agree.mfderiv_eq,mfderiv_comp _ hF.mdifferentiableAt dc,mfderiv_eq_fderiv]
  apply complex_covector_eq_of_unit
  let u := (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) c x) 1
  change h x*(fderiv ℂ F (c x) u)=(h x*deriv F (c x))*u
  rw [hF.hasDerivAt.hasFDerivAt.fderiv]
  simp [mul_comm,mul_assoc]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDifferential_holomorphic
#print axioms TwoAxisHelicoid.Paper.spinWeightedDifferential_holomorphic
#print axioms TwoAxisHelicoid.Paper.spinCoordinateDifferential_unit
#print axioms TwoAxisHelicoid.Paper.spinWeightedDifferential_read
