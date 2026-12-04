import TwoAxisHelicoid.PaperLocalToGlobalNullSpin
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
namespace TwoAxisHelicoid.Paper.SmoothPlanarSpin
open Set Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

scoped instance realAtlas : IsManifold 𝓘(ℝ,ℂ) ω Y := by
  apply isManifold_of_contDiffOn
  intro a b ha hb
  have hh := (contDiffGroupoid ω 𝓘(ℂ)).compatible ha hb
  have hc : ContDiffOn ℂ ω (a.symm.trans b) (a.symm.trans b).source := by
    simpa [contDiffPregroupoid] using hh.1
  simpa using hc.restrict_scalars ℝ

theorem surface_tangent_real_complex_change {p y : Y} (hy : y ∈ (chartAt ℂ p).source) (z : ℂ) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ) : Y → Type) p (⟨y,z⟩ : TangentBundle 𝓘(ℝ,ℂ) Y)).2 =
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ) : Y → Type) p (⟨y,z⟩ : TangentBundle 𝓘(ℂ) Y)).2 := by
  let g : ℂ → ℂ := (chartAt ℂ p) ∘ (chartAt ℂ y).symm
  have h : DifferentiableAt ℂ g (chartAt ℂ y y) := (chart_transition_holomorphic_at hy).differentiableAt (by simp)
  have eq := (h.hasFDerivAt.restrictScalars ℝ).fderiv
  change (tangentBundleCore 𝓘(ℝ,ℂ) Y).coordChange (achart ℂ y) (achart ℂ p) y z =
    (tangentBundleCore 𝓘(ℂ) Y).coordChange (achart ℂ y) (achart ℂ p) y z
  simp only [tangentBundleCore,achart_def,OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,range_id,fderivWithin_univ]
  exact congrArg (fun f : ℂ →L[ℝ] ℂ => f z) eq

/-- The actual underlying real tangent bundle of a Riemann surface, with its
real derivative atlas, is canonically homeomorphic to the total complex
tangent bundle. Holomorphic transitions give identical coordinate changes. -/
def surfaceRealTangentHomeomorph : TangentBundle 𝓘(ℂ) Y ≃ₜ TangentBundle 𝓘(ℝ,ℂ) Y where
  toFun w := ⟨w.1,w.2⟩
  invFun w := ⟨w.1,w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro w
    have cv := (FiberBundle.continuousAt_totalSpace ℂ (id : TangentBundle 𝓘(ℂ) Y → _)).mp (continuousAt_id (x:=w))
    apply (FiberBundle.continuousAt_totalSpace ℂ (fun v : TangentBundle 𝓘(ℂ) Y => (⟨v.1,v.2⟩ : TangentBundle 𝓘(ℝ,ℂ) Y))).mpr
    refine ⟨cv.1,cv.2.congr_of_eventuallyEq ?_⟩
    filter_upwards [cv.1 ((chartAt ℂ w.1).open_source.mem_nhds (mem_chart_source ℂ w.1))] with v hv
    exact surface_tangent_real_complex_change hv v.2
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro w
    have cv := (FiberBundle.continuousAt_totalSpace ℂ (id : TangentBundle 𝓘(ℝ,ℂ) Y → _)).mp (continuousAt_id (x:=w))
    apply (FiberBundle.continuousAt_totalSpace ℂ (fun v : TangentBundle 𝓘(ℝ,ℂ) Y => (⟨v.1,v.2⟩ : TangentBundle 𝓘(ℂ) Y))).mpr
    refine ⟨cv.1,cv.2.congr_of_eventuallyEq ?_⟩
    filter_upwards [cv.1 ((chartAt ℂ w.1).open_source.mem_nhds (mem_chart_source ℂ w.1))] with v hv
    exact (surface_tangent_real_complex_change hv v.2).symm

end TwoAxisHelicoid.Paper.SmoothPlanarSpin
#print axioms TwoAxisHelicoid.Paper.SmoothPlanarSpin.surfaceRealTangentHomeomorph
