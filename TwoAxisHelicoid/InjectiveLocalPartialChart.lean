import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.LocalDiffeomorph.Open
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Function Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- An injective local diffeomorphism on an open planar domain gives a
single genuine partial chart with exactly that domain and the original
map. The inverse's smoothness is proved from its local inverse germs. -/
def injectiveLocalPartialChart {F : ℂ → M} (U : TopologicalSpace.Opens ℂ)
    (localDiffeo : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F U)
    (injective : InjOn F U) : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞ := by
  let e : OpenPartialHomeomorph ℂ M := OpenPartialHomeomorph.ofContinuousOpenRestrict
    injective.toPartialEquiv localDiffeo.contMDiffOn.continuousOn
    (isLocalDiffeomorph_restrict_open U localDiffeo).isOpenMap U.isOpen
  refine {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := localDiffeo.contMDiffOn
    contMDiffOn_invFun := ?_ }
  intro y hy
  have hx : e.symm y∈U := e.map_target hy
  obtain ⟨Φ,hxΦ,same⟩ := localDiffeo ⟨e.symm y,hx⟩
  have hyΦ : y∈Φ.target := by
    have endpoint : Φ (e.symm y)=y := (same hxΦ).symm.trans (e.right_inv hy)
    exact endpoint ▸ Φ.map_source hxΦ
  have inverseGerm : (e.symm : M → ℂ)=ᶠ[𝓝 y] Φ.symm := by
    filter_upwards [e.open_target.mem_nhds hy,
      (e.symm.continuousAt hy).preimage_mem_nhds (Φ.open_source.mem_nhds hxΦ)] with z hz hzΦ
    calc
      e.symm z=Φ.symm (Φ (e.symm z)) := (Φ.left_inv hzΦ).symm
      _ = Φ.symm z := congrArg Φ.symm ((same hzΦ).symm.trans (e.right_inv hz))
  exact ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hyΦ)).congr_of_eventuallyEq
    inverseGerm).contMDiffWithinAt

theorem injectiveLocalPartialChart_source {F : ℂ → M} (U : TopologicalSpace.Opens ℂ)
    (localDiffeo : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F U)
    (injective : InjOn F U) : (injectiveLocalPartialChart U localDiffeo injective).source=U := rfl

theorem injectiveLocalPartialChart_coe {F : ℂ → M} (U : TopologicalSpace.Opens ℂ)
    (localDiffeo : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F U)
    (injective : InjOn F U) : (injectiveLocalPartialChart U localDiffeo injective : ℂ → M)=F := rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.injectiveLocalPartialChart
