import TwoAxisHelicoid.EmbeddedMinimalParametrization
import TwoAxisHelicoid.InjectiveLocalPartialChart
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.InverseFunction
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology Function Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- A smooth regular parametrization into an embedded surface is an
actual local diffeomorphism for the supplied surface atlas. Its inverse
is obtained from the ordinary inverse function theorem in the atlas. -/
theorem embedded_surface_parameter_local_diffeomorph
    {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {φ : ℂ → M} {U : Set ℂ} (openU : IsOpen U)
    (smooth : ∀ z∈U,ContDiffAt ℝ ∞ (Y ∘ φ) z)
    (immersed : ∀ z∈U,Injective (fderiv ℝ (Y ∘ φ) z)) :
    IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ φ U := by
  have continuous : ContinuousOn φ U := fun z hz =>
    (embedded.isInducing.continuousAt_iff.mpr (smooth z hz).continuousAt).continuousWithinAt
  rintro ⟨u,hu⟩
  let e := chartAt ℂ (φ u)
  let c := (Diffeomorph.refl 𝓘(ℝ,ℂ) ℂ ∞).toPartialDiffeomorph
  let d := DifferentialGeometry.PartialDiffeomorph.extChartAt 𝓘(ℝ,ℂ) ∞ (φ u)
  let V := U ∩ φ ⁻¹' e.source
  have openV : IsOpen V := continuous.isOpen_inter_preimage openU e.open_source
  have point : u∈V := ⟨hu,mem_chart_source ℂ (φ u)⟩
  have data (z : ℂ) (hz : z∈V) : ContDiffAt ℝ ∞ (e ∘ φ) z ∧
      (fderiv ℝ (e ∘ φ) z).IsInvertible := by
    have hs := embedded_surface_parameter_chart_smooth embedded (regular (φ u)) hz.2 (smooth z hz.1)
    obtain ⟨D,derivative,chain⟩ := embedded_surface_parameter_chart_derivative
      embedded (regular (φ u)) hz.2 ((smooth z hz.1).differentiableAt (by simp)).hasFDerivAt
    have inj : Injective D := by
      intro v w equal
      apply immersed z hz.1
      rw [← chain]
      exact congrArg (fderiv ℝ (Y ∘ e.symm) (e (φ z))) equal
    let A : ℂ ≃L[ℝ] ℂ := (D.toLinearMap.linearEquivOfInjective inj rfl).toContinuousLinearEquiv
    exact ⟨hs,derivative.fderiv ▸ ⟨A,rfl⟩⟩
  apply DifferentialGeometry.Coordinates.isLocalDiffeomorphAt_of_coordinates
    c d openV (by trivial) point
  · intro z hz
    change φ z∈(extChartAt 𝓘(ℝ,ℂ) (φ u)).source
    rw [extChartAt_source]
    exact hz.2
  · exact fun z hz => (data z hz).1.contDiffWithinAt
  · exact fun z hz => (data z hz).2

/-- Injectivity of the parameter gives one partial chart on the whole
specified open domain, rather than just unrelated local inverse germs. -/
theorem embedded_surface_parameter_partial_chart
    {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {φ : ℂ → M} (U : TopologicalSpace.Opens ℂ)
    (smooth : ∀ z∈U,ContDiffAt ℝ ∞ (Y ∘ φ) z)
    (immersed : ∀ z∈U,Injective (fderiv ℝ (Y ∘ φ) z))
    (injective : InjOn φ U) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞,
      (Φ : ℂ → M)=φ ∧ Φ.source=U := by
  let localDiffeo := embedded_surface_parameter_local_diffeomorph embedded regular U.isOpen smooth immersed
  exact ⟨injectiveLocalPartialChart U localDiffeo injective,rfl,rfl⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.embedded_surface_parameter_local_diffeomorph
#print axioms TwoAxisHelicoid.embedded_surface_parameter_partial_chart
