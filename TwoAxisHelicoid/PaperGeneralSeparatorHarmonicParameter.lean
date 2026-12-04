import TwoAxisHelicoid.ImmersedMinimalParametrization
import TwoAxisHelicoid.PaperHalfspaceGlobalParameter

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Manifold Complex Metric Topology
open scoped Manifold ContDiff Topology

/-- Lift the actual immersed surface along a plane cover and uniformize
its real metric. Orientation of the base is unnecessary. -/
theorem harmonic_parameter_on_plane_cover_of_minimal_immersion
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (Y : M → Fin 3 → ℝ) (sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (im : ∀ p, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) Y p))
    (minimal : ∀ p, coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    (F : ℂ → M) (loc : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,e.source=univ ∧ (e.target=univ ∨ e.target=ball (0:ℂ) 1) ∧
      e∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ ℂ ∧ HarmonicImmersionChart (Y ∘ F) e := by
  have sc := sm.comp loc.contMDiff
  have ic (z:ℂ) : Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) (Y ∘ F) z) := by
    rw [mfderiv_comp z ((sm (F z)).mdifferentiableAt (by simp)) (loc.contMDiff.mdifferentiableAt (by simp))]
    exact (im (F z)).comp (loc.mfderivToContinuousLinearEquiv (by simp) z).injective
  have hr := smooth_surface_regular_manifold_chart sm im
  have hzero (z:ℂ) : coordinateMeanCurvature ((Y ∘ F) ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)=0 := by
    change coordinateMeanCurvature (Y ∘ F) z=0
    exact continuous_minimal_surface_parameter hr minimal loc.contMDiff.continuous.continuousAt ((sc z).contDiffAt)
  have pos : PositiveSurfaceAtlas ℂ := by
    intro z w _
    change 0<planeRealJacobian (fderiv ℝ id z)
    simp [planeRealJacobian]
  exact full_harmonic_parameter_of_minimal_topological_plane sc ic pos hzero ⟨Homeomorph.refl _⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.harmonic_parameter_on_plane_cover_of_minimal_immersion
