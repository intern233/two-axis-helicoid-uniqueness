import TwoAxisHelicoid.RegularMinimalCatenoidMaximum

namespace TwoAxisHelicoid
open Complex Set Filter Topology InnerProductSpace
open scoped Topology ContDiff Laplacian

/-- A critical catenoid contact in arbitrary regular minimal
parameters has an actual conformal harmonic chart in which the same
geometric scalar remains critical. -/
theorem regular_catenoid_critical_conformal_coordinates
    {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (smooth : ContDiffAt ℝ 2 X z) (regular : Function.Injective (fderiv ℝ X z))
    (minimal : ∀ᶠ w in 𝓝 z, coordinateMeanCurvature X w=0)
    (inside : X z∈CatenoidThinCone)
    (critical : fderiv ℝ (catenoidLeafScale ∘ X) z=0) :
    ∃ k : OpenPartialHomeomorph ℂ ℂ, z∈k.source ∧
      (∀ᶠ w in 𝓝 (k z),
        (∀ j, HarmonicAt (fun u => (X ∘ k.symm) u j) w) ∧
          ConformalCoordinateDerivatives (X ∘ k.symm) w) ∧
      Function.Injective (fderiv ℝ (X ∘ k.symm) (k z)) ∧
      fderiv ℝ (catenoidLeafScale ∘ (X ∘ k.symm)) (k z)=0 := by
  obtain ⟨k,source,_,inverseSmooth,metric,harmonic,_⟩ :=
    regular_minimal_chart_actual_complex_data smooth regular minimal
  have data : ∀ᶠ w in 𝓝 (k z),
      ((∀ j, HarmonicAt (fun u => (X ∘ k.symm) u j) w) ∧
        ConformalCoordinateDerivatives (X ∘ k.symm) w) ∧
      Function.Injective (fderiv ℝ (X ∘ k.symm) w) := by
    filter_upwards [harmonic.eventually,metric] with w hw hm
    obtain ⟨a,positive,factor⟩ := hm
    obtain ⟨equal,orthogonal,injective⟩ := conformal_immersion_of_metric_factor _ positive factor
    exact ⟨⟨fun j => hw.comp_CLM (ContinuousLinearMap.proj j),
      (conformalCoordinateDerivatives_iff_dot (hw.1.differentiableAt (by norm_num))).mpr
        ⟨equal,orthogonal⟩⟩,injective⟩
  refine ⟨k,source,data.mono (fun _ h => h.1),data.self_of_nhds.2,?_⟩
  have derivative : HasFDerivAt (catenoidLeafScale ∘ X) (0 : ℂ →L[ℝ] ℝ) (k.symm (k z)) := by
    rw [k.left_inv source]
    have differentiable : DifferentiableAt ℝ (catenoidLeafScale ∘ X) z :=
      (catenoidLeafScale_analytic inside).differentiableAt.comp z
      (smooth.differentiableAt (by norm_num))
    simpa only [critical] using differentiable.hasFDerivAt
  have composed := derivative.comp (k z)
    (inverseSmooth.differentiableAt (by norm_num)).hasFDerivAt
  simpa only [ContinuousLinearMap.zero_comp,Function.comp_assoc] using composed.fderiv

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.regular_catenoid_critical_conformal_coordinates
