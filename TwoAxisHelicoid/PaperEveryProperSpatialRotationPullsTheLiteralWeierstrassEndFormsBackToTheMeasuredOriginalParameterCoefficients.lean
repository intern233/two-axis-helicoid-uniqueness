import TwoAxisHelicoid.PaperRotationOmega
import TwoAxisHelicoid.PaperGeneralWeierstrassSetup
import TwoAxisHelicoid.PaperBiholomorphicImmersionCharts

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Function Topology Metric
open scoped Topology Manifold ContDiff

/-- On the given parameter domain this is the pullback of the height
form defined by the ambient rotated unit normal and Hodge operator. -/
def rotatedMaterialHeightCoefficient {M : Set E3} (N : E3 → E3)
    (R : E3 ≃ₗᵢ[ℝ] E3) (c : OpenPartialHomeomorph M ℂ) (z : ℂ) : ℂ :=
  paperHeightDifferentialAmbient (R (N (c.symm z)))
    (fderiv ℝ (fun w => R (c.symm w:E3)) z 1)

/-- Both forms in the rotated chart agree pointwise on its target with
the coefficients computed from the actual rotated immersion. -/
theorem a_proper_rotation_identifies_the_literal_pulled_back_chart_forms_with_both_measured_coefficients
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M}
    (hS : IsComplexStructureOf M N S) (R : E3 ≃ₗᵢ[ℝ] E3) (det : paperRotationDeterminant R = 1) :
    letI := S
    ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M, ∀ z ∈ c.target,
      let Y := fun w => WithLp.ofLp (R (c.symm w:E3))
      rotatedMaterialHeightCoefficient N R c z = immersionComplexCoefficient Y z 2 ∧
        paperChartRotatedOmega N R c z = immersionGaussLogDerivative Y z := by
  let _ := S
  let _ := hS.1
  obtain ⟨T,hT,hj,hi⟩ := isComplexStructureOf_rotation hS R det
  let _ := T
  let _ := hT.1
  let j := paperRotationImageHomeomorph R M
  let N' := fun q => R (N (R.symm q))
  have cN : ContinuousOn N' (R '' M) := by
    apply R.continuous.comp_continuousOn
    apply normal.continuous.comp R.symm.continuous.continuousOn
    rintro _ ⟨x,hx,rfl⟩
    simpa using hx
  have uN : ∀ x ∈ R '' M, ‖N' x‖ = 1 := by
    rintro _ ⟨x,hx,rfl⟩
    simpa [N'] using normal.unit x hx
  intro c cm z hz
  let d := j.symm.toOpenPartialHomeomorph.trans c
  have target : d.target = c.target := homeomorph_chart_target j.symm c
  have dm : d ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω (R '' M) := by
    apply d.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas cm).comp hi.contMDiffOn (fun _ hp => hp.2)
    · have h := hj.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas cm)
      rwa [target]
  have h := paper_chart_coefficients_actual (paper_surface_isometry raw R.toIsometryEquiv)
    hT cN uN d dm z (target.symm ▸ hz)
  have normval (w : ℂ) : N' (d.symm w) = R (N (c.symm w)) := by
    change R (N (R.symm (R (c.symm w:E3)))) = _
    rw [R.symm_apply_apply]
  have g : paperChartGauss N' d = paperChartRotatedGauss N R c := by
    funext w
    exact congrArg stereoGauss (normval w)
  constructor
  · calc
      _ = paperChartHeight N' d z := by
        unfold paperChartHeight rotatedMaterialHeightCoefficient
        rw [normval]
        rfl
      _ = _ := h.1.self_of_nhds
  · calc
      _ = paperChartOmega N' d z := by unfold paperChartOmega paperChartRotatedOmega; rw [g]
      _ = _ := h.2.2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_proper_rotation_identifies_the_literal_pulled_back_chart_forms_with_both_measured_coefficients
