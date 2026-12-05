import TwoAxisHelicoid.PaperTrueHarmonicParametersForArea
import TwoAxisHelicoid.RawRoundAnnularCollar
import TwoAxisHelicoid.PaperRawNormalWithHarmonicAreaCharts
import TwoAxisHelicoid.MaximalHarmonicImmersionChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Manifold Topology Bundle Complex Laplacian InnerProductSpace Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- One open plane coordinate covers all but a compact part of the original
surface with its actual first fundamental form. The scale is continuous and
strictly positive everywhere on that coordinate. -/
theorem the_original_intrinsic_metric_has_one_cofinal_conformal_diffeomorphism_with_continuous_positive_scale
    (s : PaperSurface) :
    ∃ (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞) (scale : ℂ → ℝ),
      IsCompact Φ.targetᶜ ∧ ContinuousOn scale Φ.source ∧ (∀ z ∈ Φ.source, 0 < scale z) ∧
      ∀ z ∈ Φ.source, ∀ v : ℂ, let w := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v
        s.physicalInducedMetric.inner (Φ z) w w = (scale z)^2 * ‖v‖^2 := by
  obtain ⟨d,core,geo⟩ : ∃ d : OpenPartialHomeomorph s.carrier ℂ, IsCompact d.sourceᶜ ∧ HarmonicImmersionChart s.position d := by
    obtain ⟨_,S,cm,_,_,_,_,atlasData,_⟩ := s.raw_end_has_oriented_global_isometric_conjugate
    let _ := S
    let _ := cm
    obtain ⟨d,_,_,_,_,hol,core,_,_,_⟩ := paper_punctured_torus_round_end_chart s.modelTorus s.topologicalType
    exact ⟨d,core,harmonic_immersion_chart_maximal atlasData hol⟩
  obtain ⟨Φ,eq,domain⟩ := s.actual_harmonic_parameter_as_original_diffeo d geo
  have image : Φ.target = d.source := by
    ext p
    constructor
    · intro hp
      have src := Φ.symm.map_source' hp
      have id := Φ.right_inv' hp
      change (Φ:ℂ→s.carrier) (Φ.symm p) = p at id
      rw [eq] at id
      rw [←id]
      exact d.map_target (domain ▸ src)
    · intro hp
      have src : d p ∈ Φ.source := domain.symm ▸ d.map_source hp
      have id : Φ (d p)=p := by rw [eq];exact d.left_inv hp
      exact id ▸ Φ.map_source' src
  let Y := s.position ∘ Φ
  have geom (z:ℂ) (hz:z∈Φ.source) :
      (∀ k,HarmonicAt (fun w=>Y w k) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z) := by
    dsimp only [Y]
    rw [eq]
    exact geo z (domain ▸ hz)
  let a z := planePartial 1 Y z ⬝ᵥ planePartial 1 Y z
  have data (z:ℂ) (hz:z∈Φ.source) := s.harmonic_parameter_bilinear_metric Φ hz (geom z hz).1 (geom z hz).2.1 (geom z hz).2.2
  have ap (z:ℂ) (hz:z∈Φ.source) : 0 < a z := (data z hz).1
  have ac : ContinuousOn a Φ.source := by
    intro z hz
    have an : AnalyticAt ℝ Y z := analyticAt_pi_iff.mpr fun k=>_root_.HarmonicAt.analyticAt ((geom z hz).1 k)
    exact ((spatialDotBilinear.analyticAt_bilinear (_, _)).comp₂ (planePartial_analyticAt an 1) (planePartial_analyticAt an 1)).continuousAt.continuousWithinAt
  refine ⟨Φ,fun z=>Real.sqrt (a z),image ▸ core,Real.continuous_sqrt.comp_continuousOn ac,fun z hz=>Real.sqrt_pos.mpr (ap z hz),?_⟩
  intro z hz v
  dsimp only
  rw [Real.sq_sqrt (ap z hz).le]
  simpa only [real_inner_self_eq_norm_sq] using (data z hz).2 v v
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_original_intrinsic_metric_has_one_cofinal_conformal_diffeomorphism_with_continuous_positive_scale
