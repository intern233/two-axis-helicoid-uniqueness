import TwoAxisHelicoid.RadialDiskNormalVariation
import TwoAxisHelicoid.MinimalDiskDevelopedPartialChart
import TwoAxisHelicoid.NormalHemisphereOrientation

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Function Manifold
open scoped Topology ContDiff Manifold

/-- A minimal radial disk with normalized metric control produces a
uniform genuine conformal chart, without assuming the spatial map is
globally embedded. All normal and coordinate controls are used as
explicit intermediate inputs, to be derived from the actual exponential. -/
theorem radial_minimal_disk_developed_chart {X : ℂ → Fin 3 → ℝ}
    (data : ∀ z∈ball (0:ℂ) (1/32),ContDiffAt ℝ ∞ X z ∧ Injective (fderiv ℝ X z) ∧
      coordinateMeanCurvature X z=0)
    (normalBound : ∀ z∈ball (0:ℂ) (1/32),∀ v,
      ‖fderiv ℝ (euclideanUnitChartNormal X) z v‖≤2*‖coordinateToEuclidean (fderiv ℝ X z v)‖)
    (radialSpeed : ∀ z∈ball (0:ℂ) (1/32),∀ t∈Icc (0:ℝ) 1,
      ‖coordinateToEuclidean (fderiv ℝ X (t • z) z)‖≤‖z‖)
    (lower : ∀ z∈ball (0:ℂ) (1/32),∀ v,
      ‖v‖≤‖coordinateToEuclidean (fderiv ℝ X z v)‖) :
    ∃ (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞) (G : ℂ → ℂ),
      Φ 0=0 ∧ Φ.source=ball 0 (1/4096) ∧ AnalyticOnNhd ℂ G (ball 0 (1/4096)) ∧
      ∀ w∈ball 0 (1/4096),Φ w∈ball 0 (1/64) ∧ ‖G w‖≤6 ∧
        HasFDerivAt (X ∘ Φ) (nullRealDerivative (finiteGaussTriple (G w) 1)) w := by
  have variation (z : ℂ) (hz : z∈ball (0:ℂ) (1/32)) :
      ‖euclideanUnitChartNormal X z-euclideanUnitChartNormal X 0‖≤1/4 := by
    have h := radial_disk_normal_variation
      (fun z hz => ⟨(data z hz).1.of_le (by norm_num),(data z hz).2.1⟩)
      normalBound (by norm_num) radialSpeed hz
    have small := mem_ball_zero_iff.mp hz
    linarith
  obtain ⟨e,_,hemisphere⟩ := small_normal_variation_finite_chart variation
  have inside {z : ℂ} (hz : z∈ball (0:ℂ) (1/32)) : e z∈ball (0:ℂ) (1/32) := by
    simpa only [mem_ball_zero_iff,e.norm_map] using hz
  have first (z v : ℂ) : fderiv ℝ (X ∘ e) z v=fderiv ℝ X (e z) (e v) := by
    exact congrArg (fun A : ℂ →L[ℝ] (Fin 3 → ℝ) => A v)
      (e.toContinuousLinearEquiv.comp_right_fderiv (f := X) (x := z))
  have transformed (z : ℂ) (hz : z∈ball (0:ℂ) (1/32)) :
      ContDiffAt ℝ ∞ (X ∘ e) z ∧ Injective (fderiv ℝ (X ∘ e) z) ∧
      coordinateMeanCurvature (X ∘ e) z=0 := by
    refine ⟨(data _ (inside hz)).1.comp z e.toContinuousLinearEquiv.contDiff.contDiffAt,?_,?_⟩
    · intro v w equal
      rw [first,first] at equal
      exact e.injective ((data _ (inside hz)).2.1 equal)
    · exact minimal_surface_reparametrization ((data _ (inside hz)).1.of_le (by norm_num))
        e.toContinuousLinearEquiv.contDiff.contDiffAt (data _ (inside hz)).2.2
  have lowerE (z : ℂ) (hz : z∈ball (0:ℂ) (1/32)) (v : ℂ) :
      ‖v‖≤(1:ℝ)*‖coordinateToEuclidean (fderiv ℝ (X ∘ e) z v)‖ := by
    rw [one_mul,first]
    have h := lower _ (inside hz) (e v)
    rwa [e.norm_map] at h
  obtain ⟨Φ,G,center,source,analytic,representation⟩ :=
    minimal_disk_actual_developed_partial_chart (R := 1/32) (D := 1) (r := 1/4096)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) transformed hemisphere lowerE
  let Ψ := Φ.trans e.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph
  have sourceΨ : Ψ.source=ball (0:ℂ) (1/4096) := by
    change Φ.source ∩ Φ ⁻¹' univ=ball (0:ℂ) (1/4096)
    simp only [preimage_univ,inter_univ,source]
  refine ⟨Ψ,G,?_,sourceΨ,analytic,?_⟩
  · change e (Φ 0)=0
    rw [center,map_zero]
  · intro w hw
    refine ⟨?_,(representation w hw).2.1,(representation w hw).2.2⟩
    change e (Φ w)∈ball (0:ℂ) (1/64)
    rw [mem_ball_zero_iff,e.norm_map]
    have h := mem_ball_zero_iff.mp (representation w hw).1
    norm_num at h
    exact h

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.radial_minimal_disk_developed_chart
