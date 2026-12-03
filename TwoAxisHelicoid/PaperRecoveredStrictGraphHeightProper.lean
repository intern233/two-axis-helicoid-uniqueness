import TwoAxisHelicoid.PaperRecoveredRawLogMeasurement
import TwoAxisHelicoid.PaperRawGraphHeightProfiles
import TwoAxisHelicoid.PaperOrientedSheetHeightInjection
import TwoAxisHelicoid.PaperTranslatedHeightRegularity
import TwoAxisHelicoid.PaperPhysicalGraphHeightProper

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Topology Filter Metric
open scoped Topology ContDiff Manifold

/-- The physical holomorphic height of a whole bounded-slope strictly
spiralling graph on the raw surface escapes on the entire buffered
half-plane. The inverse height chart, injectivity, boundary escape,
Dirichlet energy, local openness and bounded real distortion are all
derived from the genuine graph and the prescribed-normal complex atlas. -/
theorem recovered_raw_height_proper_on_strict_graph {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (a d : ℝ) (j : ℂ → M) (u : ℂ → ℝ)
    (smooth : ∀ z:ℂ,a<z.re → ContDiffAt ℝ ∞ u z)
    (graph : ∀ z:ℂ,a<z.re → WithLp.ofLp (j z:E3)=logarithmicGraph u z)
    (slope : ∀ z:ℂ,a<z.re → ‖fderiv ℝ u z‖≤‖exp z‖)
    (order : (∀ x:ℝ,a<x → StrictMono (fun t:ℝ => u ⟨x,t⟩)) ∨
      (∀ x:ℝ,a<x → StrictAnti (fun t:ℝ => u ⟨x,t⟩))) :
    letI := S
    ∀ H : M → ℂ, (∀ z:ℂ,a<z.re → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω H (j z)) →
    (∀ z:ℂ,a<z.re → (H (j z)).re=u z+d) →
    let W := fun z:ℂ => H (j (z+((a+1:ℝ):ℂ)))
    InjOn W {z:ℂ | 0≤z.re} ∧
    ∀ B:ℝ, ∃ T:ℝ, ∀ z:ℂ, 0≤z.re → T<‖z‖ → B≤‖W z‖ := by
  let _ := S
  let _ := hS.1
  intro H hol height W
  let Z := H ∘ j
  let shift := ((a+1:ℝ):ℂ)
  let D := {z:ℂ | a<z.re}
  have opD : IsOpen D := isOpen_lt continuous_const continuous_re
  have onSurface (z:ℂ) (hz:a<z.re) : coordinateToEuclidean (logarithmicGraph u z)∈M := by
    rw [←graph z hz]
    exact (j z).2
  obtain ⟨orientation,onto,edge,non⟩ := raw_graph_complex_height_profiles (W:=Z) hM a d smooth onSurface order height
  have raw (z:ℂ) (hz:a<z.re) : ContDiffAt ℝ ∞ Z z ∧ ‖fderiv ℝ Z z‖^2≤4*|(fderiv ℝ Z z).det| ∧
      𝓝 (Z z) ≤ Filter.map Z (𝓝 z) := by
    have germ : (fun w => WithLp.ofLp (j w:E3)) =ᶠ[𝓝 z] logarithmicGraph u := by
      filter_upwards [opD.mem_nhds hz] with w hw using graph w hw
    obtain ⟨sm,dist,loc⟩ := recovered_raw_log_holomorphic_measurement hM normal hS (smooth z hz) germ (slope z hz) H (hol z hz)
    exact ⟨sm,dist,loc (non z hz)⟩
  have data (z:ℂ) (hz:0≤z.re) : ContDiffAt ℝ ∞ W z ∧ ‖fderiv ℝ W z‖^2≤4*|(fderiv ℝ W z).det| ∧
      𝓝 (W z) ≤ Filter.map W (𝓝 z) := by
    have inside : a<(z+shift).re := by rw [add_re,show shift.re=a+1 from rfl]; linarith
    have r := raw (z+shift) inside
    exact translated_height_regularity shift z r.1 r.2.1 r.2.2
  have inj := log_height_injective_for_either_spiral W 0 (fun z hz => (data z hz).1.continuousAt.continuousWithinAt)
    (fun z hz => (data z hz.le).2.2) orientation onto
  refine ⟨inj,physical_height_proper_on_graph_half_plane (W:=W) (R:=(-1)) (K:=4) ?_ ?_ ?_ ?_ edge⟩
  · exact fun z hz => (data z hz.1).1.of_le (by simp)
  · exact inj.mono (fun _ hz => hz.1)
  · exact fun z hz _ => (data z hz.le).2.2
  · exact fun z hz => (data z hz.1).2.1

end TwoAxisHelicoid.Paper
