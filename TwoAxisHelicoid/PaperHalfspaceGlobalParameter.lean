import TwoAxisHelicoid.PaperFCSPlaneOrDiskChart
import TwoAxisHelicoid.PaperHalfspaceCenteredChart
import TwoAxisHelicoid.MaximalHarmonicImmersionChart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace
open scoped Manifold ContDiff Topology

/-- Uniformization of an actual smooth oriented minimal immersion on a
surface homeomorphic to the plane. The resulting whole-plane or whole-disk
coordinate is smooth in the initially supplied real manifold structure
and the real spatial map is a regular harmonic conformal immersion in it. -/
theorem full_harmonic_parameter_of_minimal_topological_plane
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {X:M→Fin 3→ℝ} (sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ X)
    (im:∀ q,Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) X q)) (orientation:PositiveSurfaceAtlas M)
    (minimal:∀ q,coordinateMeanCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (top:Nonempty (M ≃ₜ ℂ)) : ∃ c:OpenPartialHomeomorph M ℂ,c.source=univ ∧
      (c.target=univ ∨ c.target=ball (0:ℂ) 1) ∧ c∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ M ∧ HarmonicImmersionChart X c := by
  have back (e:OpenPartialHomeomorph M ℂ) (he:RegularImmersionChart X e):e∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ M :=
    regular_chart_in_original_smooth_atlas (smooth_surface_regular_manifold_chart sm im) he
  obtain ⟨S,complex,charts⟩:=oriented_minimal_induced_harmonic_atlas sm im orientation minimal
  have chartExists : ∃ c:OpenPartialHomeomorph M ℂ,c.source=univ ∧
      (c.target=univ ∨ c.target=ball (0:ℂ) 1) ∧ HarmonicImmersionChart X c := by
    let _:=S
    let _:=complex
    rcases fcs_plane_or_full_disk_chart top with plane | ⟨e,src,tar,maximal⟩
    · let d:=plane.some
      let e:=d.toHomeomorph.toOpenPartialHomeomorph
      have compatible:e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M :=
        e.mem_maximalAtlas_of_contMDiffOn d.contMDiff.contMDiffOn d.symm.contMDiff.contMDiffOn
      exact ⟨e,rfl,Or.inl rfl,harmonic_immersion_chart_maximal charts compatible⟩
    · exact ⟨e,src,Or.inr tar,harmonic_immersion_chart_maximal charts maximal⟩
  obtain ⟨c,src,tar,data⟩:=chartExists
  have reg:RegularImmersionChart X c:=by
    intro z hz
    have coord:=data z hz
    exact ⟨contDiffAt_pi.mpr (fun j=>(_root_.HarmonicAt.analyticAt (coord.1 j)).contDiffAt),coord.2.2⟩
  exact ⟨c,src,tar,back c reg,data⟩

end TwoAxisHelicoid.Paper
