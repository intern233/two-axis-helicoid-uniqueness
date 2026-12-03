import TwoAxisHelicoid.PaperGeometricInducedAtlas
import TwoAxisHelicoid.ProvedPlaneUniformization
import TwoAxisHelicoid.CompactPointPuncturedEnd
import TwoAxisHelicoid.PhysicalGraphPunctureFilling
import TwoAxisHelicoid.CompactPunctureHomeomorphism
import TwoAxisHelicoid.AnnularEndInverseEscape
import TwoAxisHelicoid.PuncturedCurveNoncompact

/-! A cofinal round conformal collar on the actual surface with its prescribed unit normal.
Finite and infinite conformal modulus remain genuine alternatives here. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology
open scoped Topology OnePoint Manifold ContDiff

/-- The annular chart has the cofinal end at its inner radius in both directions. -/
theorem paper_punctured_torus_round_end_chart {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (L : PeriodPair) (top : M ≃ₜ PuncturedPeriodTorus L) :
    ∃ (d : OpenPartialHomeomorph M ℂ) (r R : ℝ), 0 ≤ r ∧ r < R ∧
      d ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧ IsCompact d.sourceᶜ ∧
      d.target = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} ∧
      Tendsto (fun x => ‖d x‖) (cocompact M) (𝓝 r) ∧
      ∀ K : Set M, IsCompact K → ∃ t > r, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < t → d.symm z ∉ K := by
  classical
  let _ := periodTorus_compactSpace L
  let _ := punctured_complex_curve_noncompact (0 : PeriodTorus L)
  let _ : NoncompactSpace M := ⟨fun h => noncompact_univ (PuncturedPeriodTorus L) (by
    simpa only [image_univ, top.surjective.range_eq] using h.image top.continuous)⟩
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  let b := top.symm (puncturedTorusCenter L)
  let bar := top.onePointCongr.trans (punctureCompactification (0 : PeriodTorus L))
  let c := bar.toOpenPartialHomeomorph.trans (chartAt ℂ (bar OnePoint.infty))
  have hc : OnePoint.infty ∈ c.source := by
    refine ⟨mem_univ _, ?_⟩
    change bar OnePoint.infty ∈ (chartAt ℂ (bar OnePoint.infty)).source
    exact mem_chart_source ℂ (bar OnePoint.infty)
  let χ := c.trans (Homeomorph.subRight (c OnePoint.infty)).toOpenPartialHomeomorph
  have hp : OnePoint.infty ∈ χ.source := ⟨hc, mem_univ _⟩
  have h0 : χ OnePoint.infty = 0 := sub_self _
  obtain ⟨D, _, _, _⟩ := compact_point_chart_gives_punctured_end b χ hp h0
  obtain ⟨a, k, ah, round⟩ := puncture_topology_round_complex_chart D topological_plane_uniformization_proved
  obtain ⟨d, r, R, hr, lt, hol, core, target, limit⟩ :=
    one_ended_round_chart_collar D.connected_tails a k ah round
  exact ⟨d, r, R, hr, lt, hol, core, target, limit,
    fun _ K => annular_end_inverse_escapes d hr lt target core limit K⟩

/-- Every actual surface in Construction-Theorem 2.9, with the normal in that theorem,
has a round holomorphic end collar on the induced Riemann surface. -/
theorem paper_construction_2_9_given_normal_round_end_collar {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) :
    ∃ S : ChartedSpace ℂ M, IsComplexStructureOf M N S ∧
      letI := S
      ∃ (d : OpenPartialHomeomorph M ℂ) (r R : ℝ), 0 ≤ r ∧ r < R ∧
        d ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧ IsCompact d.sourceᶜ ∧
        d.target = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} ∧
        Tendsto (fun x => ‖d x‖) (cocompact M) (𝓝 r) ∧
        ∀ K : Set M, IsCompact K → ∃ t > r, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < t → d.symm z ∉ K := by
  obtain ⟨S, hS⟩ := geometric_unit_normal_has_induced_atlas hM normal
  refine ⟨S, hS, ?_⟩
  let _ := S
  let _ := hS.1
  obtain ⟨s, hs⟩ := hM
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have emb : IsEmbedding (coordinateToEuclidean ∘ s.position) :=
    C.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j : s.carrier ≃ₜ M := emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  exact paper_punctured_torus_round_end_chart s.modelTorus (j.symm.trans s.topologicalType)

/-- A holomorphic round collar fills by one complex point precisely when a zero-inner-radius
collar is available. This equivalence introduces no assumption on end curvature. -/
theorem paper_zero_radius_round_collar_iff_conformal_puncture
    {M : Type*} [TopologicalSpace M] [T2Space M] [NoncompactSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] :
    (∃ (d : OpenPartialHomeomorph M ℂ) (R : ℝ), 0 < R ∧
      d ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧ IsCompact d.sourceᶜ ∧
      d.target = {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R} ∧
      Tendsto (fun x => ‖d x‖) (cocompact M) (𝓝 0)) ↔
    ∃ E : PuncturedComplexEnd M, E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  constructor
  · rintro ⟨d, R, hR, hol, core, target, hlim⟩
    have ht : d.target = ball (0 : ℂ) R \ {0} := by
      rw [target]
      ext z
      change (0 < ‖z‖ ∧ ‖z‖ < R) ↔ (dist z 0 < R ∧ z ≠ 0)
      rw [dist_zero_right, norm_pos_iff]
      exact and_comm
    exact ⟨puncturedComplexEndOfChart d hR ht core
      (tendsto_zero_iff_norm_tendsto_zero.mpr hlim), hol⟩
  · rintro ⟨E, hol⟩
    refine ⟨E.coord, E.radius, E.radius_pos, hol, E.compact_core, ?_,
      tendsto_zero_iff_norm_tendsto_zero.mp E.to_zero⟩
    rw [E.target_eq]
    ext z
    change (dist z 0 < E.radius ∧ z ≠ 0) ↔ (0 < ‖z‖ ∧ ‖z‖ < E.radius)
    rw [dist_zero_right, norm_pos_iff]
    exact and_comm

end TwoAxisHelicoid.Paper
