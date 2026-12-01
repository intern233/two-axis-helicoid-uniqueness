import TwoAxisHelicoid.PaperHeightEndLoops
import TwoAxisHelicoid.CompactRegularLevelCircle

/-!
At every generic height, a compact component of the entire height level
must meet one fixed compact core. This does not assert that the end has
no critical points, or that it has only one noncompact height component.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Topology
open scoped Topology ContDiff Manifold

/-- One compact core controls every direction: outside a countable set
of heights, no compact component of an entire height level can remain
wholly in the end. The exceptional set is constructed from the actual
critical locus; no asymptotic or curvature input is assumed. -/
theorem PaperSurface.compact_core_meets_compact_regular_height_components
    (s : PaperSurface) :
    ∃ C : Set s.carrier, IsCompact C ∧ ∀ F : HelicoidSpatialFrame,
      ∃ B : Set ℝ, B.Countable ∧ ∀ c ∉ B,
        ∀ p : (fun q : s.carrier => F.homeo (s.position q) 2) ⁻¹' {c},
          IsCompact (connectedComponent p) →
          ∃ q ∈ connectedComponent p, q.1 ∈ C := by
  obtain ⟨C, compactC, circles⟩ := s.compact_core_meets_height_circles
  refine ⟨C, compactC, ?_⟩
  intro F
  obtain ⟨_, _, _, B, count, levels⟩ := s.frame_generic_height_levels F
  refine ⟨B, count, ?_⟩
  intro c outside p compact
  by_contra! misses
  obtain ⟨e⟩ := compact_regular_component_is_circle p
    (fun q _ => (levels c outside).1 q) compact
  let γ : Metric.sphere (0 : ℂ) 1 → s.carrier := fun z => (e.symm z).1.1
  have embedding : IsEmbedding γ :=
    Topology.IsEmbedding.subtypeVal.comp
      (Topology.IsEmbedding.subtypeVal.comp e.symm.isEmbedding)
  have avoids : range γ ⊆ Cᶜ := by
    rintro _ ⟨z, rfl⟩
    exact misses (e.symm z).1 (e.symm z).2
  apply circles F γ embedding avoids c
  intro z
  exact (e.symm z).1.2

/-- Each generic full height component contained in the end reaches
arbitrarily large spatial norm. No assertion about the number of such
components, their ray parametrizations, or end critical points is made. -/
theorem PaperSurface.compact_core_height_components_unbounded (s : PaperSurface) :
    ∃ C : Set s.carrier, IsCompact C ∧ ∀ F : HelicoidSpatialFrame,
      ∃ B : Set ℝ, B.Countable ∧ ∀ c ∉ B,
        ∀ p : (fun q : s.carrier => F.homeo (s.position q) 2) ⁻¹' {c},
          (∀ q ∈ connectedComponent p, q.1 ∉ C) →
          ∀ R : ℝ, ∃ q ∈ connectedComponent p, R < ‖s.position q.1‖ := by
  obtain ⟨C, compactC, generic⟩ := s.compact_core_meets_compact_regular_height_components
  refine ⟨C, compactC, ?_⟩
  intro F
  obtain ⟨B, count, levels⟩ := generic F
  refine ⟨B, count, ?_⟩
  intro c outside p misses R
  by_contra! bounded
  have continuousHeight : Continuous (fun q : s.carrier => F.homeo (s.position q) 2) :=
    (continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  have closedLevel : IsClosed ((fun q : s.carrier => F.homeo (s.position q) 2) ⁻¹' {c}) :=
    isClosed_singleton.preimage continuousHeight
  have proper := s.closedEmbedding.isProperMap.comp closedLevel.isClosedEmbedding_subtypeVal.isProperMap
  have compact : IsCompact (connectedComponent p) :=
    (proper.isCompact_preimage (isCompact_closedBall (0 : Fin 3 → ℝ) R)).of_isClosed_subset
      isClosed_connectedComponent (by
        intro q hq
        change s.position q.1 ∈ Metric.closedBall (0 : Fin 3 → ℝ) R
        exact mem_closedBall_zero_iff.mpr (bounded q hq))
  obtain ⟨q, inComponent, inCore⟩ := levels c outside p compact
  exact misses q inComponent inCore

/-- For every direction and every generic height, the compact components
of the full height level have a finite set of representatives. Noncompact
components are not counted by this theorem. -/
theorem PaperSurface.generic_height_finitely_many_compact_components
    (s : PaperSurface) (F : HelicoidSpatialFrame) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ c ∉ B,
      ∃ Q : Finset ((fun q : s.carrier => F.homeo (s.position q) 2) ⁻¹' {c}),
        ∀ p : (fun q : s.carrier => F.homeo (s.position q) 2) ⁻¹' {c},
          IsCompact (connectedComponent p) →
          ∃ q ∈ Q, connectedComponent p = connectedComponent q := by
  classical
  obtain ⟨C, compactC, generic⟩ := s.compact_core_meets_compact_regular_height_components
  obtain ⟨B₁, count₁, meets⟩ := generic F
  obtain ⟨_, _, _, B₂, count₂, levels⟩ := s.frame_generic_height_levels F
  refine ⟨B₁ ∪ B₂, count₁.union count₂, ?_⟩
  intro c outside
  have outside₁ : c ∉ B₁ := fun member => outside (Or.inl member)
  have outside₂ : c ∉ B₂ := fun member => outside (Or.inr member)
  let S := (fun q : s.carrier => F.homeo (s.position q) 2) ⁻¹' {c}
  have continuousHeight : Continuous (fun q : s.carrier => F.homeo (s.position q) 2) :=
    (continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  have closedLevel : IsClosed S := isClosed_singleton.preimage continuousHeight
  let K : Set S := Subtype.val ⁻¹' C
  have compactK : IsCompact K :=
    closedLevel.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage compactC
  have openComponents (q : S) : IsOpen (connectedComponent q) :=
    ((levels c outside₂).2 q).1
  have cover : K ⊆ ⋃ q : S, connectedComponent q := by
    intro q _
    exact mem_iUnion.mpr ⟨q, mem_connectedComponent⟩
  obtain ⟨Q, finiteCover⟩ := compactK.elim_finite_subcover
    (fun q : S => connectedComponent q) openComponents cover
  refine ⟨Q, ?_⟩
  intro p compact
  obtain ⟨z, inComponent, inCore⟩ := meets c outside₁ p compact
  obtain ⟨q, inUnion⟩ := mem_iUnion.mp (finiteCover inCore)
  obtain ⟨member, inOther⟩ := mem_iUnion.mp inUnion
  exact ⟨q, member, (connectedComponent_eq inComponent).trans
    (connectedComponent_eq inOther).symm⟩

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.PaperSurface.compact_core_meets_compact_regular_height_components
#print axioms TwoAxisHelicoid.Paper.PaperSurface.compact_core_height_components_unbounded
#print axioms TwoAxisHelicoid.Paper.PaperSurface.generic_height_finitely_many_compact_components
