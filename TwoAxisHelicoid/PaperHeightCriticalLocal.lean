import TwoAxisHelicoid.PaperEndTopology
import TwoAxisHelicoid.HeightRegularLevels
import TwoAxisHelicoid.PaperTwoLinesGeometry
import TwoAxisHelicoid.PuncturedTorusRealOrientation

/-!
Actual height regularity for the surface class of the final paper.

These conclusions require neither two lines nor an asymptotic helicoid.
They apply after every Euclidean frame change, not just a preferred axis.
Finiteness on each compact set must not be confused with finiteness of the
whole critical locus, which still requires a global argument at the end.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function
open scoped Topology ContDiff Manifold

/-- Every paper surface has nonconstant physical height, since a constant
height would put the entire properly embedded punctured torus in a plane. -/
theorem PaperSurface.height_nonconstant (s : PaperSurface) :
    ∃ p q : s.carrier, s.position p 2 ≠ s.position q 2 := by
  classical
  let := punctured_torus_is_path_connected s.modelTorus
  let : Nonempty s.carrier := Nonempty.map s.topologicalType.symm inferInstance
  by_contra! constant
  let p : s.carrier := Classical.arbitrary s.carrier
  let T : ℂ →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM, 0]
  have injective : Injective T := by
    intro z w same
    apply Complex.ext
    · simpa [T] using congrFun same 0
    · simpa [T] using congrFun same 1
  apply s.not_contained_in_parametric_plane T injective ![0, 0, s.position p 2]
  rintro _ ⟨q, rfl⟩
  refine ⟨⟨s.position q 0, s.position q 1⟩, ?_⟩
  ext j
  fin_cases j
  · simp [T]
  · simp [T]
  · simpa [T] using constant p q

/-- The real surface carries a genuine induced harmonic complex atlas in
which every compact set contains only finitely many height critical points,
and every regular point has an actual height chart. -/
theorem PaperSurface.height_critical_local_data (s : PaperSurface) :
    ∃ S : ChartedSpace ℂ s.carrier, let _ := S
      IsManifold 𝓘(ℂ,ℂ) ω s.carrier ∧
      (∀ e ∈ atlas ℂ s.carrier, HarmonicImmersionChart s.position e) ∧
      (∀ K : Set s.carrier, IsCompact K →
        {p ∈ K | immersionComplexCoefficient (s.position ∘ (chartAt ℂ p).symm)
          (chartAt ℂ p p) 2 = 0}.Finite) ∧
      IsOpen {p : s.carrier | immersionComplexCoefficient
        (s.position ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) 2 ≠ 0} ∧
      (∀ p : s.carrier, immersionComplexCoefficient
        (s.position ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) 2 ≠ 0 →
        ∃ e : OpenPartialHomeomorph s.carrier (ℝ × ℝ), p ∈ e.source ∧
          ∀ w ∈ e.target, s.position (e.symm w) 2 = w.2) := by
  let := punctured_torus_is_path_connected s.modelTorus
  let : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  obtain ⟨S, manifold, charts⟩ := punctured_torus_minimal_induced_harmonic_atlas
    s.topologicalType s.smooth s.immersion s.minimal
  let := S
  let := manifold
  exact ⟨S, manifold, charts,
    fun _ compact => physical_height_critical_finite_on_compact charts s.height_nonconstant compact,
    physical_height_regular_locus_isOpen charts s.height_nonconstant,
    fun _ regular => physical_height_regular_point_chart charts regular⟩

/-- The same local statements hold after any actual Euclidean frame
change. This includes every rotation of the height direction. -/
theorem PaperSurface.frame_height_critical_local_data (s : PaperSurface)
    (F : HelicoidSpatialFrame) :
    ∃ S : ChartedSpace ℂ s.carrier, let _ := S
      IsManifold 𝓘(ℂ,ℂ) ω s.carrier ∧
      (∀ e ∈ atlas ℂ s.carrier, HarmonicImmersionChart (F.homeo ∘ s.position) e) ∧
      (∀ K : Set s.carrier, IsCompact K →
        {p ∈ K | immersionComplexCoefficient
          ((F.homeo ∘ s.position) ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) 2 = 0}.Finite) ∧
      IsOpen {p : s.carrier | immersionComplexCoefficient
        ((F.homeo ∘ s.position) ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) 2 ≠ 0} ∧
      (∀ p : s.carrier, immersionComplexCoefficient
        ((F.homeo ∘ s.position) ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) 2 ≠ 0 →
        ∃ e : OpenPartialHomeomorph s.carrier (ℝ × ℝ), p ∈ e.source ∧
          ∀ w ∈ e.target, F.homeo (s.position (e.symm w)) 2 = w.2) :=
  (s.transport F).height_critical_local_data

/-- For every ambient frame, outside a countable set of exceptional
heights every point of the entire actual level has a real local chart.
Each of its connected components is open in that level and locally path
connected. No helicoidal end has been assumed or constructed here. -/
theorem PaperSurface.frame_generic_height_levels (s : PaperSurface)
    (F : HelicoidSpatialFrame) :
    ∃ S : ChartedSpace ℂ s.carrier, let _ := S
      IsManifold 𝓘(ℂ,ℂ) ω s.carrier ∧
      (∀ e ∈ atlas ℂ s.carrier, HarmonicImmersionChart (F.homeo ∘ s.position) e) ∧
      ∃ B : Set ℝ, B.Countable ∧ ∀ c ∉ B,
        (∀ p : (fun q : s.carrier => F.homeo (s.position q) 2) ⁻¹' {c},
          ∃ e : OpenPartialHomeomorph
            ((fun q : s.carrier => F.homeo (s.position q) 2) ⁻¹' {c}) ℝ,
            p ∈ e.source) ∧
        (∀ p : (fun q : s.carrier => F.homeo (s.position q) 2) ⁻¹' {c},
          IsOpen (connectedComponent p) ∧ LocallyPathConnectedSpace (connectedComponent p)) := by
  let t := s.transport F
  let := punctured_torus_is_path_connected s.modelTorus
  let : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  obtain ⟨S, manifold, charts⟩ := punctured_torus_minimal_induced_harmonic_atlas
    t.topologicalType t.smooth t.immersion t.minimal
  let := S
  let := manifold
  exact ⟨S, manifold, charts,
    @physical_height_generic_level_topology s.carrier s.topology s.separation S manifold _
      (F.homeo ∘ s.position) t.closedEmbedding.isProperMap charts t.height_nonconstant⟩

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.PaperSurface.height_nonconstant
#print axioms TwoAxisHelicoid.Paper.PaperSurface.height_critical_local_data
#print axioms TwoAxisHelicoid.Paper.PaperSurface.frame_height_critical_local_data
#print axioms TwoAxisHelicoid.Paper.PaperSurface.frame_generic_height_levels
