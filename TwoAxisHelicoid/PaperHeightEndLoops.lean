import TwoAxisHelicoid.PaperHeightLevelDomains
import TwoAxisHelicoid.PuncturedCompactJordanSide
import TwoAxisHelicoid.PlanarExteriorBallComponent

/-!
Closed height curves cannot remain arbitrarily far out in the unique end.

The argument uses the actual topological compactification, not a conformal
compactification or an asymptotic helicoid. A Jordan circle in one chart
at the puncture has a compact side in the original surface; the side may
contain the entire genus. The actual harmonic height maximum principle
excludes this side.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Topology Filter
open scoped Topology ContDiff Manifold

/-- No circle in one chart of the topological compactification can be a
constant-height curve of the actual surface. The puncture may be on
either side of the circle. -/
theorem PaperSurface.no_compactification_chart_height_circle (s : PaperSurface)
    (F : HelicoidSpatialFrame) (j : ℂ → PeriodTorus s.modelTorus)
    (chart : IsOpenEmbedding j) (γ : sphere (0 : ℂ) 1 → ℂ)
    (embedding : IsEmbedding γ) (away : ∀ z, j (γ z) ≠ 0) (c : ℝ) :
    ¬ ∀ z, F.homeo (s.position
      (s.topologicalType.symm ⟨j (γ z), away z⟩)) 2 = c := by
  let : T1Space (PeriodTorus s.modelTorus) :=
    QuotientAddGroup.t1Space_iff.mpr s.modelTorus.isClosed_lattice
  let := periodTorus_compactSpace s.modelTorus
  intro height
  obtain ⟨K, compactK, insideK, boundary⟩ :=
    punctured_compact_jordan_chart_side 0 j chart γ embedding away
  let C := s.topologicalType ⁻¹' K
  have compactC : IsCompact C := s.topologicalType.isCompact_preimage.mpr compactK
  have pullInterior {p : s.carrier} (inside : s.topologicalType p ∈ interior K) :
      p ∈ interior C := by
    apply mem_interior_iff_mem_nhds.mpr
    exact s.topologicalType.continuous.continuousAt.eventually
      (mem_interior_iff_mem_nhds.mp inside)
  have insideC : (interior C).Nonempty := by
    obtain ⟨q, hq⟩ := insideK
    exact ⟨s.topologicalType.symm q, pullInterior (by simpa using hq)⟩
  obtain ⟨p, hp, outside, different⟩ :=
    s.no_compact_height_domain F compactC insideC c
  obtain ⟨z, same⟩ := boundary (s.topologicalType p) hp
    (fun member => outside (pullInterior member))
  have point : s.topologicalType.symm ⟨j (γ z), away z⟩ = p := by
    apply s.topologicalType.injective
    simpa only [Homeomorph.apply_symm_apply] using
      (Subtype.ext same : (⟨j (γ z), away z⟩ : PuncturedPeriodTorus s.modelTorus) =
        s.topologicalType p)
  apply different
  rw [← point]
  exact height z

/-- One fixed compact core meets every embedded closed curve lying in
any height plane, for every ambient orthogonal frame. This conclusion is
derived before the conformal or helicoidal end theorem. -/
theorem PaperSurface.compact_core_meets_height_circles (s : PaperSurface) :
    ∃ C : Set s.carrier, IsCompact C ∧
      ∀ (F : HelicoidSpatialFrame) (γ : sphere (0 : ℂ) 1 → s.carrier),
        IsEmbedding γ → range γ ⊆ Cᶜ → ∀ c : ℝ,
          ¬ ∀ z, F.homeo (s.position (γ z)) 2 = c := by
  let L := s.modelTorus
  let : T1Space (PeriodTorus L) := QuotientAddGroup.t1Space_iff.mpr L.isClosed_lattice
  let := periodTorus_compactSpace L
  obtain ⟨j, chart, center, _, _⟩ := compact_surface_open_plane_at (0 : PeriodTorus L)
  let K : Set (PuncturedPeriodTorus L) := Subtype.val ⁻¹' (range j)ᶜ
  have compactK : IsCompact K := compact_lift_away_from_point
    chart.isOpen_range.isClosed_compl.isCompact
    (by intro outside; exact outside ⟨0, center⟩)
  let C := s.topologicalType ⁻¹' K
  refine ⟨C, s.topologicalType.isCompact_preimage.mpr compactK, ?_⟩
  intro F γ embedding outside c height
  let f : sphere (0 : ℂ) 1 → range j := fun z =>
    ⟨(s.topologicalType (γ z)).1, by
      have off := outside (mem_range_self z)
      change ¬ (s.topologicalType (γ z)).1 ∉ range j at off
      exact not_not.mp off⟩
  have composed : IsEmbedding ((Subtype.val : range j → PeriodTorus L) ∘ f) := by
    change IsEmbedding ((Subtype.val : PuncturedPeriodTorus L → PeriodTorus L) ∘
      s.topologicalType ∘ γ)
    exact Topology.IsEmbedding.subtypeVal.comp (s.topologicalType.isEmbedding.comp embedding)
  have embeddedF : IsEmbedding f :=
    (Topology.IsEmbedding.of_comp_iff (f := f) Topology.IsEmbedding.subtypeVal).mp composed
  let e : ℂ ≃ₜ range j := chart.isEmbedding.toHomeomorph
  let g := e.symm ∘ f
  have embeddedG : IsEmbedding g := e.symm.isEmbedding.comp embeddedF
  have identify (z : sphere (0 : ℂ) 1) : j (g z) = (s.topologicalType (γ z)).1 := by
    exact congrArg Subtype.val (e.apply_symm_apply (f z))
  have away (z : sphere (0 : ℂ) 1) : j (g z) ≠ 0 :=
    (identify z) ▸ (s.topologicalType (γ z)).2
  apply s.no_compactification_chart_height_circle F j chart g embeddedG away c
  intro z
  have point : s.topologicalType.symm ⟨j (g z), away z⟩ = γ z := by
    apply s.topologicalType.injective
    simpa only [Homeomorph.apply_symm_apply] using
      (Subtype.ext (identify z) : (⟨j (g z), away z⟩ : PuncturedPeriodTorus L) =
        s.topologicalType (γ z))
  rw [point]
  exact height z

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.PaperSurface.no_compactification_chart_height_circle
#print axioms TwoAxisHelicoid.Paper.PaperSurface.compact_core_meets_height_circles
