import TwoAxisHelicoid.PaperAxisLocalSides
import TwoAxisHelicoid.PaperAffineAxisCircles
import TwoAxisHelicoid.CompactifiedReflectionEssential
import TwoAxisHelicoid.TorusCompactLiftChart

/-!
An actual complete axis is essential in the actual topological torus:
its compactified circle cannot lie in a plane chart and cannot have a
continuous closed lift to the lattice plane. This is proved from the
raw paper surface and the straight line, before any asymptotic input.
The annulus/two-disk classification of its complement is a later node.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Function
open scoped ContDiff Manifold

theorem paper_axis_essential_compactification (s : PaperSurface)
    (axis : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position) :
    ∃ γ : ℝ → s.carrier, IsClosedEmbedding γ ∧
      (∀ t, s.position (γ t)=![t,0,0]) ∧
      (∀ j : ℂ → PeriodTorus s.modelTorus, IsOpenEmbedding j →
        ¬range (s.topologicalCompactification ∘ OnePoint.map γ)⊆range j) ∧
      ¬∃ F : OnePoint ℝ → ℂ, Continuous F ∧
        ∀ z, periodTorusProjection s.modelTorus (F z)=
          s.topologicalCompactification (OnePoint.map γ z) := by
  let : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  have nonzero : (![1,0,0] : Fin 3 → ℝ)≠0 := by
    intro h
    have e := congrFun h 0
    norm_num at e
  obtain ⟨γ,closed,position⟩ := embedded_straight_line_parameter
    s.closedEmbedding.isEmbedding 0 ![1,0,0] nonzero (fun t => by simpa using axis t)
  have line (t : ℝ) : s.position (γ t)=![t,0,0] := by simpa using position t
  obtain ⟨f,involutive,_,fixed,localSides⟩ := paper_axis_has_swapped_local_sides s axis
  have fixedLine (p : s.carrier) : f p=p ↔ p∈range γ := by
    constructor
    · intro h
      obtain ⟨one,two⟩ := (fixed p).mp h
      refine ⟨s.position p 0,s.closedEmbedding.injective ?_⟩
      rw [line]
      ext j
      fin_cases j <;> simp [one,two]
    · rintro ⟨t,rfl⟩
      apply (fixed _).mpr
      rw [line]
      exact ⟨rfl,rfl⟩
  obtain ⟨U,A,B,op,pin,_,_,connA,_,_,partition,_,swap,_⟩ :=
    localSides (γ 0) 0 (line 0)
  have actualPartition : U\{q | f q=q}=A∪B := by
    simpa only [fixed] using partition
  have essential := compactified_reflection_axis_not_planar s.modelTorus
    s.topologicalCompactification f involutive γ closed fixedLine (mem_range_self 0)
    U A B op pin connA.isPreconnected actualPartition swap
  refine ⟨γ,closed,line,essential,?_⟩
  rintro ⟨F,continuous,lift⟩
  obtain ⟨j,chart,inside⟩ := compact_connected_embedded_torus_map_with_lift_has_plane_chart
    s.modelTorus (s.topologicalCompactification ∘ OnePoint.map γ)
    (s.topologicalCompactification.isEmbedding.comp (closed_embedding_onePoint_map closed))
    F continuous lift
  exact essential j chart inside

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_axis_essential_compactification
