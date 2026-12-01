import TwoAxisHelicoid.AxisProjectionLocalChart
import TwoAxisHelicoid.ReflectionChartSides
import TwoAxisHelicoid.PaperHarmonicGeometry
import TwoAxisHelicoid.OriginalSurfaceSchwarz

/-! Actual local sides of a complete straight axis, before conformal filling
or a helicoidal end theorem. The complement of the axis globally is not
asserted to be connected or disconnected by this local result. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Function
open scoped ContDiff Manifold

/-- The actual Schwarz half-turn exchanges the two connected local sides
at every finite point of its axis. No end assumptions are made. -/
theorem paper_axis_has_swapped_local_sides (s : PaperSurface)
    (axis : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position) :
    ∃ f : s.carrier ≃ₜ s.carrier, Involutive f ∧
      (∀ p, s.position (f p)=halfTurnX (s.position p)) ∧
      (∀ p, f p=p ↔ s.position p 1=0 ∧ s.position p 2=0) ∧
      ∀ p : s.carrier, ∀ t : ℝ, s.position p=![t,0,0] →
        ∃ U A B : Set s.carrier, IsOpen U ∧ p∈U ∧ IsOpen A ∧ IsOpen B ∧
          IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
          U\{q | s.position q 1=0 ∧ s.position q 2=0}=A∪B ∧
          f '' U=U ∧ f '' A=B ∧ f '' B=A := by
  let := punctured_torus_is_path_connected s.modelTorus
  let : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  obtain ⟨S,man,charts⟩ := punctured_torus_minimal_induced_harmonic_atlas
    s.topologicalType s.smooth s.immersion s.minimal
  let : ChartedSpace ℂ s.carrier := S
  let : IsManifold 𝓘(ℂ,ℂ) ω s.carrier := man
  obtain ⟨f,_,involution,move⟩ :=
    horizontal_schwarz_on_original_surface s.closedEmbedding charts axis
  have fixed (p : s.carrier) : f p=p ↔ s.position p 1=0 ∧ s.position p 2=0 := by
    constructor
    · intro h
      have equal := (move p).symm.trans (congrArg s.position h)
      have one := congrFun equal 1
      have two := congrFun equal 2
      change -s.position p 1=s.position p 1 at one
      change -s.position p 2=s.position p 2 at two
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨one,two⟩
      apply s.closedEmbedding.injective
      rw [move]
      ext j
      fin_cases j <;> simp [halfTurnX,one,two]
  refine ⟨f,involution,move,fixed,?_⟩
  intro p t position
  let d := chartAt ℂ p
  have source : p∈d.source := mem_chart_source ℂ p
  have data := charts d (chart_mem_atlas ℂ p) (d p) (d.map_source source)
  have analytic : AnalyticAt ℝ (s.position ∘ d.symm) (d p) :=
    analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt (data.1 j))
  obtain ⟨_,e,_,present,center,_,reflection⟩ := embedded_axis_projection_reflection_chart
    s.closedEmbedding.isEmbedding d source analytic data.2.2 axis position f move
  have atp : f p=p := (fixed p).mpr (by rw [position]; exact ⟨rfl,rfl⟩)
  obtain ⟨U,A,B,op,pin,oa,ob,ca,cb,dis,partition,invariant,ab,ba⟩ :=
    reflection_chart_two_local_sides f involution atp e present center reflection
  refine ⟨U,A,B,op,pin,oa,ob,ca,cb,dis,?_,invariant,ab,ba⟩
  simpa only [fixed] using partition

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_axis_has_swapped_local_sides
