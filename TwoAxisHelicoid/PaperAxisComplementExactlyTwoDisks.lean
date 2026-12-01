import TwoAxisHelicoid.PaperAxisComplementTwoComponents
import TwoAxisHelicoid.PaperAxisComplementDisks
import TwoAxisHelicoid.AntiholomorphicOpenDiskFixedPoint
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function TopologicalSpace
open scoped Topology ContDiff Manifold

/-- The actual horizontal Schwarz reflection cannot preserve a component
of the raw complement of the two axes. A hypothetical invariant component
would be a topological disk with a fixed-point-free antiholomorphic
involution, contradicting uniformization and Schwarz's lemma. -/
theorem paper_axis_reflection_changes_component (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position) :
    ∃ f : s.carrier ≃ₜ s.carrier, Involutive f ∧
      (∀ p, s.position (f p)=halfTurnX (s.position p)) ∧
      (∀ p, f p∈s.axisComplement ↔ p∈s.axisComplement) ∧
      ∀ p∈s.axisComplement, f p∉connectedComponentIn s.axisComplement p := by
  let := punctured_torus_is_path_connected s.modelTorus
  let : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  obtain ⟨S,man,charts⟩ := punctured_torus_minimal_induced_harmonic_atlas
    s.topologicalType s.smooth s.immersion s.minimal
  let : ChartedSpace ℂ s.carrier := S
  let : IsManifold 𝓘(ℂ,ℂ) ω s.carrier := man
  let : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨f,anti,inv,move⟩ := horizontal_schwarz_on_original_surface s.closedEmbedding charts horizontal
  have keeps (p : s.carrier) : f p∈s.axisComplement ↔ p∈s.axisComplement := by
    simp [PaperSurface.axisComplement,move,halfTurnX]
  have image : f '' s.axisComplement=s.axisComplement := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact (keeps q).mpr hq
    · intro hp
      exact ⟨f p,(keeps p).mpr hp,inv p⟩
  refine ⟨f,inv,move,keeps,?_⟩
  intro p hp same
  let U : Opens s.carrier := ⟨connectedComponentIn s.axisComplement p,s.axisComplement_isOpen.connectedComponentIn⟩
  have equal : connectedComponentIn s.axisComplement p=connectedComponentIn s.axisComplement (f p) :=
    connectedComponentIn_eq same
  have keep : ∀ x∈(U:Set s.carrier), f x∈(U:Set s.carrier) := by
    intro x hx
    have h := mem_image_of_mem f hx
    change f x∈f '' connectedComponentIn s.axisComplement p at h
    rw [invariant_homeomorph_image_component f s.axisComplement image p hp,← equal] at h
    exact h
  obtain ⟨T⟩ := paper_two_axis_component_open_disk s horizontal vertical p hp
  have top : Nonempty (U ≃ₜ ℂ) := ⟨T.trans (Homeomorph.unitBall (E := ℂ)).symm⟩
  obtain ⟨x,hx,fixed⟩ := antiholomorphic_open_plane_involution_fixed_point f inv anti U keep top
  have outside : x∈s.axisComplement := connectedComponentIn_subset _ _ hx
  have eq := (move x).symm.trans (congrArg s.position fixed)
  have one := congrFun eq 1
  have two := congrFun eq 2
  change -s.position x 1=s.position x 1 at one
  change -s.position x 2=s.position x 2 at two
  have first : s.position x 1=0 := by linarith
  have second : s.position x 2=0 := by linarith
  simp [PaperSurface.axisComplement,first,second] at outside

/-- The complement of the two complete orthogonal axes on the actual
raw paper surface consists of exactly two disjoint open disks. This
uses no helicoidal asymptotic, curvature bound, or conformal filling
of the puncture. -/
theorem paper_axis_complement_exactly_two_disks (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position) :
    ∃ p q : s.carrier, p∈s.axisComplement ∧ q∈s.axisComplement ∧
      Disjoint (connectedComponentIn s.axisComplement p) (connectedComponentIn s.axisComplement q) ∧
      s.axisComplement=connectedComponentIn s.axisComplement p∪connectedComponentIn s.axisComplement q ∧
      Nonempty (connectedComponentIn s.axisComplement p ≃ₜ complexUnitDisk) ∧
      Nonempty (connectedComponentIn s.axisComplement q ≃ₜ complexUnitDisk) := by
  obtain ⟨p,q,hp,hq,cover⟩ := paper_axis_complement_at_most_two_components s horizontal vertical
  obtain ⟨f,_,_,keeps,changes⟩ := paper_axis_reflection_changes_component s horizontal vertical
  have unequal : connectedComponentIn s.axisComplement p≠connectedComponentIn s.axisComplement q := by
    intro eq
    have whole : s.axisComplement=connectedComponentIn s.axisComplement p := by simpa only [← eq,union_self] using cover
    exact changes p hp (whole ▸ (keeps p).mpr hp)
  have dis : Disjoint (connectedComponentIn s.axisComplement p) (connectedComponentIn s.axisComplement q) := by
    apply disjoint_left.mpr
    intro x hxp hxq
    exact unequal ((connectedComponentIn_eq hxp).trans (connectedComponentIn_eq hxq).symm)
  exact ⟨p,q,hp,hq,dis,cover,paper_two_axis_component_open_disk s horizontal vertical p hp,
    paper_two_axis_component_open_disk s horizontal vertical q hq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_axis_reflection_changes_component
#print axioms TwoAxisHelicoid.Paper.paper_axis_complement_exactly_two_disks
