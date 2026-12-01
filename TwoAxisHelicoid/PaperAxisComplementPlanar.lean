import TwoAxisHelicoid.PaperTwoAxisIndependentPeriods
import TwoAxisHelicoid.CompactifiedAxisFiniteMembership
import TwoAxisHelicoid.TorusCurveComplementPlanar

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Function

def PaperSurface.axisComplement (s : PaperSurface) : Set s.carrier :=
  {p | ¬(s.position p 1=0 ∧ s.position p 2=0) ∧
    ¬(s.position p 0=0 ∧ s.position p 1=0)}

theorem PaperSurface.axisComplement_isOpen (s : PaperSurface) : IsOpen s.axisComplement := by
  have coord (j : Fin 3) : Continuous (fun p => s.position p j) :=
    (continuous_apply j).comp s.closedEmbedding.continuous
  exact ((isClosed_eq (coord 1) continuous_const).inter
    (isClosed_eq (coord 2) continuous_const)).isOpen_compl.inter
    (((isClosed_eq (coord 0) continuous_const).inter
      (isClosed_eq (coord 1) continuous_const)).isOpen_compl)

/-- Every actual connected open region away from both straight axes is
planar. The embedding lifts the actual topological compactification map. -/
theorem paper_two_axis_open_region_is_planar (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position)
    (U : Set s.carrier) (openU : IsOpen U) (connected : IsConnected U)
    (outside : U⊆s.axisComplement) :
    ∃ F : U → ℂ, IsOpenEmbedding F ∧ ∀ p : U,
      periodTorusProjection s.modelTorus (F p)=s.topologicalCompactification (p.1 : OnePoint s.carrier) := by
  obtain ⟨γX,γZ,ξX,ξZ,v,w,_,_,lineX,lineZ,cX,cZ,pX,pZ,_,_,stepX,stepZ,independent⟩ :=
    paper_two_axes_independent_topological_periods s horizontal vertical
  let T := s.topologicalCompactification
  let uX := T ∘ OnePoint.map γX ∘ onePointRealOrientationCircle.symm
  let uZ := T ∘ OnePoint.map γZ ∘ onePointRealOrientationCircle.symm
  let j : s.carrier → PeriodTorus s.modelTorus := T ∘ OnePoint.some
  have embeddingJ : IsOpenEmbedding j := T.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  let V := j '' U
  have openV : IsOpen V := embeddingJ.isOpenMap U openU
  have connectedV : IsConnected V := connected.image j embeddingJ.continuous.continuousOn
  have disjointX : Disjoint (range uX) V := by
    apply Set.disjoint_left.mpr
    rintro q hq ⟨p,hp,rfl⟩
    obtain ⟨t,ht⟩ := (compactified_axis_circle_finite_membership T γX p).mp hq
    have line := lineX t
    rw [ht] at line
    apply (outside hp).1
    rw [line]
    exact ⟨rfl,rfl⟩
  have disjointZ : Disjoint (range uZ) V := by
    apply Set.disjoint_left.mpr
    rintro q hq ⟨p,hp,rfl⟩
    obtain ⟨t,ht⟩ := (compactified_axis_circle_finite_membership T γZ p).mp hq
    have line := lineZ t
    rw [ht] at line
    apply (outside hp).2
    rw [line]
    exact ⟨rfl,rfl⟩
  obtain ⟨F,openF,projection⟩ := torus_region_avoiding_independent_curves_has_plane_embedding
    s.modelTorus uX uZ ξX ξZ cX.continuous cZ.continuous pX pZ v w stepX stepZ
    independent V openV connectedV disjointX disjointZ
  let k : U → V := fun p => ⟨j p.1,mem_image_of_mem j p.2⟩
  have embeddingK : IsOpenEmbedding k := by
    apply openV.isOpenEmbedding_subtypeVal.of_comp
    exact embeddingJ.comp openU.isOpenEmbedding_subtypeVal
  exact ⟨F ∘ k,openF.comp embeddingK,fun p => projection (k p)⟩

theorem paper_two_axis_complement_component_is_planar (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position)
    (p : s.carrier) (outside : p∈s.axisComplement) :
    ∃ F : connectedComponentIn s.axisComplement p → ℂ, IsOpenEmbedding F ∧
      ∀ q : connectedComponentIn s.axisComplement p,
        periodTorusProjection s.modelTorus (F q)=s.topologicalCompactification (q.1 : OnePoint s.carrier) := by
  let : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  exact paper_two_axis_open_region_is_planar s horizontal vertical _ s.axisComplement_isOpen.connectedComponentIn
    ⟨⟨p,mem_connectedComponentIn outside⟩,isPreconnected_connectedComponentIn⟩
    (connectedComponentIn_subset _ _)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_two_axis_open_region_is_planar
#print axioms TwoAxisHelicoid.Paper.paper_two_axis_complement_component_is_planar
