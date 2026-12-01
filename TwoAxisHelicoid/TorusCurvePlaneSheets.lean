import TwoAxisHelicoid.TorusOrientationCircleLift

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

/-- The full preimage of an actual circle is the union of the actual
lattice translates of any one of its real-parameter lifts. -/
theorem torus_curve_preimage_eq_lattice_translates
    (L : PeriodPair) (u : OrientationCircle → PeriodTorus L) (ξ : ℝ → ℂ)
    (projection : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle)) :
    periodTorusProjection L ⁻¹' range u=
      ⋃ ν : L.lattice, range (fun t => ξ t+(ν : ℂ)) := by
  ext z
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨t,ht⟩ := (Quotient.mk_surjective : Surjective ((↑) : ℝ → OrientationCircle)) c
    have member : z-ξ t∈L.lattice := (periodTorusProjection_eq_iff L _ _).mp
      ((projection t).trans ((congrArg u ht).trans hc))
    refine mem_iUnion.mpr ⟨⟨z-ξ t,member⟩,t,?_⟩
    change ξ t+(z-ξ t)=z
    abel
  · intro hz
    obtain ⟨ν,t,rfl⟩ := mem_iUnion.mp hz
    change periodTorusProjection L (ξ t+(ν : ℂ))∈range u
    rw [periodTorusProjection_add_lattice L _ _ ν.2,projection]
    exact mem_range_self _

def twoTorusCurvePlaneSheets (L : PeriodPair) (ξ η : ℝ → ℂ) :
    (L.lattice ⊕ L.lattice) → ℝ → ℂ
  | .inl ν => fun t => ξ t+(ν : ℂ)
  | .inr ν => fun t => η t+(ν : ℂ)

theorem twoTorusCurvePlaneSheets_closed (L : PeriodPair) (ξ η : ℝ → ℂ)
    (closedξ : IsClosedEmbedding ξ) (closedη : IsClosedEmbedding η) :
    ∀ i, IsClosedEmbedding (twoTorusCurvePlaneSheets L ξ η i) := by
  rintro (ν|ν)
  · exact (Homeomorph.addRight (ν : ℂ)).isClosedEmbedding.comp closedξ
  · exact (Homeomorph.addRight (ν : ℂ)).isClosedEmbedding.comp closedη

theorem two_torus_curves_preimage_is_proper_lines
    (L : PeriodPair) (u v : OrientationCircle → PeriodTorus L) (ξ η : ℝ → ℂ)
    (pξ : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (pη : ∀ t, periodTorusProjection L (η t)=v (t : OrientationCircle)) :
    periodTorusProjection L ⁻¹' (range u∪range v)=
      ⋃ i, range (twoTorusCurvePlaneSheets L ξ η i) := by
  rw [preimage_union,torus_curve_preimage_eq_lattice_translates L u ξ pξ,
    torus_curve_preimage_eq_lattice_translates L v η pη]
  ext z
  constructor
  · rintro (h|h)
    · obtain ⟨ν,hν⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨Sum.inl ν,hν⟩
    · obtain ⟨ν,hν⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨Sum.inr ν,hν⟩
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    cases i with
    | inl ν => exact Or.inl (mem_iUnion.mpr ⟨ν,hi⟩)
    | inr ν => exact Or.inr (mem_iUnion.mpr ⟨ν,hi⟩)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.torus_curve_preimage_eq_lattice_translates
#print axioms TwoAxisHelicoid.twoTorusCurvePlaneSheets_closed
#print axioms TwoAxisHelicoid.two_torus_curves_preimage_is_proper_lines
