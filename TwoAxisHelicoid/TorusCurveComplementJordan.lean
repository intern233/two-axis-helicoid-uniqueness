import TwoAxisHelicoid.TorusCurveComplementPlanar
import TwoAxisHelicoid.TorusCurvePlaneSheets
import TwoAxisHelicoid.CoveringSectionComponent
import TwoAxisHelicoid.ProperLineComplementJordanFilling

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function Metric

/-- A component of the complement of two actual independent embedded
torus curves has a genuine plane lift, and every Jordan curve in that
lift bounds its genuine closed Jordan disk within the same lift. -/
theorem torus_two_curve_component_plane_lift_jordan_filling
    (L : PeriodPair) (u v : C(OrientationCircle,PeriodTorus L))
    (ξ η : ℝ → ℂ) (closedξ : IsClosedEmbedding ξ) (closedη : IsClosedEmbedding η)
    (pξ : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (pη : ∀ t, periodTorusProjection L (η t)=v (t : OrientationCircle))
    (a b : ℂ) (stepξ : ∀ t, ξ (t+1)=ξ t+a) (stepη : ∀ t, η (t+1)=η t+b)
    (independent : LinearIndependent ℝ ![a,b])
    (p : PeriodTorus L) (outside : p∈(range u∪range v)ᶜ) :
    ∃ F : connectedComponentIn (range u∪range v)ᶜ p → ℂ,
      IsOpenEmbedding F ∧
      (∀ q, periodTorusProjection L (F q)=q.1) ∧
      ∀ γ : sphere (0 : ℂ) 1 → ℂ, IsEmbedding γ → range γ⊆range F →
        ∃ H : ℂ ≃ₜ ℂ, H '' range γ=sphere (0 : ℂ) 1 ∧
          H.symm '' closedBall (0 : ℂ) 1⊆range F := by
  let : LocallyPathConnectedSpace (PeriodTorus L) := Quotient.locallyPathConnectedSpace
  let C := (range u∪range v)ᶜ
  let U := connectedComponentIn C p
  have openC : IsOpen C := ((isCompact_range u.continuous).isClosed.union
    (isCompact_range v.continuous).isClosed).isOpen_compl
  have openU : IsOpen U := openC.connectedComponentIn
  have connectedU : IsConnected U :=
    ⟨⟨p,mem_connectedComponentIn outside⟩,isPreconnected_connectedComponentIn⟩
  have disjointU : Disjoint (range u) U := Set.disjoint_left.mpr fun q hu hq =>
    (connectedComponentIn_subset C p hq) (Or.inl hu)
  have disjointV : Disjoint (range v) U := Set.disjoint_left.mpr fun q hv hq =>
    (connectedComponentIn_subset C p hq) (Or.inr hv)
  obtain ⟨F,embedded,projection⟩ := torus_region_avoiding_independent_curves_has_plane_embedding
    L u v ξ η closedξ.continuous closedη.continuous pξ pη a b stepξ stepη independent
    U openU connectedU disjointU disjointV
  let q : U := ⟨p,mem_connectedComponentIn outside⟩
  have image := covering_section_image_connected_component (periodTorusProjection L)
    (periodTorusProjection_isCoveringMap L) C p q ⟨F,embedded.continuous⟩ projection
  have preimage : periodTorusProjection L ⁻¹' C=
      (⋃ i, range (twoTorusCurvePlaneSheets L ξ η i))ᶜ := by
    rw [preimage_compl,two_torus_curves_preimage_is_proper_lines L u v ξ η pξ pη]
  rw [preimage] at image
  change range F=connectedComponentIn
    (⋃ i, range (twoTorusCurvePlaneSheets L ξ η i))ᶜ (F q) at image
  refine ⟨F,embedded,projection,?_⟩
  intro γ simple inside
  obtain ⟨H,round,filling⟩ := proper_line_complement_component_jordan_filling
    (twoTorusCurvePlaneSheets L ξ η) (twoTorusCurvePlaneSheets_closed L ξ η closedξ closedη)
    (F q) γ simple (by simpa only [image] using inside)
  exact ⟨H,round,by simpa only [image] using filling⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.torus_two_curve_component_plane_lift_jordan_filling
