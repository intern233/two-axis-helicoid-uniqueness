import TwoAxisHelicoid.TorusCurveComplementPlanar
import TwoAxisHelicoid.TorusCurvePlaneSheets
import TwoAxisHelicoid.CoveringSectionComponent
import TwoAxisHelicoid.ProperLineComplementSimplyConnected
import TwoAxisHelicoid.SimplyConnectedPlaneRiemannMap

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function Metric

/-- Each actual complementary component of two independent torus circles
is an actual open disk, before any end or conformal compactification theorem.
The homeomorphism is obtained from the full continuous-loop contraction
of its actual plane lift, not from a Jordan-loop criterion assumed as a premise. -/
theorem torus_two_curve_component_open_disk
    (L : PeriodPair) (u v : C(OrientationCircle,PeriodTorus L))
    (ξ η : ℝ → ℂ) (closedξ : IsClosedEmbedding ξ) (closedη : IsClosedEmbedding η)
    (pξ : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (pη : ∀ t, periodTorusProjection L (η t)=v (t : OrientationCircle))
    (a b : ℂ) (stepξ : ∀ t, ξ (t+1)=ξ t+a) (stepη : ∀ t, η (t+1)=η t+b)
    (independent : LinearIndependent ℝ ![a,b])
    (p : PeriodTorus L) (outside : p∈(range u∪range v)ᶜ) :
    Nonempty (connectedComponentIn (range u∪range v)ᶜ p ≃ₜ complexUnitDisk) := by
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
  have openPlane : IsOpen (⋃ i, range (twoTorusCurvePlaneSheets L ξ η i))ᶜ := by
    rw [← preimage]
    exact openC.preimage QuotientAddGroup.continuous_mk
  have present : F q∈(⋃ i, range (twoTorusCurvePlaneSheets L ξ η i))ᶜ := by
    rw [← preimage]
    change periodTorusProjection L (F q)∈C
    rw [projection]
    exact connectedComponentIn_subset C p q.2
  have simplyImage : IsSimplyConnected (range F) := by
    rw [image]
    exact proper_line_complement_component_simply_connected
      (twoTorusCurvePlaneSheets L ξ η) (twoTorusCurvePlaneSheets_closed L ξ η closedξ closedη)
      openPlane present
  have openImage : IsOpen (range F) := embedded.isOpen_range
  have properImage : range F≠univ := by
    intro full
    have absent := connectedComponentIn_subset _ _ (image ▸ (full ▸ mem_univ (ξ 0)))
    apply absent
    exact mem_iUnion.mpr ⟨Sum.inl (0 : L.lattice),0,by simp [twoTorusCurvePlaneSheets]⟩
  let W : TopologicalSpace.Opens ℂ := ⟨range F,openImage⟩
  obtain ⟨H,_⟩ := simply_connected_plane_disk_biholomorphism W simplyImage properImage
    ⟨F q,mem_range_self q⟩
  exact ⟨embedded.isEmbedding.toHomeomorph.trans H.toHomeomorph⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.torus_two_curve_component_open_disk
