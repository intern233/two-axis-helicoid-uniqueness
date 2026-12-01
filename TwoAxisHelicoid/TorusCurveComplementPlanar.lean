import TwoAxisHelicoid.DisjointTorusCurvePeriods
import TwoAxisHelicoid.TorusClosedLoopLifting

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

/-- Any actual connected open region missing two independent torus curves
has a genuine open embedding into the plane, whose quotient is the original
inclusion. This is a conclusion about the actual region, not supplied data. -/
theorem torus_region_avoiding_independent_curves_has_plane_embedding
    (L : PeriodPair) (u v : OrientationCircle → PeriodTorus L)
    (ξ η : ℝ → ℂ) (cξ : Continuous ξ) (cη : Continuous η)
    (pξ : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (pη : ∀ t, periodTorusProjection L (η t)=v (t : OrientationCircle))
    (a b : ℂ) (stepξ : ∀ t, ξ (t+1)=ξ t+a) (stepη : ∀ t, η (t+1)=η t+b)
    (independent : LinearIndependent ℝ ![a,b])
    (U : Set (PeriodTorus L)) (openU : IsOpen U) (connected : IsConnected U)
    (avoidU : Disjoint (range u) U) (avoidV : Disjoint (range v) U) :
    ∃ F : U → ℂ, IsOpenEmbedding F ∧ ∀ q : U, periodTorusProjection L (F q)=q.1 := by
  let : LocallyPathConnectedSpace (PeriodTorus L) :=
    Quotient.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace U := openU.locallyPathConnectedSpace
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp connected
  let : PathConnectedSpace U := PathConnectedSpace.of_locallyPathConnectedSpace
  let j : C(U,PeriodTorus L) := ⟨Subtype.val,continuous_subtype_val⟩
  have circles (h : C(OrientationCircle,U)) :
      ∃ F : C(OrientationCircle,ℂ), periodTorusProjection L ∘ F=j ∘ h := by
    have imageSubset : range (j ∘ h)⊆U := by rintro _ ⟨c,rfl⟩; exact (h c).2
    exact circle_avoiding_independent_torus_curves_has_closed_lift L u v ξ η cξ cη pξ pη
      a b stepξ stepη independent (j.comp h) (avoidU.mono_right imageSubset) (avoidV.mono_right imageSubset)
  obtain ⟨q,hq⟩ := connected.nonempty
  obtain ⟨e,he⟩ := (Quotient.mk_surjective : Surjective (periodTorusProjection L)) q
  obtain ⟨F,_,lift⟩ := closed_circle_lifts_give_torus_map_lift L j circles ⟨q,hq⟩ e he
  have injective : Injective F := by
    intro x y equal
    apply Subtype.ext
    exact (congrFun lift x).symm.trans ((congrArg (periodTorusProjection L) equal).trans (congrFun lift y))
  have composite : IsLocalHomeomorph (periodTorusProjection L ∘ F) := by
    rw [lift]
    exact openU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have localMap : IsLocalHomeomorph F := composite.of_comp
    (periodTorusProjection_isCoveringMap L).isLocalHomeomorph F.continuous
  exact ⟨F,.of_continuous_injective_isOpenMap F.continuous injective localMap.isOpenMap,
    fun q => congrFun lift q⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.torus_region_avoiding_independent_curves_has_plane_embedding
