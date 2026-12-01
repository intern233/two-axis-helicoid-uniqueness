import TwoAxisHelicoid.FilledTorusDiskComplement

/-! A compact connected injectively lifted subset of a torus lies in one
actual plane chart. Thus an essential fixed circle cannot have a closed
continuous lift to the lattice plane. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Topology Function

theorem compact_connected_torus_lift_plane_chart (L : PeriodPair)
    {K : Set ℂ} (compact : IsCompact K) (connected : IsConnected K)
    (injective : InjOn (periodTorusProjection L) K) :
    ∃ j : ℂ → PeriodTorus L, IsOpenEmbedding j ∧
      periodTorusProjection L '' K⊆range j := by
  let : T1Space (PeriodTorus L) := QuotientAddGroup.t1Space_iff.mpr L.isClosed_lattice
  have locallyHomeomorphic := (periodTorusProjection_isCoveringMap L).isLocalHomeomorph
  obtain ⟨V,op,inside,one⟩ := injective.exists_isOpen_superset compact
    (fun _ _ => locallyHomeomorphic.continuous.continuousAt)
    (fun z _ => isLocallyInjective_iff_nhds.mp locallyHomeomorphic.isLocallyInjective z)
  obtain ⟨R,bound⟩ := compact.isBounded.exists_norm_le
  obtain ⟨p,pin⟩ := connected.nonempty
  let T := V∩ball (0 : ℂ) (R+1)
  have contained : K⊆T := by
    intro z hz
    exact ⟨inside hz,mem_ball_zero_iff.mpr (by linarith [bound z hz])⟩
  let O := connectedComponentIn T p
  have isConnectedO : IsConnected O := isConnected_connectedComponentIn_iff.mpr (contained pin)
  have openO : IsOpen O := (op.inter isOpen_ball).connectedComponentIn
  have subO : O⊆T := connectedComponentIn_subset _ _
  have kO : K⊆O := connected.isPreconnected.subset_connectedComponentIn pin contained
  obtain ⟨j,chart,covers⟩ := filled_torus_lift_chart L openO isConnectedO
    (isBounded_ball.subset (fun z hz => (subO hz).2))
    (one.mono (fun z hz => (subO hz).1))
  exact ⟨j,chart,(image_mono kO).trans covers⟩

theorem compact_connected_embedded_torus_map_with_lift_has_plane_chart
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [ConnectedSpace A]
    (L : PeriodPair) (u : A → PeriodTorus L) (embedding : IsEmbedding u)
    (F : A → ℂ) (continuous : Continuous F)
    (lift : ∀ a, periodTorusProjection L (F a)=u a) :
    ∃ j : ℂ → PeriodTorus L, IsOpenEmbedding j ∧ range u⊆range j := by
  have injective : InjOn (periodTorusProjection L) (range F) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ equal
    exact congrArg F (embedding.injective ((lift a).symm.trans (equal.trans (lift b))))
  obtain ⟨j,chart,covers⟩ := compact_connected_torus_lift_plane_chart L
    (isCompact_range continuous) (isConnected_range continuous) injective
  refine ⟨j,chart,?_⟩
  rintro _ ⟨a,rfl⟩
  exact covers ⟨F a,mem_range_self a,lift a⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.compact_connected_torus_lift_plane_chart
#print axioms TwoAxisHelicoid.compact_connected_embedded_torus_map_with_lift_has_plane_chart
