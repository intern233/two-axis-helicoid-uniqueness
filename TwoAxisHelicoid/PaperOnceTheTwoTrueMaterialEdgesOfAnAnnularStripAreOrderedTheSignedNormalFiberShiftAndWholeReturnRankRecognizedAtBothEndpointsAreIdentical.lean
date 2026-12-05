import TwoAxisHelicoid.PaperTwoThinActualOriginalMaterialTracksOverOneRegularPhysicalRadialBaseSegmentCarryOneConstantSignedExactFiniteOpenRankAllAlongTheSegment
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace unitInterval
theorem the_signed_monodromy_data_of_two_transverse_original_circle_edges_joined_by_a_thin_radial_strip_have_identical_sign_and_identical_complete_rank
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1)(Y:C(unitInterval,E3))(p q:C(unitInterval,s.carrier))(c δ e₀ e₁:ℝ)(j₀ j₁:ℕ):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    let P:=concentrationPlaneProjection unit
    let H:=fun v:s.carrier=>inner ℝ (X v) m
    let π:=fun x:E3=>x-inner ℝ x m • m
    let E:=fun p q:s.carrier=>{h:ℝ|h∈Ioo (H p) (H q) ∧ π (X p)+h • m∈range X}
    (∀t:unitInterval,inner ℝ (Y t) m=c) →
    (∀t:unitInterval,P (X (p t))=P (Y t) ∧ |H (p t)-c|<δ) →
    (∀t:unitInterval,P (X (q t))=P (Y t) ∧ |H (q t)-c|<δ) →
    (∀t:unitInterval,∀h:ℝ,|h|<δ → ∀v:s.carrier,Y t+h • m=X v → inner ℝ m (N (coordinateToEuclidean (s.position v)))≠0) →
    let A:=fun (t:unitInterval)(e:ℝ)(j:ℕ)=>
      (e=1 ∧ H (p t)<H (q t) ∧ Nat.card (E (p t) (q t))=j) ∨
      (e= -1 ∧ H (q t)<H (p t) ∧ Nat.card (E (q t) (p t))=j)
    A 0 e₀ j₀ → A 1 e₁ j₁ → e₀=e₁ ∧ j₀=j₁:=by
  intro X P H π E level left right cap A at₀ at₁
  rcases at₀ with ⟨rfl,up,rank⟩|⟨rfl,up,rank⟩
  · obtain ⟨order,_,_,eq⟩:=two_actual_low_material_tracks_over_a_radial_segment_of_a_regular_flat_plane_keep_their_strict_order_and_exact_whole_fiber_rank_at_both_ends s normal ap unit Y p q c δ level left right cap up
    rcases at₁ with ⟨rfl,_,endRank⟩|⟨_,reverse,_⟩
    · exact ⟨rfl,rank.symm.trans (eq.trans endRank)⟩
    · exact ((order 1).not_gt reverse).elim
  · obtain ⟨order,_,_,eq⟩:=two_actual_low_material_tracks_over_a_radial_segment_of_a_regular_flat_plane_keep_their_strict_order_and_exact_whole_fiber_rank_at_both_ends s normal ap unit Y q p c δ level right left cap up
    rcases at₁ with ⟨_,reverse,_⟩|⟨rfl,_,endRank⟩
    · exact ((order 1).not_gt reverse).elim
    · exact ⟨rfl,rank.symm.trans (eq.trans endRank)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_signed_monodromy_data_of_two_transverse_original_circle_edges_joined_by_a_thin_radial_strip_have_identical_sign_and_identical_complete_rank
