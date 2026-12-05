import TwoAxisHelicoid.PaperSlidingTheTwoOrderedEndsOfAnActualMaterialOneTurnOverAMovingBasepointTransportsItsEntireFinitePositiveTrueNormalFiberReturnRank
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace unitInterval
theorem two_actual_low_material_tracks_over_a_radial_segment_of_a_regular_flat_plane_keep_their_strict_order_and_exact_whole_fiber_rank_at_both_ends
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1)(Y:C(unitInterval,E3))(p q:C(unitInterval,s.carrier))(c δ:ℝ):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    let P:=concentrationPlaneProjection unit
    let H:=fun v:s.carrier=>inner ℝ (X v) m
    let π:=fun x:E3=>x-inner ℝ x m • m
    let E:=fun p q:s.carrier=>{h:ℝ|h∈Ioo (H p) (H q) ∧ π (X p)+h • m∈range X}
    (∀t:unitInterval,inner ℝ (Y t) m=c) →
    (∀t:unitInterval,P (X (p t))=P (Y t) ∧ |H (p t)-c|<δ) →
    (∀t:unitInterval,P (X (q t))=P (Y t) ∧ |H (q t)-c|<δ) →
    (∀t:unitInterval,∀h:ℝ,|h|<δ → ∀v:s.carrier,Y t+h • m=X v → inner ℝ m (N (coordinateToEuclidean (s.position v)))≠0) →
    H (p 0)<H (q 0) → (∀t:unitInterval,H (p t)<H (q t)) ∧ (E (p 0) (q 0)).Finite ∧
      (E (p 1) (q 1)).Finite ∧ Nat.card (E (p 0) (q 0))=Nat.card (E (p 1) (q 1)):=by
  intro X P H π E level left right all up
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  have emb:IsClosedEmbedding X:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  let J:=concentrationPlaneInclusion unit
  let γ:C(unitInterval,ℂ):=⟨fun t=>P (Y t),P.continuous.comp Y.continuous⟩
  let f:=fun (b:C(unitInterval,s.carrier))=>(⟨fun t=>H (b t),(emb.continuous.comp b.continuous).inner continuous_const⟩:C(unitInterval,ℝ))
  have ident(v:E3):J (P v)=π v:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply];rfl
  have sp(v:s.carrier):J (P (X v))+H v • m=X v:=by rw [ident];change X v-H v • m+H v • m=_;abel
  have p₁(t:unitInterval):J (γ t)+f p t • m=X (p t):=by change J (P (Y t))+H (p t) • m=_;rw [←(left t).1,sp]
  have q₁(t:unitInterval):J (γ t)+f q t • m=X (q t):=by change J (P (Y t))+H (q t) • m=_;rw [←(right t).1,sp]
  obtain ⟨nc,_,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨ord,A,B,rank⟩:=two_ordered_transverse_material_sheets_over_a_moving_planar_base_path_preserve_the_full_finite_open_original_fiber_rank_even_when_the_basepoints_differ (Ω:=univ) isOpen_univ J (fun _=>m) X _ emb J.contDiff.contDiffOn contDiffOn_const nc
    (scaled_original_surface_smooth_normal_chart s orth ap) γ (fun _=>mem_univ _) (f p) (f q) up (fun t=>⟨p t,(p₁ t).symm⟩) (fun t=>⟨q t,(q₁ t).symm⟩) (fun t h gap v eq=>by
      have lp:|f p t-c|<δ:=(left t).2
      have lq:|f q t-c|<δ:=(right t).2
      have near:|h-c|<δ:=by
        rcases le_total (f p t) (f q t) with le|le
        · rw [uIcc_of_le le] at gap
          exact abs_lt.mpr ⟨by linarith only [gap.1,(abs_lt.mp lp).1],by linarith only [gap.2,(abs_lt.mp lq).2]⟩
        · rw [uIcc_of_ge le] at gap
          exact abs_lt.mpr ⟨by linarith only [gap.1,(abs_lt.mp lq).1],by linarith only [gap.2,(abs_lt.mp lp).2]⟩
      apply all t (h-c) near v
      rw [←eq,show J (γ t)=π (Y t) from ident (Y t)]
      change Y t+(h-c) • m=Y t-inner ℝ (Y t) m • m+h • m
      rw [level];module)
  let E':=fun t:unitInterval=>{h:ℝ|h∈Ioo (f p t) (f q t) ∧ J (γ t)+h • m∈range X}
  have eq(t:unitInterval):E' t=E (p t) (q t):=by change {h:ℝ|h∈Ioo (H (p t)) (H (q t)) ∧ J (P (Y t))+h • m∈range X}=_;rw [←(left t).1,ident]
  change (E' 0).Finite at A
  change (E' 1).Finite at B
  change Nat.card (E' 0)=Nat.card (E' 1) at rank
  rw [eq] at A B
  rw [eq,eq] at rank
  exact ⟨ord,A,B,rank⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_actual_low_material_tracks_over_a_radial_segment_of_a_regular_flat_plane_keep_their_strict_order_and_exact_whole_fiber_rank_at_both_ends
