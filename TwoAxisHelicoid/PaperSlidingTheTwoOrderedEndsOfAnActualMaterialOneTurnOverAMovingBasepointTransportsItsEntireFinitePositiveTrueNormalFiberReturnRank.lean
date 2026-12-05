import TwoAxisHelicoid.PaperTwoOrderedTrueNormalMaterialTracksOverAnyOneMovingPhysicalBasePathCarryExactlyTheSameCompleteFiniteOpenFiberRankAtBothEnds
import TwoAxisHelicoid.PaperEverySufficientlySmallPlanarDeformationOfAnActualOriginalOneTurnWithTransversePhysicalBuffersHasAnActualMaterialLiftWithExactlyTheSamePositiveOpenReturnRank
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace unitInterval
theorem two_actual_buffered_material_paths_over_one_moving_basepoint_transport_the_exact_original_positive_open_fiber_rank_between_their_ordered_endpoints
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1)(κ β:C(unitInterval,s.carrier)){d:ℝ}:
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection unit
    let H:=fun p:s.carrier=>inner ℝ (X p) m
    let π:=fun x:E3=>x-inner ℝ x m • m
    let E:=fun t:unitInterval=>{h:ℝ|h∈Ioo (H (κ t)) (H (β t)) ∧ π (X (κ t))+h • m∈range X}
    H (κ 0)<H (β 0) →
    (∀t:unitInterval,P (X (β t))=P (X (κ t)) ∧ |H (β t)-H (κ t)|≤d) →
    (∀t:unitInterval,∀v:s.carrier,dist (X v) (X (κ t))≤d →
      1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|) →
    (∀t:unitInterval,H (κ t)<H (β t)) ∧ (E 0).Finite ∧ (E 1).Finite ∧ Nat.card (E 0)=Nat.card (E 1):=by
  intro X P H π E up same cap
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  have emb:IsClosedEmbedding X:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  let J:=concentrationPlaneInclusion unit
  let γ:C(unitInterval,ℂ):=⟨fun t=>P (X (κ t)),P.continuous.comp (emb.continuous.comp κ.continuous)⟩
  let f:=fun (b:C(unitInterval,s.carrier))=>(⟨fun t=>H (b t),(emb.continuous.comp b.continuous).inner continuous_const⟩:C(unitInterval,ℝ))
  have ident(v:E3):J (P v)=π v:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply];rfl
  have spl(v:s.carrier):J (P (X v))+H v • m=X v:=by rw [ident];change X v-H v • m+H v • m=_;abel
  have left(t:unitInterval):J (γ t)+f κ t • m=X (κ t):=spl _
  have right(t:unitInterval):J (γ t)+f β t • m=X (β t):=by
    change J (P (X (κ t)))+H (β t) • m=X (β t)
    rw [←(same t).1,spl]
  have difference(t:unitInterval)(b:ℝ):dist (J (γ t)+b • m) (X (κ t))=|b-f κ t|:=by
    rw [←left,dist_eq_norm,add_sub_add_left_eq_sub,←sub_smul,norm_smul,Real.norm_eq_abs,unit,mul_one]
  have angle(t:unitInterval)(b:ℝ)(gap:b∈uIcc (f κ t) (f β t))(v:s.carrier)(eq:J (γ t)+b • m=X v):
      1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|:=by
    apply cap t v
    rw [←eq,difference]
    have bound:|f β t-f κ t|≤d:=(same t).2
    rcases le_total (f κ t) (f β t) with h|h
    · rw [uIcc_of_le h] at gap
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at bound
      rw [abs_of_nonneg (sub_nonneg.mpr gap.1)]
      linarith only [gap.2,bound]
    · rw [uIcc_of_ge h] at gap
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at bound
      rw [abs_of_nonpos (sub_nonpos.mpr gap.2)]
      linarith only [gap.1,bound]
  obtain ⟨nc,_,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨ord,old,new,num⟩:=two_ordered_transverse_material_sheets_over_a_moving_planar_base_path_preserve_the_full_finite_open_original_fiber_rank_even_when_the_basepoints_differ (Ω:=univ) isOpen_univ J (fun _=>m) X _ emb J.contDiff.contDiffOn contDiffOn_const nc
    (scaled_original_surface_smooth_normal_chart s orth ap) γ (fun _=>mem_univ _) (f κ) (f β) up
    (fun t=>⟨κ t,(left t).symm⟩) (fun t=>⟨β t,(right t).symm⟩)
    (fun t b gap v eq=>abs_pos.mp ((by norm_num : 0<(1/2:ℝ)).trans_le (angle t b gap v eq)))
  let E':=fun t:unitInterval=>{h:ℝ|h∈Ioo (f κ t) (f β t) ∧ J (γ t)+h • m∈range X}
  have eq(t:unitInterval):E' t=E t:=by change {h:ℝ|h∈Ioo (H (κ t)) (H (β t)) ∧ J (P (X (κ t)))+h • m∈range X}=_;rw [ident]
  change (E' 0).Finite at old
  change (E' 1).Finite at new
  change Nat.card (E' 0)=Nat.card (E' 1) at num
  rw [eq] at old new
  rw [eq,eq] at num
  exact ⟨ord,old,new,num⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_actual_buffered_material_paths_over_one_moving_basepoint_transport_the_exact_original_positive_open_fiber_rank_between_their_ordered_endpoints
