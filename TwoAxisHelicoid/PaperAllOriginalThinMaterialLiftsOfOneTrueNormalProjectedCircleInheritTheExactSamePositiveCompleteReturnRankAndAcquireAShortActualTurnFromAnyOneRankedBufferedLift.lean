import TwoAxisHelicoid.PaperEveryOtherActualMaterialLiftOfASpecifiedTransverseOriginalProjectedLoopHasExactlyTheSamePositiveReturnAndTheSameFullOpenMonodromyRankAsAnyOneOfItsSheets
import TwoAxisHelicoid.PaperEverySufficientlySmallPlanarDeformationOfAnActualOriginalOneTurnWithTransversePhysicalBuffersHasAnActualMaterialLiftWithExactlyTheSamePositiveOpenReturnRank
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace unitInterval
theorem a_positive_transversely_buffered_actual_return_transfers_its_entire_open_fiber_rank_to_any_other_material_lift_of_the_same_projection_within_a_prescribed_height_distance
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1)(κ β:C(unitInterval,s.carrier)){d:ℝ}:
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection unit
    let H:=fun p:s.carrier=>inner ℝ (X p) m
    let π:=fun x:E3=>x-inner ℝ x m • m
    let E:=fun γ:C(unitInterval,s.carrier)=>{h:ℝ|h∈Ioo (H (γ 0)) (H (γ 1)) ∧ π (X (γ 0))+h • m∈range X}
    P (X (κ 1))=P (X (κ 0)) → H (κ 0)<H (κ 1) → (E κ).Finite →
    (∀t:unitInterval,P (X (β t))=P (X (κ t)) ∧ |H (β t)-H (κ t)|≤d) →
    (∀t:unitInterval,∀v:s.carrier,dist (X v) (X (κ t))≤d →
      1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|) →
    H (β 0)<H (β 1) ∧ (E β).Finite ∧ Nat.card (E β)=Nat.card (E κ) ∧
      ∀t:unitInterval,1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position (β t))))|:=by
  intro X P H π E cl up fin same cap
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
  have result:=one_positive_material_return_of_a_specified_transverse_original_projected_loop_transfers_its_exact_full_open_sheet_rank_to_every_other_actual_lift_transverse_throughout_the_interval_between_them (Ω:=univ) isOpen_univ J (fun _=>m) X _ emb J.contDiff.contDiffOn contDiffOn_const nc
    (scaled_original_surface_smooth_normal_chart s orth ap) γ cl (fun _=>mem_univ _) (f κ) (f β) up
    (fun t=>⟨κ t,(left t).symm⟩) (fun t=>⟨β t,(right t).symm⟩)
    (fun t b gap v eq=>abs_pos.mp ((by norm_num : 0<(1/2:ℝ)).trans_le (angle t b gap v eq)))
  let E':=fun b:C(unitInterval,s.carrier)=>{h:ℝ|h∈Ioo (f b 0) (f b 1) ∧ J (γ 0)+h • m∈range X}
  have a0:E' κ=E κ:=by change {h:ℝ|h∈Ioo (H (κ 0)) (H (κ 1)) ∧ J (P (X (κ 0)))+h • m∈range X}=_;rw [ident]
  have b0:E' β=E β:=by change {h:ℝ|h∈Ioo (H (β 0)) (H (β 1)) ∧ J (P (X (κ 0)))+h • m∈range X}=_;rw [←(same 0).1,ident]
  change (E' κ).Finite → f β 0<f β 1 ∧ (E' β).Finite ∧ Nat.card (E' κ)=Nat.card (E' β) at result
  rw [a0,b0] at result
  obtain ⟨pos,fi,card⟩:=result fin
  exact ⟨pos,fi,card.symm,fun t=>angle t _ right_mem_uIcc _ (right t)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positive_transversely_buffered_actual_return_transfers_its_entire_open_fiber_rank_to_any_other_material_lift_of_the_same_projection_within_a_prescribed_height_distance
